/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.ConnectedCodimOneAux
public import DV19.PartII.CaterpillarCount

/-!
# Connected through codimension 1: one swap over the caterpillar of loops

Var26, Prop. 3.12, one swap. Let the slopes of a marked branch `R` over the caterpillar of loops be
`s`, `s + 1`, `s` on `h_{i-1}`, `h_i`, `h_{i+1}` with `s ≥ 2`. At the wall of `h_i` the limit has
one vertex of non-dangling valency 4, with edges of indices `s`, `s` (`h_{i±1}`) and `2`, `2` (the
bridges) and vertex index at least `s + 1`, so each Type has at least two members
(`DV19.GluingDatum.star_nontrivalent`). Hence there is a second marked branch over the caterpillar
with the same face, and with the same indices off `h_i`
(`DV19.MarkedRep.exists_shareFace_ne_of_swap`).
-/

@[expose] public section

open Graph

open scoped Matrix

namespace DV19

open CatEdge CatVertex

namespace MarkedRep

variable {n : ℕ}

/-- The second marked branch at the wall of `h_i`. -/
theorem exists_shareFace_ne_of_swap (hn : 2 ≤ n) (R : MarkedRep (caterpillarOfLoops (2 * n)) n)
    {i s : ℕ} (hi : 2 ≤ i) (hi' : i + 2 ≤ 2 * n) (hs : 2 ≤ s)
    (hidx : ∀ j, path j ∈ E(caterpillarOfLoops (2 * n)) → ∀ ε : E(R.datum.graph),
      (∀ hj : path j ∈ E(caterpillarOfLoops (2 * n)),
        ε.val ∈ (R.marking.edgeEquiv ⟨path j, hj⟩).val) →
      (j = i - 1 → R.datum.toDTMorphism.edgeIndex ε = s) ∧
      (j = i → R.datum.toDTMorphism.edgeIndex ε = s + 1) ∧
      (j = i + 1 → R.datum.toDTMorphism.edgeIndex ε = s)) :
    ∃ (Y : MarkedRep (caterpillarOfLoops (2 * n)) n) (t : E(R.tree)) (t₂ : E(Y.tree)),
      R.datum.ShareFace t Y.datum t₂ ∧ ¬ R.Equiv Y ∧
      ∀ j, j ≠ i → ∀ hj : path j ∈ E(caterpillarOfLoops (2 * n)),
        ∃ (ε : E(R.datum.graph)) (ε' : E(Y.datum.graph)),
          ε.val ∈ (R.marking.edgeEquiv ⟨path j, hj⟩).val ∧
          ε'.val ∈ (Y.marking.edgeEquiv ⟨path j, hj⟩).val ∧
          Y.datum.toDTMorphism.edgeIndex ε' = R.datum.toDTMorphism.edgeIndex ε := by
  classical
  have hg4 : 4 ≤ 2 * n := by omega
  have hM : R.datum.IsFD ((2 * n : ℕ) : ℤ) := by
    push_cast
    exact R.isFD
  obtain ⟨hHc, h3, hg⟩ := R.graph_facts
  obtain ⟨e, hpass, hvert⟩ := hM.exists_caterpillarTree_iso hg4 R.marking
  have hpi : path i ∈ E(caterpillarOfLoops (2 * n)) := ⟨by omega, by omega⟩
  -- the single edge of `G` in a non-loop edge of the caterpillar
  have hsingle : ∀ x : E(caterpillarOfLoops (2 * n)), (∀ j, x.val ≠ loop j) →
      ∀ X Y : V(caterpillarOfLoops (2 * n)), (caterpillarOfLoops (2 * n)).IsLink x.val X.val Y.val →
      ∃ ε : E(R.datum.graph), (R.marking.edgeEquiv x).val = {ε.val} ∧
        R.datum.graph.IsLink ε.val (R.marking.vertexEquiv X).val (R.marking.vertexEquiv Y).val :=
    fun x hx X Y h ↦ hM.caterpillar_isLink_single hg4 R.marking x hx h
  -- the vertices `B_i`, `B_{i+1}` and the edge `h_i`
  have hBi : (B i).IsIn (2 * n) := ⟨by omega, by omega⟩
  have hBi' : (B (i + 1)).IsIn (2 * n) := ⟨by omega, by omega⟩
  have hspine : ∀ j, 2 ≤ j → j + 1 ≤ 2 * n → spine (2 * n) j = B j := fun j h1 h2 ↦
    spine_eq_B_iff.mpr ⟨rfl, by omega, by omega⟩
  set Bi : V(caterpillarOfLoops (2 * n)) := ⟨B i, hBi⟩ with hBidef
  set Bj : V(caterpillarOfLoops (2 * n)) := ⟨B (i + 1), hBi'⟩ with hBjdef
  have hlinki : (caterpillarOfLoops (2 * n)).IsLink (path i) (B i) (B (i + 1)) := by
    refine ⟨by omega, by omega, ?_⟩
    rw [hspine i hi (by omega), hspine (i + 1) (by omega) (by omega)]
  obtain ⟨εh, hch, hlh⟩ := hsingle ⟨path i, hpi⟩ (fun j h ↦ by simp at h) Bi Bj hlinki
  -- every edge of `h_x` lies over the tree edge `e x`
  have hover : ∀ (x : E(caterpillarOfLoops (2 * n))) (ε : E(R.datum.graph)),
      ε.val ∈ (R.marking.edgeEquiv x).val → R.datum.toDTMorphism.edgeMap ε = e.edgeEquiv x :=
    fun x ε h ↦ (hpass x _).mp ⟨ε, h, rfl⟩
  set t : E(R.tree) := e.edgeEquiv ⟨path i, hpi⟩ with ht
  set u := (R.marking.vertexEquiv Bi).val.1 with hu
  set v := (R.marking.vertexEquiv Bj).val.1 with hv
  have huvT : R.tree.IsLink t.val u.val v.val := by
    have h := R.datum.toDTMorphism.map_isLink (e := εh)
      (x := ⟨_, hlh.left_mem⟩) (y := ⟨_, hlh.right_mem⟩) hlh
    rw [hover ⟨path i, hpi⟩ εh (by rw [hch]; exact Set.mem_singleton _)] at h
    exact h
  -- the labels and the wall of `h_i`
  set m := 6 * n - 3 with hm
  let lam : E(caterpillarOfLoops (2 * n)) ≃ Fin m := Finite.equivFinOfCardEq R.nat_card_edgeSet
  set L := R.labelling lam with hL
  set i₀ := lam ⟨path i, hpi⟩ with hi₀
  set z : Fin m → ℝ := Function.update (fun _ ↦ 1) (L.tree t) 0 with hz
  set y₀ := L.matrix *ᵥ z with hy₀def
  have hface : y₀ ∈ L.face (L.tree t) :=
    ⟨z, by simp [hz], fun j hj ↦ by simp [hz, hj], rfl⟩
  have hsrc : ∀ x, L.source (R.marking.edgeEquiv x) = lam x := fun x ↦ by
    simp [hL, MarkedRep.labelling]
  have hzero : ∀ x, y₀ (lam x) = 0 ↔ x.val = path i := by
    intro x
    rw [← hsrc x, GluingDatum.Labelling.apply_eq_zero_iff_subset_edgesAbove L hface,
      Equiv.symm_apply_apply]
    constructor
    · intro h
      obtain ⟨ε, hε⟩ := GluingDatum.exists_mem_of_combinatorialType (R.marking.edgeEquiv x)
      have h1 : R.datum.toDTMorphism.edgeMap ε = t := Subtype.ext (congrArg Subtype.val (h hε))
      rw [hover x ε hε] at h1
      exact congrArg Subtype.val (e.edgeEquiv.injective h1)
    · intro h a ha
      obtain rfl : x = ⟨path i, hpi⟩ := Subtype.ext h
      rw [hch, Set.mem_singleton_iff] at ha
      subst ha
      exact hover ⟨path i, hpi⟩ εh (by rw [hch]; exact Set.mem_singleton _)
  have hy₀ : y₀ i₀ = 0 := (hzero _).mpr rfl
  have hynn : ∀ j, 0 ≤ y₀ j := fun j ↦ by
    simp only [hy₀def, Matrix.mulVec, dotProduct]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (R.datum.toDTMorphism.edgeLengthMatrix_nonneg _ _) ?_
    rcases eq_or_ne k (L.tree t) with rfl | h
    · simp [hz]
    · simp [hz, h]
  have hpos : ∀ j, j ≠ i₀ → 0 < y₀ j := by
    intro j hj
    refine lt_of_le_of_ne (hynn j) fun h ↦ hj ?_
    obtain ⟨x, rfl⟩ := lam.surjective j
    have hx := (hzero x).mp h.symm
    rw [hi₀]
    exact congrArg lam (Subtype.ext hx)
  have hBne : (B i : CatVertex) ≠ B (i + 1) := by simp
  have hkH : (caterpillarOfLoops (2 * n)).IsLink (lam.symm i₀).val (B i) (B (i + 1)) := by
    rw [hi₀, Equiv.symm_apply_apply]
    exact hlinki
  have hloop : ∀ x, ¬ (combinatorialType R.datum.graph).IsLink (L.source.symm i₀).val x x := by
    intro x hx
    have hs' : L.source.symm i₀ = R.marking.edgeEquiv ⟨path i, hpi⟩ := by
      rw [Equiv.symm_apply_eq, hsrc]
    have hl := (R.marking.map_isLink_iff ⟨path i, hpi⟩ Bi Bj).mpr hlinki
    rw [hs'] at hx
    rcases hl.eq_and_eq_or_eq_and_eq hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals
      exact hBne (congrArg Subtype.val (R.marking.vertexEquiv.injective
        (Subtype.ext (h1.trans h2.symm))))
  obtain ⟨M₀, h, hg₀, hcard⟩ : ∃ M₀ : GluingDatum (R.tree.contract {t.val}) (n + 1),
      M₀.IsLimit R.datum ∧ M₀.graph.genus = R.datum.graph.genus ∧
        Nat.card E(combinatorialType M₀.graph) + 1 = m := by
    have key :=
      GluingDatum.exists_isLimit_of_mem_face_of_eq_zero L R.isFD hface hy₀ hpos hloop
    rwa [Equiv.symm_apply_apply] at key
  have : (R.tree.contract {t.val}).Loopless := (R.datum.isTree.contract _).loopless
  -- the facet representative of `R`
  let X : NFacetRep (caterpillarOfLoops (2 * n)) lam y₀ :=
    { rep := R, edge := t, face := hface, limit := M₀, isLimit := h, genus_eq := hg₀
      card_eq := hcard }
  have : Finite V(caterpillarOfLoops (2 * n)) := Finite.of_equiv _ R.marking.vertexEquiv.symm
  have : Finite E(caterpillarOfLoops (2 * n)) := Finite.of_equiv _ R.marking.edgeEquiv.symm
  have hV := Graph.three_lt_encard_vertexSet h3 (by rw [hg]; omega)
  obtain ⟨ψ, hψ, hk₁⟩ := X.exists_labelled_contract_iso hy₀ hpos lam (Graph.Iso.refl _)
    (fun _ ↦ by rw [Graph.Iso.refl_edgeEquiv]; rfl) (fun _ _ _ ↦ rfl)
  have hH : Nat.card E(combinatorialType M₀.graph) + 1 =
      Nat.card E(combinatorialType R.datum.graph) := by
    rw [hcard, ← Nat.card_congr R.marking.edgeEquiv, R.nat_card_edgeSet]
  -- the four-valent vertex lies below `B_i`
  set A' : V(M₀.graph) := ⟨h.below (R.marking.vertexEquiv Bi).val, M₀.mem_vertexSet_graph _⟩
    with hA'
  have hbelow : h.below (R.marking.vertexEquiv Bj).val = h.below (R.marking.vertexEquiv Bi).val :=
    (h.below_eq_of_contractLink ⟨εh.val, hover ⟨path i, hpi⟩ εh
      (by rw [hch]; exact Set.mem_singleton _), hlh⟩).symm
  -- an edge of `h_x`, `x ≠ h_i`, seen in the limit
  have hdown : ∀ (x : E(caterpillarOfLoops (2 * n))), x.val ≠ path i →
      ∀ (ε : E(R.datum.graph)), ε.val ∈ (R.marking.edgeEquiv x).val →
      ∃ e₀ : E(M₀.graph), h.edgeOver e₀.val = ε.val ∧ ¬ M₀.graph.IsDanglingEdge e₀.val ∧
        M₀.edgeIndex e₀ = R.datum.edgeIndex ε ∧
        ∀ B C, R.datum.graph.IsLink ε.val B C →
          M₀.graph.IsLink e₀.val (h.below B) (h.below C) := by
    intro x hx ε hε
    have hnot : ε.val ∉ R.datum.edgesAbove t := fun hc ↦ by
      have h1 : R.datum.toDTMorphism.edgeMap ε = t := Subtype.ext (congrArg Subtype.val hc)
      rw [hover x ε hε] at h1
      exact hx (congrArg Subtype.val (e.edgeEquiv.injective h1))
    obtain ⟨e₀, he₀⟩ := h.exists_edgeOver_eq (e := ε.val) ⟨ε.prop, hnot⟩
    have he₀mem : e₀ ∈ E(M₀.graph) := by rw [M₀.edgeSet_graph]; exact Set.mem_univ _
    have hnd : ¬ R.datum.graph.IsDanglingEdge ε.val := fun hd ↦ by
      obtain ⟨e₁, he₁, hc⟩ := exists_eq_chain_of_mem_edgeSet (R.marking.edgeEquiv x).prop
      have hmem : ε.val ∈ chain R.datum.graph e₁ := hc ▸ hε
      have := hmem.1
      rw [edgeSet_deleteDangling] at this
      exact this.2 hd
    refine ⟨⟨e₀, he₀mem⟩, he₀, ?_, ?_, fun B C hl ↦ ?_⟩
    · rw [← h.isDanglingEdge_edgeOver_iff hg₀, he₀]
      exact hnd
    · rw [← h.edgeIndex_edgeOver ⟨e₀, he₀mem⟩]
      exact congrArg R.datum.edgeIndex (Subtype.ext he₀)
    · have hBm := hl.left_mem
      have hCm := hl.right_mem
      have := (h.isLink_contractBelow_iff e₀ (Quot.mk _ B) (Quot.mk _ C)).mpr
        (by rw [he₀]; exact ⟨⟨B, C, hl, rfl, rfl⟩, hnot⟩)
      exact this
  -- the four other edges at the ends of `h_i`
  have hmemE : ∀ x : CatEdge, x.IsIn (2 * n) → x ∈ E(caterpillarOfLoops (2 * n)) := fun _ h ↦ h
  let x : Fin 4 → E(caterpillarOfLoops (2 * n)) :=
    ![⟨path (i - 1), hmemE _ ⟨by omega, by omega⟩⟩, ⟨path (i + 1), hmemE _ ⟨by omega, by omega⟩⟩,
      ⟨bridge i, hmemE _ ⟨by omega, by omega⟩⟩,
      ⟨bridge (i + 1), hmemE _ ⟨by omega, by omega⟩⟩]
  have hxne : ∀ k, (x k).val ≠ path i := by
    intro k
    fin_cases k
    · exact fun h ↦ by injection h; omega
    · exact fun h ↦ by injection h; omega
    · exact fun h ↦ by cases h
    · exact fun h ↦ by cases h
  have hxloop : ∀ k j, (x k).val ≠ loop j := by
    intro k j
    fin_cases k <;> exact fun h ↦ by cases h
  have hxinj : Function.Injective x := by
    intro a b hab
    have := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b
    all_goals first | rfl | simp [x] at this ⊢
    omega
  -- each is one edge of `G`, with an end at `B_i` or `B_{i+1}`
  have hedge : ∀ k, ∃ ε : E(R.datum.graph), ε.val ∈ (R.marking.edgeEquiv (x k)).val ∧
      ∃ (B' : V(caterpillarOfLoops (2 * n))) (C : _), (B' = Bi ∨ B' = Bj) ∧
        R.datum.graph.IsLink ε.val (R.marking.vertexEquiv B').val C := by
    intro k
    have key : ∀ (B' : V(caterpillarOfLoops (2 * n))), (B' = Bi ∨ B' = Bj) →
        (∃ Y : V(caterpillarOfLoops (2 * n)),
          (caterpillarOfLoops (2 * n)).IsLink (x k).val B'.val Y.val) →
        ∃ ε : E(R.datum.graph), ε.val ∈ (R.marking.edgeEquiv (x k)).val ∧
          ∃ (B' : V(caterpillarOfLoops (2 * n))) (C : _), (B' = Bi ∨ B' = Bj) ∧
            R.datum.graph.IsLink ε.val (R.marking.vertexEquiv B').val C := by
      rintro B' hB' ⟨Y, hY⟩
      obtain ⟨ε, hε, hl⟩ := hsingle (x k) (hxloop k) B' Y hY
      exact ⟨ε, by rw [hε]; exact Set.mem_singleton _, B', _, hB', hl⟩
    have hsp : ∀ j, 1 ≤ j → j ≤ 2 * n → (spine (2 * n) j).IsIn (2 * n) := fun j h1 h2 ↦
      spine_isIn h1 h2
    fin_cases k
    · refine key Bi (.inl rfl) ⟨⟨spine (2 * n) (i - 1), hsp _ (by omega) (by omega)⟩, ?_⟩
      refine ⟨by omega, by omega, ?_⟩
      rw [show i - 1 + 1 = i by omega, hspine i hi (by omega)]
      exact Sym2.eq_swap
    · refine key Bj (.inr rfl) ⟨⟨spine (2 * n) (i + 2), hsp _ (by omega) (by omega)⟩, ?_⟩
      refine ⟨by omega, by omega, ?_⟩
      rw [hspine (i + 1) (by omega) (by omega)]
    · refine key Bi (.inl rfl) ⟨⟨A i, ⟨by omega, by omega⟩⟩, ?_⟩
      exact ⟨hi, by omega, Sym2.eq_swap⟩
    · refine key Bj (.inr rfl) ⟨⟨A (i + 1), ⟨by omega, by omega⟩⟩, ?_⟩
      exact ⟨by omega, by omega, Sym2.eq_swap⟩
  choose ε hε B' C hB' hlink using hedge
  choose e₀ he₀over he₀nd he₀idx he₀link using fun k ↦ hdown (x k) (hxne k) (ε k) (hε k)
  have he₀A : ∀ k, e₀ k ∈ M₀.graph.ndEdges A'.val := by
    intro k
    refine ⟨?_, he₀nd k⟩
    have h1 := (he₀link k _ _ (hlink k)).inc_left
    rcases hB' k with hk | hk <;> rw [hk] at h1
    · exact h1
    · rw [hbelow] at h1
      exact h1
  have he₀inj : Function.Injective e₀ := by
    intro a b hab
    have hεab : (ε a).val = (ε b).val := by rw [← he₀over a, ← he₀over b, hab]
    refine hxinj (R.marking.edgeEquiv.injective ?_)
    obtain ⟨a', ha', hca⟩ := exists_eq_chain_of_mem_edgeSet (R.marking.edgeEquiv (x a)).prop
    obtain ⟨b', hb', hcb⟩ := exists_eq_chain_of_mem_edgeSet (R.marking.edgeEquiv (x b)).prop
    refine Subtype.ext ?_
    have h1 : (ε b).val ∈ (R.marking.edgeEquiv (x a)).val := hεab ▸ hε a
    have h2 := hε b
    rw [hca] at h1 ⊢
    rw [hcb] at h2 ⊢
    exact (chain_eq_of_mem h1).symm.trans (chain_eq_of_mem h2)
  have hA'4 : 4 ≤ M₀.graph.ndDegree A'.val := by
    rw [ndDegree_eq_ncard_ndEdges]
    have : Finite E(M₀.graph) := by rw [M₀.edgeSet_graph]; infer_instance
    have := Set.ncard_le_ncard (Set.range_subset_iff.mpr he₀A) (Set.toFinite _)
    rwa [Set.ncard_range_of_injective he₀inj, Nat.card_fin] at this
  have huvT' : R.tree.IsLink X.edge.val u.val v.val := huvT
  obtain ⟨A, -, hA, -, hrest⟩ := h.nontrivalent_vertex huvT R.isFD hg₀ hH
  obtain rfl : A' = A := by
    by_contra hne
    have := (hrest A' hne).1
    omega
  have hncard : (M₀.graph.ndEdges A'.val).ncard = 4 := by
    rw [← ndDegree_eq_ncard_ndEdges, hA]
  have hfin : (M₀.graph.ndEdges A'.val).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hall : M₀.graph.ndEdges A'.val = Set.range e₀ := by
    refine (Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr he₀A) ?_ hfin).symm
    rw [hncard, Set.ncard_range_of_injective he₀inj, Nat.card_fin]
  -- the indices
  have hbound : ∀ f ∈ M₀.graph.ndEdges A'.val, 2 ≤ M₀.edgeIndex f ∧ M₀.edgeIndex f ≤ s := by
    intro f hf
    rw [hall] at hf
    obtain ⟨k, rfl⟩ := hf
    have h2 : ∀ (y : E(caterpillarOfLoops (2 * n))), (∃ j, y.val = bridge j) →
        ∀ ε : E(R.datum.graph), ε.val ∈ (R.marking.edgeEquiv y).val →
          R.datum.edgeIndex ε = 2 :=
      fun y hy ε hε ↦ hM.caterpillar_edgeIndex_eq_two hg4 R.marking y (.inl hy) hε
    have hpath : ∀ j (hj : path j ∈ E(caterpillarOfLoops (2 * n))) (ε : E(R.datum.graph)),
        ε.val ∈ (R.marking.edgeEquiv ⟨path j, hj⟩).val → j = i - 1 ∨ j = i + 1 →
          R.datum.edgeIndex ε = s := by
      intro j hj ε hε hji
      have := hidx j hj ε fun _ ↦ hε
      rcases hji with h | h
      · exact this.1 h
      · exact this.2.2 h
    rw [he₀idx k]
    have : R.datum.edgeIndex (ε k) = s ∨ R.datum.edgeIndex (ε k) = 2 := by
      have hk := hε k
      fin_cases k
      · exact .inl (hpath (i - 1) _ _ hk (.inl rfl))
      · exact .inl (hpath (i + 1) _ _ hk (.inr rfl))
      · exact .inr (h2 _ ⟨i, rfl⟩ _ hk)
      · exact .inr (h2 _ ⟨i + 1, rfl⟩ _ hk)
    omega
  have hvidx : s + 1 ≤ M₀.vertexIndex A' := by
    have hεidx : R.datum.edgeIndex εh = s + 1 :=
      (hidx i hpi εh fun _ ↦ by rw [hch]; exact Set.mem_singleton _).2.1 rfl
    have : Finite E(R.datum.graph) := by rw [R.datum.edgeSet_graph]; infer_instance
    have h1 : R.datum.edgeIndex εh ≤ R.datum.vertexIndex
        ⟨(R.marking.vertexEquiv Bi).val, R.datum.mem_vertexSet_graph _⟩ :=
      R.datum.toDTMorphism.edgeIndex_le_vertexIndex hlh.inc_left
    refine hεidx ▸ h1.trans ?_
    obtain ⟨⟨y, a⟩, hy⟩ : ∃ p : Σ y : V(R.tree), Quotient (R.datum.vertexRel y),
        p = (R.marking.vertexEquiv Bi).val := ⟨_, rfl⟩
    induction a using Quotient.inductionOn with | h j => ?_
    have hA'' : A' = ⟨⟨contractVertex {t.val} y, Quotient.mk _ j⟩, M₀.mem_vertexSet_graph _⟩ :=
      Subtype.ext (by rw [hA']; change h.below _ = _; rw [← hy, h.below_mk])
    have hB'' : (⟨(R.marking.vertexEquiv Bi).val, R.datum.mem_vertexSet_graph _⟩ :
        V(R.datum.graph)) = ⟨⟨y, Quotient.mk _ j⟩, R.datum.mem_vertexSet_graph _⟩ :=
      Subtype.ext hy.symm
    rw [hA'', hB'']
    erw [GluingDatum.vertexIndex_mk R.datum y j, GluingDatum.vertexIndex_mk M₀ _ j]
    exact Set.ncard_le_ncard (fun k hk ↦ Setoid.le_def.mp (h.vertexRel_le y) hk)
  -- the valency of the merged vertex of the tree
  have huv : u ≠ v := fun hc ↦ R.tree.not_isLoopAt t.val u.val (by
    change R.tree.IsLink t.val u.val u.val
    conv => arg 4; rw [hc]
    exact huvT)
  have hdeg : (R.tree.contract {t.val}).degree (contractVertex {t.val} u).val = 4 := by
    have : Finite E(R.tree) := Finite.of_fintype _
    have h1 := degree_contract_singleton huvT fun hc ↦ huv (Subtype.ext hc)
    have hdw : ∀ j (hj : (B j).IsIn (2 * n)), 2 ≤ j → j + 1 ≤ 2 * n →
        R.tree.degree (R.marking.vertexEquiv ⟨B j, hj⟩).val.1.val = 3 := by
      intro j hj h2 h3
      rw [← hvert ⟨B j, hj⟩, e.degree_vertexEquiv]
      exact caterpillarTree_degree_w h2 h3
    rw [hu, hv, hdw i hBi hi (by omega), hdw (i + 1) hBi' (by omega) (by omega)] at h1
    change (R.tree.contract {t.val}).degree (Quot.mk _ u.val) = 4
    rw [hu]
    omega
  -- the star at the four-valent vertex
  have hfinE : Finite (M₀.graph.ndEdges A'.val) := hfin.to_subtype
  set e4' : Fin 4 ≃ M₀.graph.ndEdges A'.val :=
    (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hncard])).symm
  set σ := Tuple.sort fun k ↦ M₀.edgeIndex (e4' k).val
  set e4 := σ.trans e4' with he4
  have hmono : Monotone fun k ↦ M₀.edgeIndex (e4 k).val :=
    Tuple.monotone_sort fun k ↦ M₀.edgeIndex (e4' k).val
  obtain ⟨n', N, f, hstar, hn', hsplit, -⟩ := GluingDatum.star_nontrivalent
    L huvT R.isFD h hg₀ hH A' hA e4 hmono
  have h2 : 2 ≤ n' := by
    rw [ite_eq_left hdeg] at hn'
    have h0 := (hbound _ (e4 0).prop).1
    have h3' := (hbound _ (e4 3).prop).2
    omega
  obtain ⟨hcount, -⟩ := X.ncard_rel_eq hn hy₀ hpos hHc hV h3 lam hkH hBne ψ hψ hk₁ huvT hA
    (fun B hB ↦ (hrest B hB).1) e4 hstar hsplit
  obtain ⟨c, ⟨Y, rfl, hXY⟩, hne⟩ := Set.exists_ne_of_one_lt_ncard
    (hcount ▸ h2 : 1 < _) (⟦R⟧ : MarkedClass (caterpillarOfLoops (2 * n)) n)
  obtain ⟨χ, hχ⟩ := hXY
  refine ⟨Y.rep, t, Y.edge, ⟨M₀, Y.limit, h, hg₀, Y.isLimit, Y.genus_eq, ⟨χ⟩⟩,
    fun hc ↦ hne (Quotient.sound hc.symm), fun j hj hjE ↦ ?_⟩
  -- the indices off `h_i`
  obtain ⟨ε₁, hε₁⟩ := GluingDatum.exists_mem_of_combinatorialType
    (R.marking.edgeEquiv ⟨path j, hjE⟩)
  have hxj : (⟨path j, hjE⟩ : E(caterpillarOfLoops (2 * n))).val ≠ path i := fun h ↦ by
    injection h with h
    exact hj h
  obtain ⟨d, hdover, hdnd, hdidx, -⟩ := hdown _ hxj ε₁ hε₁
  set d' := χ.toGraphIso.edgeEquiv d with hd'
  have hd'nd : ¬ Y.limit.graph.IsDanglingEdge d'.val := by
    rw [hd', χ.toGraphIso.isDanglingEdge_edgeEquiv_iff X.limit.connected_graph]
    exact hdnd
  set ε₂ : E(Y.rep.datum.graph) := ⟨Y.isLimit.edgeOver d'.val,
    Y.rep.datum.mem_edgeSet_graph' _⟩ with hε₂
  have hε₂nd : ¬ Y.rep.datum.graph.IsDanglingEdge ε₂.val := by
    rw [hε₂, Y.isLimit.isDanglingEdge_edgeOver_iff Y.genus_eq]
    exact hd'nd
  obtain ⟨c₂, hc₂⟩ : ∃ c : E(combinatorialType Y.rep.datum.graph), ε₂.val ∈ c.val := by
    have hmem : ε₂.val ∈ E(Y.rep.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]
      exact ⟨ε₂.prop, hε₂nd⟩
    exact ⟨⟨_, chain_mem_edgeSet_combinatorialType Y.rep.datum.connected_graph
        Y.rep.isFD.two_le_genus hmem⟩, mem_chain_self hmem⟩
  have hlabel : L.source (R.marking.edgeEquiv ⟨path j, hjE⟩) =
      (Y.rep.labelling lam).source c₂ := by
    obtain ⟨⟨⟨s₀, q⟩, hdm⟩, hdq⟩ : ∃ d₀ : E(M₀.graph), d₀ = d := ⟨d, rfl⟩
    subst hdq
    induction q using Quotient.inductionOn with | h k => ?_
    refine hχ _ _ s₀ k ?_ ?_
    · change h.edgeOver ⟨s₀, Quotient.mk _ k⟩ ∈ _
      rw [hdover]
      exact hε₁
    · have : Y.isLimit.edgeOver d'.val = ⟨ofContractEdge (χ.tree.edgeEquiv s₀),
          Quotient.mk _ (χ.edgePerm s₀ k)⟩ := by
        rw [hd', χ.toGraphIso_edgeEquiv_apply]
        rfl
      exact this ▸ hc₂
  have hc₂eq : c₂ = Y.rep.marking.edgeEquiv ⟨path j, hjE⟩ := by
    have h1 : (Y.rep.labelling lam).source (Y.rep.marking.edgeEquiv ⟨path j, hjE⟩) =
        lam ⟨path j, hjE⟩ := by simp [MarkedRep.labelling]
    exact (Y.rep.labelling lam).source.injective (by rw [← hlabel, hsrc, h1])
  refine ⟨ε₁, ε₂, hε₁, hc₂eq ▸ hc₂, ?_⟩
  change Y.rep.datum.edgeIndex ε₂ = R.datum.edgeIndex ε₁
  rw [hε₂, Y.isLimit.edgeIndex_edgeOver d', hd', χ.edgeIndex_toGraphIso, hdidx]

end MarkedRep

end DV19
