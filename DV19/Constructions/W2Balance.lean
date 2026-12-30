/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W2Local

/-!
# The balancing of Case {w2-r2-nd3}

DV19, §6.7, Case {w2}, `r₀(A₀) = 2`, `nd(A₀) = 3` (L3600–4021, Eqs. (6)–(9)), part B: for the
three members `N q` with the pictures listed in the leaves `M-11`, `M-1k`, `M-kk`, `P`, the
paper's weights `K` balance the determinants, `∑_q K_q det A^(q) = 0`. Each export proves the
conclusion of `balance` row of Constructions/W2, which closes it.

With `c` the row of `adj A_M` of `t`, Lemma 84 for `M` makes the terms `c(ℓ e)/|e|` above each
edge at `w₀` add up to `0`; the `r₀ = 0` vertices above `w₀` contribute their terms on the side
of an end (`W2.contribution_r0`). So a member's determinant is `σ(P)` on `T_∅` and
`σ(P) − (c(ℓ₁)/k₁ + c(ℓ₂)/k₂ + c(ℓ₃)/k₃)/2` on `T₂` (`W2.R2.two_mul_det_eq`), and each balance is
an identity of rational functions in the `k_i`.

## Main results

* `DV19.GluingDatum.W2.R2.det_eq`: the determinant of a member at an end with at most one of
  the edges at `w₀`.
* `DV19.GluingDatum.W2.R2.two_mul_det_eq`: the same, on `T_∅` and on `T₂`.
* `DV19.GluingDatum.W2.R2.M11.sum_mul_det_eq_zero`, `.R2.M1k.sum_mul_det_eq_zero`,
  `.R2.Mkk.sum_mul_det_eq_zero`, `.R2.P.sum_mul_det_eq_zero`: Eqs. (6)–(9).
* `DV19.GluingDatum.W2.R2.nd2_edgeMap_ne`: in Case {w2-r2-nd2} the two non-dangling edges at `A₀`
  lie above different edges at `w₀`, from `.R2.nd2_same_picture` (the only picture otherwise) and
  `.R2.r0_terms_eq` (the `r₀ = 0` vertices in Lemma 84).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

namespace W2

/-- DV19, §6.7, Case {w2}, `r₀(A₀) = 2` (B, L3600–3616 with Lemma 84): the determinant of a
member. Let `c` be the row of `adj A_M` of `t`, and `x` an end of the member's contracted edge
that gets at most one of the edges at `w₀`. Then `det A_N = σ(P) − ∑ c(ℓ e)/|e|`, the sum over the
non-dangling edges `e` at `A₀` whose image is on the side of `x`: the other vertices above `w₀`
have `r₀ = 0` and contribute their terms on that side (`W2.contribution_r0`), which add up with
those of `A₀` to `0` (Lemma 84 on `M`, `W3.sum_ndEdges_edgeMap_eq_zero`); vertices elsewhere
contribute `0`. -/
theorem R2.det_eq (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard ≤ 1)
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    N.labelling.matrix.det = P.contribution (L.matrix.adjugate (L.tree t)) -
      ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x},
        L.matrix.adjugate (L.tree t) (ℓ e) / M₀.edgeIndex e := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have := Fintype.ofFinite V(M₀.graph)
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hC := h.change_add_degree huv hg hcmM
  rw [hw] at hC
  have hch2 : M₀.toDTMorphism.change (contractVertex {t.val} u) = 2 := by
    push_cast at hC
    omega
  have hgM : 2 ≤ M.graph.genus := IsFD.two_le_genus hM
  set c := L.matrix.adjugate (L.tree t) with hc
  -- the labels `ℓg e₀` of the edges of `H(M)` through the edges of `G₀`
  set ℓg : E(M₀.graph) → Fin m := fun e₀ ↦
    if hx : ∃ hh : E(combinatorialType M.graph), h.edgeOver e₀.val ∈ hh.val then
      L.source hx.choose else L.tree t with hℓdef
  have hℓ' : ∀ e : E(M₀.graph), ¬ M₀.graph.IsDanglingEdge e.val →
      ∃ hh : E(combinatorialType M.graph), h.edgeOver e.val ∈ hh.val ∧ L.source hh = ℓg e := by
    intro e he
    have hx : ∃ hh : E(combinatorialType M.graph), h.edgeOver e.val ∈ hh.val := by
      have hd : ¬ M.graph.IsDanglingEdge (h.edgeOver e.val) :=
        fun hd ↦ he ((h.isDanglingEdge_edgeOver_iff hg _).mp hd)
      have hmE : h.edgeOver e.val ∈ E(M.graph.deleteDangling) := by
        rw [edgeSet_deleteDangling]; exact ⟨M.mem_edgeSet_graph' _, hd⟩
      exact ⟨⟨_, chain_mem_edgeSet_combinatorialType M.connected_graph hgM hmE⟩,
        mem_chain_self hmE⟩
    refine ⟨hx.choose, hx.choose_spec, ?_⟩
    simp only [hℓdef, hx, ↓reduceDIte]
  have hℓA : ∀ A' : V(M₀.graph), ∀ e ∈ M₀.graph.ndEdges A'.val, ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ hh : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          hh.val ∧ L.source hh = ℓg e := by
    intro A' e he j hj
    obtain ⟨hh, hmem, hl⟩ := hℓ' e he.2
    refine ⟨hh, ?_, hl⟩
    have : h.edgeOver e.val = ⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ := by
      obtain ⟨⟨s', q⟩, hs'⟩ := e
      dsimp only at hj ⊢
      subst hj
      rfl
    rw [← this]
    exact hmem
  -- `ℓg` agrees with `ℓ` at `A₀`: an edge of `H(M)` is the chain of each of its edges
  have hℓeq : ∀ e ∈ M₀.graph.ndEdges A₀.val, ℓg e = ℓ e := by
    intro e he
    obtain ⟨j, hj⟩ := Quotient.exists_rep e.val.2
    obtain ⟨hh, hmem, hl⟩ := hℓA A₀ e he j hj
    obtain ⟨hh', hmem', hl'⟩ := hℓ e he j hj
    have : hh = hh' := Subtype.ext ((val_eq_chain_of_mem hmem).trans
      (val_eq_chain_of_mem hmem').symm)
    rw [← hl, ← hl', this]
  -- the member side: `det A_N = ∑_{A'} σ(J_{f(A')})`
  have hgN : N.limit.graph.genus = N.datum.graph.genus := N.genus_limit hM hg hN f
  have hdet : N.labelling.matrix.det = ∑ᶠ A' : V(M₀.graph),
      N.labelling.sigma c (N.edgesAboveInto (f.toGraphIso.vertexEquiv A')) := by
    rw [N.det_eq_sigma hg hgN, N.sigma_eq_finsum_edgesAboveInto]
    exact (finsum_comp_equiv f.toGraphIso.vertexEquiv).symm
  obtain ⟨y, hxy⟩ : ∃ y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨y, hy⟩ := hx
    exact ⟨⟨y, hy.right_mem⟩, hy⟩
  -- vertices not above `w₀`, or dangling, contribute `0`
  have hzero : ∀ A' : V(M₀.graph), (M₀.graph.IsDanglingVertex A'.val ∨
      M₀.toDTMorphism.vertexMap A' ≠ contractVertex {t.val} u) →
      N.labelling.sigma c (N.edgesAboveInto (f.toGraphIso.vertexEquiv A')) = 0 := by
    intro A' hA
    have := N.sigma_edgesAboveInto_eq (f.toGraphIso.vertexEquiv A') (n := 0) Fin.elim0
      (fun i ↦ i.elim0) (fun z ↦ ?_)
      Fin.elim0 (fun i ↦ i.elim0) Fin.elim0 (fun i ↦ i.elim0) c
    · simpa using this
    · constructor
      · rintro ⟨i, -⟩
        exact i.elim0
      · rintro ⟨hz, hnd⟩
        exfalso
        obtain ⟨hA'nd, hA'map⟩ := N.of_mem_edgesAboveInto hgN hz hnd hxy.inc_left
        rcases hA with hd | hne
        · exact hA'nd ((N.isDanglingVertex_vertexEquiv_iff f A').mpr hd)
        · apply hne
          rw [N.vertexMap_vertexEquiv, ← N.vertexEquiv_eq_contractVertex h huv hg hcmM
            hN.1.2.2.1 f hxy] at hA'map
          exact f.tree.vertexEquiv.injective hA'map
  set Sw : Set V(M₀.graph) :=
    {A' | M₀.toDTMorphism.vertexMap A' = contractVertex {t.val} u} with hSw
  set F : V(M₀.graph) → ℝ := fun A' ↦
    ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A'.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x},
      c (ℓg e) / M₀.edgeIndex e with hF
  have hinE : ∀ A' ∈ Sw, ∀ e ∈ M₀.graph.ndEdges A'.val,
      M₀.toDTMorphism.edgeMap e ∈ W4.edgesAt t u := by
    intro A' hA' e he
    have hA'' : M₀.toDTMorphism.vertexMap A' = contractVertex {t.val} u := hA'
    have := M₀.toDTMorphism.map_inc he.1
    rw [hA''] at this
    exact this
  -- Lemma 84 on `M`: the terms above `w₀` on the side of `x` add up to `0`
  have hM0 : ∑ᶠ (A' : V(M₀.graph)) (_ : A' ∈ Sw), F A' = 0 := by
    rcases (Set.ncard_le_one_iff_eq (Set.toFinite _)).mp hx1 with h0 | ⟨s, hs⟩
    · refine (finsum_mem_congr rfl fun A' hA' ↦ ?_).trans (finsum_mem_zero Sw)
      have : {e ∈ M₀.graph.ndEdges A'.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x} = ∅ := by
        ext e
        simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro he hsx
        have : M₀.toDTMorphism.edgeMap e ∈ N.side f x ∩ W4.edgesAt t u :=
          ⟨hsx, hinE A' hA' e he⟩
        rw [h0] at this
        exact this
      simp only [F, this, finsum_mem_empty]
    · have hs' : s ∈ N.side f x ∩ W4.edgesAt t u := by
        rw [hs]
        exact Set.mem_singleton s
      refine (finsum_mem_congr rfl fun A' hA' ↦ ?_).trans
        (W3.sum_ndEdges_edgeMap_eq_zero h hg ℓg hℓ' hs'.2)
      have : {e ∈ M₀.graph.ndEdges A'.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x} =
          {e ∈ M₀.graph.ndEdges A'.val | M₀.toDTMorphism.edgeMap e = s} := by
        ext e
        simp only [Set.mem_sep_iff]
        constructor
        · rintro ⟨he, hsx⟩
          refine ⟨he, ?_⟩
          have : M₀.toDTMorphism.edgeMap e ∈ N.side f x ∩ W4.edgesAt t u :=
            ⟨hsx, hinE A' hA' e he⟩
          rw [hs] at this
          exact this
        · rintro ⟨he, rfl⟩
          exact ⟨he, hs'.1⟩
      simp only [F, this, c]
  -- each vertex: `A₀` gives `σ(P)`, the other vertices above `w₀` their terms on the side of `x`
  have key : ∀ A' : V(M₀.graph),
      N.labelling.sigma c (N.edgesAboveInto (f.toGraphIso.vertexEquiv A')) =
        (if A' ∈ Sw then F A' else 0) + (if A' = A₀ then P.contribution c - F A₀ else 0) := by
    intro A'
    by_cases hW : A' ∈ Sw
    · by_cases hAA : A' = A₀
      · subst hAA
        simp only [hW, ↓reduceIte, hP.sigma_eq c]
        ring
      · simp only [hW, hAA, ↓reduceIte, add_zero]
        have hW' : M₀.toDTMorphism.vertexMap A' = contractVertex {t.val} u := hW
        by_cases hd : M₀.graph.IsDanglingVertex A'.val
        · rw [hzero A' (.inl hd)]
          have : {e ∈ M₀.graph.ndEdges A'.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x} = ∅ := by
            ext e
            simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro he _
            have hee : e.val ∈ E(M₀.graph.deleteDangling) := by
              rw [edgeSet_deleteDangling]; exact ⟨e.prop, he.2⟩
            exact not_isDanglingVertex_of_inc hee he.1 hd
          simp only [F, this, finsum_mem_empty]
        · -- `r₀(A') = 0`: the change at `w₀` is `2 = r₀(A₀)`
          have hr0 : M₀.toDTMorphism.r A' = 0 := by
            have h1 := W2.r_add_r_le_change M₀ hAA (hW'.trans hA₀.symm)
            have h2 := M₀.toDTMorphism.r_nonneg A'
            rw [hW', hch2, hr] at h1
            omega
          have hnd3 : M₀.graph.ndDegree A'.val ≤ 3 := by
            have h1 := h.ndDegree_mem hM hg hH' A'
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
            omega
          obtain ⟨P', hP'⟩ :=
            IsLimit.exists_hasPictureVia_of_r_eq_zero h huv hM hg A' hW' hr0 hd hnd3 N hN f
          rw [hP'.sigma_eq c]
          exact contribution_r0 h huv hM hg hH' hw A' hW' hr0 ℓg (hℓA A') N hN f hf x hx hx1 hP' c
    · have hAA : A' ≠ A₀ := fun h' ↦ hW (h' ▸ hA₀)
      simp only [hW, hAA, ↓reduceIte, add_zero]
      exact hzero A' (.inr hW)
  rw [hdet, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun A' _ ↦ key A',
    Finset.sum_add_distrib]
  have h1 : ∑ A' : V(M₀.graph), (if A' ∈ Sw then F A' else 0) = 0 := by
    rw [← finsum_eq_sum_of_fintype]
    exact (finsum_congr fun A' ↦ finsum_eq_if.symm).trans hM0
  rw [h1, zero_add]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  exact finsum_mem_congr rfl fun e he ↦ by rw [hℓeq e he.1]

/-- DV19, §6.7, Case {w2-r2-nd3} (B): the determinant of a member with the end `x` getting
`n ≤ 1` of the edges at `w₀` (`n = 0` on `T_∅`, `n = 1` on `T₂`):
`2 det A_N = 2 σ(P) − n (c(ℓ₁)/k₁ + c(ℓ₂)/k₂ + c(ℓ₃)/k₃)`. On `T₂` both ends get one edge, and
the two sums of `R2.det_eq` split `Neigh_nd(A₀) = {e₁, e₂, e₃}`. -/
theorem R2.two_mul_det_eq (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) {n : ℕ} (hn : (N.side f x ∩ W4.edgesAt t u).ncard = n)
    (hn1 : n ≤ 1) {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    2 * N.labelling.matrix.det = 2 * P.contribution (L.matrix.adjugate (L.tree t)) -
      n * (L.matrix.adjugate (L.tree t) (ℓ e₁.val) / M₀.edgeIndex e₁.val +
        L.matrix.adjugate (L.tree t) (ℓ e₂.val) / M₀.edgeIndex e₂.val +
        L.matrix.adjugate (L.tree t) (ℓ e₃.val) / M₀.edgeIndex e₃.val) := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  set c := L.matrix.adjugate (L.tree t) with hc
  have hat : ∀ e ∈ M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap e ∈ W4.edgesAt t u :=
    fun e he' ↦ by
      have := M₀.toDTMorphism.map_inc he'.1
      rw [hA₀] at this
      exact this
  have hdx := R2.det_eq h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ N hN f hf x hx (by omega) hP
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · -- `x` gets neither edge at `w₀`
    have : {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x} = ∅ := by
      ext e
      simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro he' hsx
      have h0 : N.side f x ∩ W4.edgesAt t u = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hn
      have : M₀.toDTMorphism.edgeMap e ∈ N.side f x ∩ W4.edgesAt t u := ⟨hsx, hat e he'⟩
      rw [h0] at this
      exact this
    rw [hdx, this, finsum_mem_empty]
    push_cast
    ring
  · -- `x` and the other end `y` get one edge each: the two sums split `Neigh_nd(A₀)`
    have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
    have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
    obtain ⟨y, hxy⟩ : ∃ y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
      obtain ⟨y, hy⟩ := hx
      exact ⟨⟨y, hy.right_mem⟩, hy⟩
    have hy1 : (N.side f y ∩ W4.edgesAt t u).ncard ≤ 1 := by
      have := ncard_side_add_two h huv hcmM hg hw N hcmN f hxy
      omega
    have hdy := R2.det_eq h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ N hN f hf y hxy.inc_right hy1 hP
    have hsplit : {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x} ∪
        {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f y} =
        M₀.graph.ndEdges A₀.val := by
      ext e
      simp only [Set.mem_union, Set.mem_sep_iff]
      constructor
      · rintro (⟨he', -⟩ | ⟨he', -⟩) <;> exact he'
      · intro he'
        by_cases hsx : M₀.toDTMorphism.edgeMap e ∈ N.side f x
        · exact .inl ⟨he', hsx⟩
        · exact .inr ⟨he', (N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy
            (hat e he')).mpr hsx⟩
    have hdisj : Disjoint
        {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x}
        {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f y} :=
      Set.disjoint_left.mpr fun e ⟨he', hsx⟩ ⟨_, hsy⟩ ↦
        (N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy (hat e he')).mp hsy hsx
    have hsum : (∑ᶠ e ∈ M₀.graph.ndEdges A₀.val, c (ℓ e) / (M₀.edgeIndex e : ℝ)) =
        (∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x},
          c (ℓ e) / (M₀.edgeIndex e : ℝ)) +
        ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f y},
          c (ℓ e) / (M₀.edgeIndex e : ℝ) := by
      have := finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _)
        (f := fun e ↦ c (ℓ e) / (M₀.edgeIndex e : ℝ))
      rw [hsplit] at this
      exact this
    have hnd3 : M₀.graph.ndEdges A₀.val = {e₁.val, e₂.val, e₃.val} :=
      eq_triple_of_ncard_eq_three (by rw [← ndDegree_eq_ncard_ndEdges]; exact hnd) e₁.prop
        e₂.prop e₃.prop (fun h' ↦ he.1 (Subtype.ext h')) (fun h' ↦ he.2.1 (Subtype.ext h'))
        (fun h' ↦ he.2.2 (Subtype.ext h'))
    have h1 : e₁.val ∉ ({e₂.val, e₃.val} : Set E(M₀.graph)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h' ↦ he.1 (Subtype.ext h'), fun h' ↦ he.2.1 (Subtype.ext h')⟩
    have h3 : (∑ᶠ e ∈ M₀.graph.ndEdges A₀.val, c (ℓ e) / (M₀.edgeIndex e : ℝ)) =
        c (ℓ e₁.val) / M₀.edgeIndex e₁.val + c (ℓ e₂.val) / M₀.edgeIndex e₂.val +
          c (ℓ e₃.val) / M₀.edgeIndex e₃.val := by
      rw [finsum_mem_congr hnd3 fun _ _ ↦ rfl, finsum_mem_insert _ h1 (Set.toFinite _),
        finsum_mem_pair (fun h' ↦ he.2.2 (Subtype.ext h'))]
      ring
    push_cast
    linarith

/-- DV19, §6.7, Case {w2-r2-nd3-M-11} (B, Eq. (6)): the conclusion of `W2.R2.M11.balance`
(without its unused `hφ`). The two `T_∅` members give `2c(ℓ₁)`, `2c(ℓ₂)`, the `T₂` member
`−(c(ℓ₁) + c(ℓ₂))/2` (`R2.two_mul_det_eq`, `k₁ = k₂ = k₃ = 1`). -/
theorem R2.M11.sum_mul_det_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : M₀.edgeIndex e₁.val = 1 ∧ M₀.edgeIndex e₂.val = 1)
    (N : Fin 3 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = (![0,
        0,
        1] : Fin 3 → ℕ) q ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(1, ℓ e₁.val), (1, ℓ e₁.val)},
        {(1, ℓ e₂.val), (1, ℓ e₂.val)},
        {(2, ℓ e₃.val)}] :
        Fin 3 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (![1,
        1,
        4] : Fin 3 → ℝ) q *
      (N q).labelling.matrix.det = 0 := by
  set c := L.matrix.adjugate (L.tree t) with hc
  obtain ⟨x0, P0, hx0, hn0, hP0, hD0⟩ := hpic 0
  obtain ⟨x1, P1, hx1, hn1, hP1, hD1⟩ := hpic 1
  obtain ⟨x2, P2, hx2, hn2, hP2, hD2⟩ := hpic 2
  have d0 := R2.two_mul_det_eq h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he (N 0) (hN 0)
    (f 0) (hf 0) x0 hx0 hn0 (by simp) hP0
  have d1 := R2.two_mul_det_eq h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he (N 1) (hN 1)
    (f 1) (hf 1) x1 hx1 hn1 (by simp) hP1
  have d2 := R2.two_mul_det_eq h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he (N 2) (hN 2)
    (f 2) (hf 2) x2 hx2 hn2 (by simp) hP2
  rw [P0.contribution_eq_edgeData, hD0] at d0
  rw [P1.contribution_eq_edgeData, hD1] at d1
  rw [P2.contribution_eq_edgeData, hD2] at d2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton] at d0 d1 d2
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hk3 : M₀.edgeIndex e₃.val = 1 := by omega
  rw [hk.1, hk.2, hk3] at d0 d1 d2
  push_cast at d0 d1 d2 ⊢
  linarith

/-- DV19, §6.7, Case {w2-r2-nd3-M-1k} (B, Eq. (7)): the conclusion of `W2.R2.M1k.balance`
(without its unused `hφ`), from `R2.two_mul_det_eq` with `k₁ = 1`, `k₃ = k₂ = k`: the dets are
`2c(ℓ₁)`, `c(ℓ₂)/(k(k − 1))` and `−c(ℓ₃)/(k(k + 1))` up to the terms of `Neigh_nd(A₀)`, which the
weights `1, 2(k − 1), 2(k + 1)` cancel. -/
theorem R2.M1k.sum_mul_det_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : M₀.edgeIndex e₁.val = 1 ∧ 2 ≤ M₀.edgeIndex e₂.val)
    (N : Fin 3 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = (![0,
        1,
        1] : Fin 3 → ℕ) q ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(1, ℓ e₁.val), (1, ℓ e₁.val)},
        {(1, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₂.val + 1, ℓ e₃.val)}] :
        Fin 3 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (![1,
        2 * ((M₀.edgeIndex e₂.val : ℝ) - 1),
        2 * ((M₀.edgeIndex e₂.val : ℝ) + 1)] : Fin 3 → ℝ) q *
      (N q).labelling.matrix.det = 0 := by
  set c := L.matrix.adjugate (L.tree t) with hc
  obtain ⟨x0, P0, hx0, hn0, hP0, hD0⟩ := hpic 0
  obtain ⟨x1, P1, hx1, hn1, hP1, hD1⟩ := hpic 1
  obtain ⟨x2, P2, hx2, hn2, hP2, hD2⟩ := hpic 2
  have d0 := R2.two_mul_det_eq h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he (N 0) (hN 0)
    (f 0) (hf 0) x0 hx0 hn0 (by simp) hP0
  have d1 := R2.two_mul_det_eq h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he (N 1) (hN 1)
    (f 1) (hf 1) x1 hx1 hn1 (by simp) hP1
  have d2 := R2.two_mul_det_eq h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he (N 2) (hN 2)
    (f 2) (hf 2) x2 hx2 hn2 (by simp) hP2
  rw [P0.contribution_eq_edgeData, hD0] at d0
  rw [P1.contribution_eq_edgeData, hD1] at d1
  rw [P2.contribution_eq_edgeData, hD2] at d2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton] at d0 d1 d2
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hk2 : 1 ≤ M₀.edgeIndex e₂.val := by omega
  have hk3 : M₀.edgeIndex e₃.val = M₀.edgeIndex e₂.val := by omega
  rw [hk.1, hk3] at d0 d1 d2
  push_cast [Nat.cast_sub hk2] at d0 d1 d2 ⊢
  have hK : (2 : ℝ) ≤ M₀.edgeIndex e₂.val := by exact_mod_cast hk.2
  generalize (N 0).labelling.matrix.det = D0 at d0 ⊢
  generalize (N 1).labelling.matrix.det = D1 at d1 ⊢
  generalize (N 2).labelling.matrix.det = D2 at d2 ⊢
  have e0 := (eq_div_iff (two_ne_zero' ℝ)).mpr ((mul_comm _ _).trans d0)
  have e1 := (eq_div_iff (two_ne_zero' ℝ)).mpr ((mul_comm _ _).trans d1)
  have e2 := (eq_div_iff (two_ne_zero' ℝ)).mpr ((mul_comm _ _).trans d2)
  rw [e0, e1, e2]
  generalize (M₀.edgeIndex e₂.val : ℝ) = K at hK ⊢
  have : K - 1 ≠ 0 := by linarith
  have : K ≠ 0 := by linarith
  have : K + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- DV19, §6.7, Case {w2-r2-nd3-M-kk} (B, Eq. (8)): the conclusion of `W2.R2.Mkk.balance`
(without its unused `hφ`), from `R2.two_mul_det_eq` with `k₃ = k₁ + k₂ − 1`: with the weights `k₁
− 1, k₂ − 1, k₁ + k₂` the pictures give `c(ℓ₁)/k₁ + c(ℓ₂)/k₂ + c(ℓ₃)/k₃ − k₃ (c(ℓ₁)/k₁ + c(ℓ₂)/k₂
+ c(ℓ₃)/k₃)/k₃ = 0`. -/
theorem R2.Mkk.sum_mul_det_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : 2 ≤ M₀.edgeIndex e₁.val ∧ 2 ≤ M₀.edgeIndex e₂.val)
    (N : Fin 3 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = (![1,
        1,
        1] : Fin 3 → ℕ) q ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(M₀.edgeIndex e₁.val - 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)},
        {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}] :
        Fin 3 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (![(M₀.edgeIndex e₁.val : ℝ) - 1,
        (M₀.edgeIndex e₂.val : ℝ) - 1,
        (M₀.edgeIndex e₁.val : ℝ) + M₀.edgeIndex e₂.val] : Fin 3 → ℝ) q *
      (N q).labelling.matrix.det = 0 := by
  set c := L.matrix.adjugate (L.tree t) with hc
  obtain ⟨x0, P0, hx0, hn0, hP0, hD0⟩ := hpic 0
  obtain ⟨x1, P1, hx1, hn1, hP1, hD1⟩ := hpic 1
  obtain ⟨x2, P2, hx2, hn2, hP2, hD2⟩ := hpic 2
  have d0 := R2.two_mul_det_eq h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he (N 0) (hN 0)
    (f 0) (hf 0) x0 hx0 hn0 (by simp) hP0
  have d1 := R2.two_mul_det_eq h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he (N 1) (hN 1)
    (f 1) (hf 1) x1 hx1 hn1 (by simp) hP1
  have d2 := R2.two_mul_det_eq h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he (N 2) (hN 2)
    (f 2) (hf 2) x2 hx2 hn2 (by simp) hP2
  rw [P0.contribution_eq_edgeData, hD0] at d0
  rw [P1.contribution_eq_edgeData, hD1] at d1
  rw [P2.contribution_eq_edgeData, hD2] at d2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton] at d0 d1 d2
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hk1 : 1 ≤ M₀.edgeIndex e₁.val := by omega
  have hk2 : 1 ≤ M₀.edgeIndex e₂.val := by omega
  have hk3 : (M₀.edgeIndex e₃.val : ℝ) = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val - 1 := by
    have := congrArg (Nat.cast : ℕ → ℝ) hM'
    push_cast at this
    linarith
  push_cast [Nat.cast_sub hk1, Nat.cast_sub hk2] at d0 d1 d2 ⊢
  rw [hk3] at d0 d1 d2
  have hA : (2 : ℝ) ≤ M₀.edgeIndex e₁.val := by exact_mod_cast hk.1
  have hB : (2 : ℝ) ≤ M₀.edgeIndex e₂.val := by exact_mod_cast hk.2
  generalize (N 0).labelling.matrix.det = D0 at d0 ⊢
  generalize (N 1).labelling.matrix.det = D1 at d1 ⊢
  generalize (N 2).labelling.matrix.det = D2 at d2 ⊢
  have e0 := (eq_div_iff (two_ne_zero' ℝ)).mpr ((mul_comm _ _).trans d0)
  have e1 := (eq_div_iff (two_ne_zero' ℝ)).mpr ((mul_comm _ _).trans d1)
  have e2 := (eq_div_iff (two_ne_zero' ℝ)).mpr ((mul_comm _ _).trans d2)
  rw [e0, e1, e2]
  generalize (M₀.edgeIndex e₁.val : ℝ) = A at hA ⊢
  generalize (M₀.edgeIndex e₂.val : ℝ) = B at hB ⊢
  have : A - 1 ≠ 0 := by linarith
  have : B - 1 ≠ 0 := by linarith
  have : A ≠ 0 := by linarith
  have : B ≠ 0 := by linarith
  have : A + B ≠ 0 := by linarith
  have : A + B - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- DV19, §6.7, Case {w2-r2-nd3-P} (B, Eq. (9)): the conclusion of `W2.R2.P.balance` (without its
unused `hφ`), from `R2.two_mul_det_eq` with `k₃ = k₁ + k₂ + 1`: the weights `k₁ + 1, k₂ + 1, k₁ +
k₂` cancel the terms as for `M-kk`. -/
theorem R2.P.sum_mul_det_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hP' : M₀.edgeIndex e₃.val = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val + 1)
    (N : Fin 3 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = (![1,
        1,
        1] : Fin 3 → ℕ) q ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(M₀.edgeIndex e₁.val + 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)},
        {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}] :
        Fin 3 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (![(M₀.edgeIndex e₁.val : ℝ) + 1,
        (M₀.edgeIndex e₂.val : ℝ) + 1,
        (M₀.edgeIndex e₁.val : ℝ) + M₀.edgeIndex e₂.val] : Fin 3 → ℝ) q *
      (N q).labelling.matrix.det = 0 := by
  set c := L.matrix.adjugate (L.tree t) with hc
  obtain ⟨x0, P0, hx0, hn0, hP0, hD0⟩ := hpic 0
  obtain ⟨x1, P1, hx1, hn1, hP1, hD1⟩ := hpic 1
  obtain ⟨x2, P2, hx2, hn2, hP2, hD2⟩ := hpic 2
  have d0 := R2.two_mul_det_eq h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he (N 0) (hN 0)
    (f 0) (hf 0) x0 hx0 hn0 (by simp) hP0
  have d1 := R2.two_mul_det_eq h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he (N 1) (hN 1)
    (f 1) (hf 1) x1 hx1 hn1 (by simp) hP1
  have d2 := R2.two_mul_det_eq h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he (N 2) (hN 2)
    (f 2) (hf 2) x2 hx2 hn2 (by simp) hP2
  rw [P0.contribution_eq_edgeData, hD0] at d0
  rw [P1.contribution_eq_edgeData, hD1] at d1
  rw [P2.contribution_eq_edgeData, hD2] at d2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton] at d0 d1 d2
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hk3 : (M₀.edgeIndex e₃.val : ℝ) = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val + 1 := by
    rw [hP']
    push_cast
    ring
  push_cast at d0 d1 d2 ⊢
  rw [hk3] at d0 d1 d2
  have hA : (1 : ℝ) ≤ M₀.edgeIndex e₁.val := by
    exact_mod_cast (M₀.toDTMorphism.edgeIndex_pos e₁.val : 0 < M₀.edgeIndex e₁.val)
  have hB : (1 : ℝ) ≤ M₀.edgeIndex e₂.val := by
    exact_mod_cast (M₀.toDTMorphism.edgeIndex_pos e₂.val : 0 < M₀.edgeIndex e₂.val)
  generalize (N 0).labelling.matrix.det = D0 at d0 ⊢
  generalize (N 1).labelling.matrix.det = D1 at d1 ⊢
  generalize (N 2).labelling.matrix.det = D2 at d2 ⊢
  have e0 := (eq_div_iff (two_ne_zero' ℝ)).mpr ((mul_comm _ _).trans d0)
  have e1 := (eq_div_iff (two_ne_zero' ℝ)).mpr ((mul_comm _ _).trans d1)
  have e2 := (eq_div_iff (two_ne_zero' ℝ)).mpr ((mul_comm _ _).trans d2)
  rw [e0, e1, e2]
  generalize (M₀.edgeIndex e₁.val : ℝ) = A at hA ⊢
  generalize (M₀.edgeIndex e₂.val : ℝ) = B at hB ⊢
  have : A + 1 ≠ 0 := by linarith
  have : B + 1 ≠ 0 := by linarith
  have : A ≠ 0 := by linarith
  have : B ≠ 0 := by linarith
  have : A + B ≠ 0 := by linarith
  have : A + B + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- DV19, §6.7, Case {w2} (Lemma 54): at a vertex `A'` above `w₀` with `r₀(A') = 0`, the terms
`c(ℓ e)/|e|` of its non-dangling edges above the two edges `a ≠ b` at `w₀` agree. There are no
such edges, or two, one above each of `a`, `b`, both of size `|A'|` and with one label. -/
theorem R2.r0_terms_eq (h : M₀.IsLimit M) (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (A' : V(M₀.graph))
    (hA' : M₀.toDTMorphism.vertexMap A' = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A' = 0) {a b : E(T.contract {t.val})} (ha : a ∈ W4.edgesAt t u)
    (hb : b ∈ W4.edgesAt t u) (hab : a ≠ b) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A'.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (c : Fin m → ℝ) :
    ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A'.val | M₀.toDTMorphism.edgeMap e = a},
        c (ℓ e) / M₀.edgeIndex e =
      ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A'.val | M₀.toDTMorphism.edgeMap e = b},
        c (ℓ e) / M₀.edgeIndex e := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hat : ∀ e ∈ M₀.graph.ndEdges A'.val, M₀.toDTMorphism.edgeMap e ∈ W4.edgesAt t u := by
    intro e he
    have := M₀.toDTMorphism.map_inc he.1
    rw [hA'] at this
    exact this
  have hI := inc_iff_of_degree_two hw ha hb hab
  -- the non-dangling edges above `s` at `A'`, when they are `{p, q}` and only `p` is above `s`
  have hfilt : ∀ (p q : E(M₀.graph)) (s : E(T.contract {t.val})),
      M₀.graph.ndEdges A'.val = {p, q} → M₀.toDTMorphism.edgeMap p = s →
      M₀.toDTMorphism.edgeMap q ≠ s →
      {e ∈ M₀.graph.ndEdges A'.val | M₀.toDTMorphism.edgeMap e = s} = {p} := by
    intro p q s hpq hp hq
    ext e
    simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
    rw [hpq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hes⟩
      · rfl
      · exact absurd hes hq
    · rintro rfl
      exact ⟨.inl rfl, hp⟩
  by_cases hd : M₀.graph.IsDanglingVertex A'.val
  · have hempty : ∀ s : E(T.contract {t.val}),
        {e ∈ M₀.graph.ndEdges A'.val | M₀.toDTMorphism.edgeMap e = s} = ∅ := fun s ↦ by
      ext e
      simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro he _
      have hee : e.val ∈ E(M₀.graph.deleteDangling) := by
        rw [edgeSet_deleteDangling]; exact ⟨e.prop, he.2⟩
      exact not_isDanglingVertex_of_inc hee he.1 hd
    rw [hempty a, hempty b]
  have hnd := h.ndDegree_mem hM hg hH A'
  have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph A'.prop hd
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnd
  have hpos := M₀.toDTMorphism.vertexIndex_pos A'
  rcases hnd with h0 | h2' | h3
  · omega
  · -- two edges, above `a` and `b`, of size `|A'|`, with one label
    obtain ⟨x, y, hxy, hS⟩ := Set.ncard_eq_two.mp
      (show (M₀.graph.ndEdges A'.val).ncard = 2 by rw [← ndDegree_eq_ncard_ndEdges, h2'])
    have hx : x ∈ M₀.graph.ndEdges A'.val := by rw [hS]; exact Set.mem_insert _ _
    have hy : y ∈ M₀.graph.ndEdges A'.val := by rw [hS]; exact Set.mem_insert_of_mem _ rfl
    have hreq := M₀.toDTMorphism.r_eq_of_ndEdges_eq_pair hdngM₀ hxy hS
    have hkx := M₀.toDTMorphism.edgeIndex_le_vertexIndex hx.1
    have hky := M₀.toDTMorphism.edgeIndex_le_vertexIndex hy.1
    rw [hr] at hreq
    have hφxy : M₀.toDTMorphism.edgeMap x ≠ M₀.toDTMorphism.edgeMap y := fun h' ↦ by
      have := M₀.toDTMorphism.edgeIndex_add_le_vertexIndex hx.1 hy.1 hxy h'
      omega
    have hsize : M₀.toDTMorphism.edgeIndex x = M₀.toDTMorphism.edgeIndex y := by omega
    have hsize' : M₀.edgeIndex x = M₀.edgeIndex y := hsize
    have hlab := label_eq_of_ndDegree_eq_two h hg ℓ hℓ h2' hx hy
    have hS' : M₀.graph.ndEdges A'.val = {y, x} := by rw [hS, Set.pair_comm]
    rcases (hI _).mp (hat x hx) with hxa | hxb <;> rcases (hI _).mp (hat y hy) with hya | hyb
    · exact absurd (hxa.trans hya.symm) hφxy
    · rw [hfilt x y a hS hxa (by rw [hyb]; exact Ne.symm hab),
        hfilt y x b hS' hyb (by rw [hxa]; exact hab), finsum_mem_singleton,
        finsum_mem_singleton, hlab, hsize']
    · rw [hfilt y x a hS' hya (by rw [hxb]; exact Ne.symm hab),
        hfilt x y b hS hxb (by rw [hya]; exact hab), finsum_mem_singleton,
        finsum_mem_singleton, hlab, hsize']
    · exact absurd (hxb.trans hyb.symm) hφxy
  · -- three edges: two above one edge at `w₀`, so `r₀ ≥ 1` (Lemma 54)
    exfalso
    obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Set.ncard_eq_three.mp
      (show (M₀.graph.ndEdges A'.val).ncard = 3 by rw [← ndDegree_eq_ncard_ndEdges, h3])
    have hx : x ∈ M₀.graph.ndEdges A'.val := by rw [hS]; exact Set.mem_insert _ _
    have hy : y ∈ M₀.graph.ndEdges A'.val := by
      rw [hS]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have hz : z ∈ M₀.graph.ndEdges A'.val := by
      rw [hS]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
    have hreq := M₀.toDTMorphism.r_eq_of_ndEdges_eq_triple hdngM₀ hxy hxz hyz hS
    rw [hr] at hreq
    have hkx := M₀.toDTMorphism.edgeIndex_le_vertexIndex hx.1
    have hky := M₀.toDTMorphism.edgeIndex_le_vertexIndex hy.1
    have hkz := M₀.toDTMorphism.edgeIndex_le_vertexIndex hz.1
    have hcnt : ¬ (M₀.toDTMorphism.edgeMap x ≠ M₀.toDTMorphism.edgeMap y ∧
        M₀.toDTMorphism.edgeMap x ≠ M₀.toDTMorphism.edgeMap z ∧
        M₀.toDTMorphism.edgeMap y ≠ M₀.toDTMorphism.edgeMap z) := fun ⟨h1, h2, h3⟩ ↦ by
      have hsub : ({M₀.toDTMorphism.edgeMap x, M₀.toDTMorphism.edgeMap y,
          M₀.toDTMorphism.edgeMap z} : Set E(T.contract {t.val})) ⊆ W4.edgesAt t u := by
        rintro _ (rfl | rfl | rfl)
        exacts [hat x hx, hat y hy, hat z hz]
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_eq_three.mpr ⟨_, _, _, h1, h2, h3, rfl⟩, W3.ncard_edgesAt, hw] at this
      omega
    by_cases h1 : M₀.toDTMorphism.edgeMap x = M₀.toDTMorphism.edgeMap y
    · have := M₀.toDTMorphism.edgeIndex_add_le_vertexIndex hx.1 hy.1 hxy h1
      omega
    · by_cases h2 : M₀.toDTMorphism.edgeMap x = M₀.toDTMorphism.edgeMap z
      · have := M₀.toDTMorphism.edgeIndex_add_le_vertexIndex hx.1 hz.1 hxz h2
        omega
      · have h3 : M₀.toDTMorphism.edgeMap y = M₀.toDTMorphism.edgeMap z := by
          by_contra h3
          exact hcnt ⟨h1, h2, h3⟩
        have := M₀.toDTMorphism.edgeIndex_add_le_vertexIndex hy.1 hz.1 hyz h3
        omega

/-- DV19, §6.7, Case {w2-r2-nd2} with `e₂`, `e₃` above one edge `a` at `w₀` (the paper takes
different edges, from no-return, which `M₀` has by Lemma 74; this is the leaf case that Lemma 73
misses). For a member, the picture at `A₀` is then a path of two edges: its middle vertex is in
case (r2), over an end of the contracted edge that is a leaf (so it gets no edge at `w₀`), and
the two leaves carry `f(e₂)`, `f(e₃)` in case (r0-nd2). So `k₂ = k₃ = 1` and the picture is `{(1,
ℓ₂), (1, ℓ₂)}`. -/
theorem R2.nd2_same_picture (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 2)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₂ = M₀.toDTMorphism.edgeMap e₃)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    P.edgeData = {(1, ℓ e₂.val), (1, ℓ e₂.val)} ∧ M₀.edgeIndex e₂.val = 1 ∧
      M₀.edgeIndex e₃.val = 1 ∧
      ∃ z : V(N.tree), N.tree.Inc N.edge.val z.val ∧ N.side f z ∩ W4.edgesAt t u = ∅ := by
  classical
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have : Finite E(N.datum.graph) := by
    have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
    rw [edgeSet_graph]; infer_instance
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₂.prop.2 (hd.2 _ e₂.prop.1)
  obtain ⟨y, B, e₀, gl, hxy, hBi, hei, hgi, hlink, hes, hxy', hends, hndB, h85, hrs, hover,
    hguniq, hsidex, hside, hgsize, hgnd, hnd0, hmapg, hmap0, hmap0g, hcls, hlb, hnolift, hlb2, -,
    hsideAt, -, -, -⟩ := fibre_kit h huv hM hg A₀ hA₀ hndA ℓ hℓ N hN f hf x hx hP
  have hnd2 : ∀ k, N.datum.graph.ndDegree (B k).val = 2 := fun k ↦ by
    have := hndB k; omega
  rw [hr] at hrs
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  have hrle : ∀ k, N.datum.toDTMorphism.r (B k) ≤ 2 := fun k ↦ by
    rw [← hrs]
    exact Finset.single_le_sum (fun j _ ↦ N.datum.toDTMorphism.r_nonneg (B j)) (Finset.mem_univ k)
  have hpair : ∀ k k', k ≠ k' →
      N.datum.toDTMorphism.r (B k) + N.datum.toDTMorphism.r (B k') ≤ 2 := fun k k' hkk' ↦ by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k, k'})
      (f := fun j ↦ N.datum.toDTMorphism.r (B j)) fun j _ _ ↦ N.datum.toDTMorphism.r_nonneg _
    rwa [Finset.sum_pair hkk', hrs] at this
  -- two edges with one image force `r = 2`
  have hr2 : ∀ k (z z' : E(N.datum.graph)), z ∈ N.datum.graph.ndEdges (B k).val →
      z' ∈ N.datum.graph.ndEdges (B k).val → z ≠ z' →
      N.datum.toDTMorphism.edgeMap z = N.datum.toDTMorphism.edgeMap z' →
      N.datum.toDTMorphism.r (B k) = 2 := by
    intro k z z' hz hz' hzz' hm
    have := hrle k
    have := N.datum.toDTMorphism.r_nonneg (B k)
    rcases (show N.datum.toDTMorphism.r (B k) = 0 ∨ N.datum.toDTMorphism.r (B k) = 1 ∨
        N.datum.toDTMorphism.r (B k) = 2 by omega) with h0 | h1 | h2
    · exact absurd ((DTMorphism.local_r0_nd2 hcmN hdngN h0 (hnd2 k)).1 hz hz' hm) hzz'
    · exact absurd ((DTMorphism.local_r1_nd2 hcmN hdngN h1 (hnd2 k)).1 hz hz' hm) hzz'
    · exact h2
  -- at an `r = 2` vertex both edges have one image and size one (case (r2))
  have hr2same : ∀ k, N.datum.toDTMorphism.r (B k) = 2 →
      ∀ z ∈ N.datum.graph.ndEdges (B k).val, ∀ z' ∈ N.datum.graph.ndEdges (B k).val,
        N.datum.toDTMorphism.edgeMap z = N.datum.toDTMorphism.edgeMap z' := by
    intro k hk z hz z' hz'
    obtain ⟨-, -, -, z₁, z₂, hS, -, hm, -, -⟩ :=
      DTMorphism.local_r2 hcmN hdngN (.inl (hnd2 k)) hk
    rw [hS] at hz hz'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
    exacts [rfl, hm, hm.symm, rfl]
  have hr2size : ∀ k, N.datum.toDTMorphism.r (B k) = 2 →
      ∀ z ∈ N.datum.graph.ndEdges (B k).val, N.datum.toDTMorphism.edgeIndex z = 1 := by
    intro k hk z hz
    obtain ⟨-, -, -, z₁, z₂, hS, -, -, h1, h2⟩ :=
      DTMorphism.local_r2 hcmN hdngN (.inl (hnd2 k)) hk
    rw [hS] at hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [h1, h2]
  -- no lift at an `r = 2` vertex with a picture edge
  have hr2pic : ∀ k, N.datum.toDTMorphism.r (B k) = 2 → ∀ (i : Fin P.length)
      (ε : M₀.graph.ndEdges A₀.val), N.datum.graph.Inc (e₀ i).val (B k).val →
      ¬ N.datum.graph.Inc (gl ε).val (B k).val := fun k hk i ε hi hε ↦
    hmap0g i ε (hr2same k hk _ ⟨hi, hnd0 i⟩ _ ⟨hε, hgnd ε⟩)
  -- a vertex inside the path has `r = 2`
  have hmid : ∀ (k : Fin (P.length + 1)) (j j' : Fin P.length), k.val = j.val + 1 →
      j'.val = j.val + 1 → N.datum.toDTMorphism.r (B k) = 2 := by
    intro k j j' hkj hjj'
    have hc : k = j.succ := Fin.ext (by rw [Fin.val_succ]; omega)
    have hc' : k = j'.castSucc := Fin.ext (by rw [Fin.val_castSucc]; omega)
    refine hr2 k (e₀ j) (e₀ j') ⟨by rw [hc]; exact (hlink j).inc_right, hnd0 j⟩
      ⟨by rw [hc']; exact (hlink j').inc_left, hnd0 j'⟩ (fun h' ↦ ?_) (hmap0 j j')
    have := congrArg Fin.val (hei h')
    omega
  -- every vertex of a path with an edge meets a picture edge
  have hpicAt : 1 ≤ P.length → ∀ k : Fin (P.length + 1), ∃ j : Fin P.length,
      N.datum.graph.Inc (e₀ j).val (B k).val := by
    intro h1 k
    rcases Nat.lt_or_ge k.val P.length with hk' | hk'
    · refine ⟨⟨k.val, hk'⟩, ?_⟩
      have := (hlink ⟨k.val, hk'⟩).inc_left
      rwa [show (⟨k.val, hk'⟩ : Fin P.length).castSucc = k from Fin.ext rfl] at this
    · refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
      have := (hlink ⟨k.val - 1, by omega⟩).inc_right
      rwa [show (⟨k.val - 1, by omega⟩ : Fin P.length).succ = k from
        Fin.ext (by rw [Fin.val_succ]; change k.val - 1 + 1 = k.val; omega)] at this
  obtain ⟨k2, hk2⟩ := hover e₂
  obtain ⟨k3, hk3⟩ := hover e₃
  have h23 : gl e₂ ≠ gl e₃ := fun h' ↦ he (hgi h')
  have hzinc : ∀ k, N.tree.Inc N.edge.val (B k).val.1.val := fun k ↦ by
    rcases hxy' k with h' | h' <;> rw [h']
    exacts [hx, hxy.inc_right]
  -- both lifts lie over the end that gets `a`
  have hsame : (B k2).val.1 = (B k3).val.1 := by
    have h2 := hside e₃ k3 hk3
    rw [← hφ] at h2
    exact (hsideAt e₂ k2 _ (hzinc k3) hk2).mp h2
  -- the picture has two edges
  have hlen : P.length = 2 := by
    rcases Nat.lt_or_ge P.length 1 with h0 | h1
    · -- one vertex with both lifts and `r = 2`: it lies over a leaf, yet gets `a`
      exfalso
      have hall : ∀ k k' : Fin (P.length + 1), k = k' := fun k k' ↦ Fin.ext (by omega)
      have hr2' : N.datum.toDTMorphism.r (B k2) = 2 := by
        rw [← hrs, Finset.sum_eq_single k2 (fun j _ hj ↦ absurd (hall j k2) hj) (by simp)]
      have hdeg := (DTMorphism.local_r2 hcmN hdngN (.inl (hnd2 k2)) hr2').2.1
      have hpos : 0 < (N.side f (B k2).val.1 ∩ W4.edgesAt t u).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hside e₂ k2 hk2, hat e₂⟩
      have := one_add_ncard_side_le_degree (u := u) N f _ (hzinc k2)
      change N.tree.degree (B k2).val.1.val = 1 at hdeg
      omega
    · by_contra hne
      rcases (show P.length = 1 ∨ 3 ≤ P.length by omega) with h1' | h3
      · -- one edge: the lifts sit at its two ends, over different ends of the contracted edge
        set i : Fin P.length := ⟨0, by omega⟩
        have hk01 : ∀ k : Fin (P.length + 1), k = i.castSucc ∨ k = i.succ := fun k ↦ by
          rcases Nat.lt_or_ge k.val 1 with hk' | hk'
          · exact .inl (Fin.ext (by rw [Fin.val_castSucc]; change k.val = 0; omega))
          · exact .inr (Fin.ext (by
              rw [Fin.val_succ]; change k.val = 0 + 1; have := k.isLt; omega))
        have hinc0 : ∀ k, N.datum.graph.Inc (e₀ i).val (B k).val := fun k ↦ by
          rcases hk01 k with rfl | rfl
          · exact (hlink i).inc_left
          · exact (hlink i).inc_right
        have hk23 : k2 ≠ k3 := by
          rintro rfl
          have := three_le_ndDegree ⟨hinc0 k2, hnd0 i⟩ ⟨hk2, hgnd e₂⟩ ⟨hk3, hgnd e₃⟩
            (fun h' ↦ hmap0g i e₂ (congrArg _ h')) (fun h' ↦ hmap0g i e₃ (congrArg _ h')) h23
          rw [hnd2] at this
          omega
        rcases hk01 k2 with h2 | h2 <;> rcases hk01 k3 with h3 | h3
        · exact hk23 (h2.trans h3.symm)
        · exact hends i (by rw [← h2, ← h3]; exact hsame)
        · exact hends i (by rw [← h2, ← h3]; exact hsame.symm)
        · exact hk23 (h2.trans h3.symm)
      · -- three edges or more: two vertices with `r = 2`
        obtain ⟨c1, hc1⟩ : ∃ c : Fin (P.length + 1), c.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
        obtain ⟨c2, hc2⟩ : ∃ c : Fin (P.length + 1), c.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
        have := hmid c1 ⟨0, by omega⟩ ⟨1, by omega⟩ hc1 rfl
        have := hmid c2 ⟨1, by omega⟩ ⟨2, by omega⟩ hc2 rfl
        have := hpair c1 c2 (fun h' ↦ by have := congrArg Fin.val h'; omega)
        omega
  -- the middle vertex: case (r2), pictures edges of size one, over a leaf
  obtain ⟨c1, hc1⟩ : ∃ c : Fin (P.length + 1), c.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hrc := hmid c1 ⟨0, by omega⟩ ⟨1, by omega⟩ hc1 rfl
  have hatc : ∀ j : Fin P.length, N.datum.graph.Inc (e₀ j).val (B c1).val := by
    intro j
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with h' | h'
    · rw [show c1 = j.succ from Fin.ext (by rw [Fin.val_succ]; omega)]
      exact (hlink j).inc_right
    · rw [show c1 = j.castSucc from Fin.ext (by rw [Fin.val_castSucc]; omega)]
      exact (hlink j).inc_left
  have hone : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (gl ε).val (B k).val → M₀.edgeIndex ε.val = 1 := by
    intro ε k hε
    obtain ⟨j, hj⟩ := hpicAt (by omega) k
    have hkc : k ≠ c1 := fun h' ↦ hr2pic c1 hrc j ε (hatc j) (h' ▸ hε)
    have hr0 : N.datum.toDTMorphism.r (B k) = 0 := by
      have := hpair k c1 hkc
      have := N.datum.toDTMorphism.r_nonneg (B k)
      omega
    have hsz := (DTMorphism.local_r0_nd2 hcmN hdngN hr0 (hnd2 k)).2.2
    have e1 := (hsz (gl ε) ⟨hε, hgnd ε⟩).trans (hsz (e₀ j) ⟨hj, hnd0 j⟩).symm
    have e2 := hr2size c1 hrc (e₀ j) ⟨hatc j, hnd0 j⟩
    rw [← hgsize ε]
    exact e1.trans e2
  have hsize1 : ∀ j, P.edgeSize j = 1 := fun j ↦
    (hes j).symm.trans (hr2size c1 hrc _ ⟨hatc j, hnd0 j⟩)
  have hlabel : ∀ j, P.edgeLabel j = ℓ e₂.val := by
    intro j
    obtain ⟨j', hj'⟩ := hpicAt (by omega) k2
    exact (hlb2 j j' c1 (hnd2 c1) (hatc j) (hatc j')).trans (hlb j' k2 e₂ (hnd2 k2) hj' hk2)
  have hD : P.edgeData = {(1, ℓ e₂.val), (1, ℓ e₂.val)} := by
    rw [P.edgeData_of_length_eq_two hlen, hsize1, hsize1, hlabel, hlabel]
  have hdeg := (DTMorphism.local_r2 hcmN hdngN (.inl (hnd2 c1)) hrc).2.1
  have hle := one_add_ncard_side_le_degree (u := u) N f _ (hzinc c1)
  change N.tree.degree (B c1).val.1.val = 1 at hdeg
  have h0 : (N.side f (B c1).val.1 ∩ W4.edgesAt t u).ncard = 0 := by omega
  exact ⟨hD, hone e₂ k2 hk2, hone e₃ k3 hk3, (B c1).val.1, hzinc c1,
    (Set.ncard_eq_zero (Set.toFinite _)).mp h0⟩

end W2

section Self

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

namespace W2

/-- DV19, §6.7, Case {w2-r2-nd2}: the two non-dangling edges at the vertex `A₀` with `r₀(A₀) = 2`
lie above different edges at `w₀`. The paper gets this from no-return, which `M₀` has by Lemma
74; here only `M` full-dimensional is used, which also covers the leaf case that Lemma 73 misses.
Otherwise `det A_M = σ(P) = 2c(ℓ₂)` at the leaf end of `t` (`R2.nd2_same_picture`, `R2.det_eq`),
and Lemma 84 above the two edges `a`, `b` at `w₀`, where each vertex with `r₀ = 0` gives the same
terms to both (`R2.r0_terms_eq`) and `A₀` gives `2c(ℓ₂)` above `a` and nothing above `b`, forces
`c(ℓ₂) = 0`: against `det A_M ≠ 0`. -/
theorem R2.nd2_edgeMap_ne (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 2) (L : M.Labelling m m)
    (e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃) :
    M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ := by
  classical
  intro hφ
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have := Fintype.ofFinite V(M₀.graph)
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1 := by omega
  have hgM : 2 ≤ M.graph.genus := IsFD.two_le_genus hM
  have hC := h.change_add_degree huv hg hcmM
  rw [hw] at hC
  have hch2 : M₀.toDTMorphism.change (contractVertex {t.val} u) = 2 := by
    push_cast at hC
    omega
  set c := L.matrix.adjugate (L.tree t) with hc
  -- the labels `ℓg e₀` of the edges of `H(M)` through the edges of `G₀`
  set ℓg : E(M₀.graph) → Fin m := fun e₀ ↦
    if hx : ∃ hh : E(combinatorialType M.graph), h.edgeOver e₀.val ∈ hh.val then
      L.source hx.choose else L.tree t with hℓdef
  have hℓ' : ∀ e : E(M₀.graph), ¬ M₀.graph.IsDanglingEdge e.val →
      ∃ hh : E(combinatorialType M.graph), h.edgeOver e.val ∈ hh.val ∧ L.source hh = ℓg e := by
    intro e he
    have hx : ∃ hh : E(combinatorialType M.graph), h.edgeOver e.val ∈ hh.val := by
      have hd : ¬ M.graph.IsDanglingEdge (h.edgeOver e.val) :=
        fun hd ↦ he ((h.isDanglingEdge_edgeOver_iff hg _).mp hd)
      have hmE : h.edgeOver e.val ∈ E(M.graph.deleteDangling) := by
        rw [edgeSet_deleteDangling]; exact ⟨M.mem_edgeSet_graph' _, hd⟩
      exact ⟨⟨_, chain_mem_edgeSet_combinatorialType M.connected_graph hgM hmE⟩,
        mem_chain_self hmE⟩
    refine ⟨hx.choose, hx.choose_spec, ?_⟩
    simp only [hℓdef, hx, ↓reduceDIte]
  have hℓA : ∀ A' : V(M₀.graph), ∀ e ∈ M₀.graph.ndEdges A'.val, ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ hh : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          hh.val ∧ L.source hh = ℓg e := by
    intro A' e he j hj
    obtain ⟨hh, hmem, hl⟩ := hℓ' e he.2
    refine ⟨hh, ?_, hl⟩
    have : h.edgeOver e.val = ⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ := by
      obtain ⟨⟨s', q⟩, hs'⟩ := e
      dsimp only at hj ⊢
      subst hj
      rfl
    rw [← this]
    exact hmem
  have hat : ∀ e ∈ M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap e ∈ W4.edgesAt t u := by
    intro e he'
    have := M₀.toDTMorphism.map_inc he'.1
    rw [hA₀] at this
    exact this
  -- `M` as a member, its picture at `A₀`, and `det A_M` at the leaf end
  have hN₀ : (CompatibleMember.self L h hm).datum.InPStar g M₀ :=
    InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩
  have hf₀ : CompatibleVia L (CompatibleMember.self L h hm).labelling (Iso.refl M₀) :=
    CompatibleVia.refl L
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₂.prop.2 (hd.2 _ e₂.prop.1)
  obtain ⟨P₀, hP₀⟩ := exists_hasPictureVia_of_r_le_two h huv hM hg A₀ hA₀ hr.le hndA (by omega)
    (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀)
  obtain ⟨hD, hk2, hk3, z, hz, hz0⟩ := R2.nd2_same_picture h huv hM hg A₀ hA₀ hr hnd ℓg
    (hℓA A₀) e₂ e₃ he hφ (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀) hf₀ u huv.inc_left hP₀
  have hdet := R2.det_eq h huv hM hg hH hw A₀ hA₀ hr ℓg (hℓA A₀) (CompatibleMember.self L h hm)
    hN₀ (Iso.refl M₀) hf₀ z hz (by rw [hz0, Set.ncard_empty]; omega) hP₀
  have hempty : {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈
      (CompatibleMember.self L h hm).side (Iso.refl M₀) z} = ∅ := by
    ext e
    simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro he' hsz
    have : M₀.toDTMorphism.edgeMap e ∈
        (CompatibleMember.self L h hm).side (Iso.refl M₀) z ∩ W4.edgesAt t u := ⟨hsz, hat e he'⟩
    rw [hz0] at this
    exact this
  rw [hempty, finsum_mem_empty, sub_zero, P₀.contribution_eq_edgeData, hD] at hdet
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_one, div_one] at hdet
  change L.matrix.det = _ at hdet
  -- Lemma 84 above `a = φ₀(e₂)` and the other edge `b` at `w₀`
  have hE2 : (W4.edgesAt t u).ncard = 2 := W3.ncard_edgesAt.trans hw
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ W4.edgesAt t u, b ≠ M₀.toDTMorphism.edgeMap e₂ :=
    (Set.one_lt_ncard_iff_nontrivial.mp (by omega)).exists_ne _
  have hND : M₀.graph.ndEdges A₀.val = {e₂.val, e₃.val} := by
    have hne : e₂.val ≠ e₃.val := fun h' ↦ he (Subtype.ext h')
    refine (Set.eq_of_subset_of_ncard_le (by rintro _ (rfl | rfl); exacts [e₂.prop, e₃.prop])
      ?_ (Set.toFinite _)).symm
    rw [Set.ncard_pair hne, ← ndDegree_eq_ncard_ndEdges, hnd]
  have hFa : ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val |
      M₀.toDTMorphism.edgeMap e = M₀.toDTMorphism.edgeMap e₂}, c (ℓg e) / M₀.edgeIndex e =
      c (ℓg e₂.val) + c (ℓg e₂.val) := by
    have hset : {e ∈ M₀.graph.ndEdges A₀.val |
        M₀.toDTMorphism.edgeMap e = M₀.toDTMorphism.edgeMap e₂} = {e₂.val, e₃.val} := by
      ext e
      have hmem := Set.ext_iff.mp hND e
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hmem]
      constructor
      · exact fun h' ↦ h'.1
      · rintro (rfl | rfl)
        · exact ⟨.inl rfl, rfl⟩
        · exact ⟨.inr rfl, hφ.symm⟩
    rw [hset, finsum_mem_pair (fun h' ↦ he (Subtype.ext h')), hk2, hk3,
      label_eq_of_ndDegree_eq_two h hg ℓg (hℓA A₀) hnd e₃.prop e₂.prop]
    push_cast
    ring
  have hFb : ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = b},
      c (ℓg e) / M₀.edgeIndex e = 0 := by
    have hset : {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = b} = ∅ := by
      ext e
      simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro he' heb
      rw [hND] at he'
      rcases he' with rfl | rfl
      · exact hba heb.symm
      · exact hba (heb.symm.trans hφ.symm)
    rw [hset, finsum_mem_empty]
  set Sw : Set V(M₀.graph) :=
    {A' | M₀.toDTMorphism.vertexMap A' = contractVertex {t.val} u} with hSw
  set F : E(T.contract {t.val}) → V(M₀.graph) → ℝ := fun s A' ↦
    ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A'.val | M₀.toDTMorphism.edgeMap e = s},
      c (ℓg e) / M₀.edgeIndex e with hF
  have hLa : ∑ A' : V(M₀.graph), (if A' ∈ Sw then F (M₀.toDTMorphism.edgeMap e₂) A' else 0) =
      0 := by
    rw [← finsum_eq_sum_of_fintype]
    exact (finsum_congr fun A' ↦ finsum_eq_if.symm).trans
      (W3.sum_ndEdges_edgeMap_eq_zero h hg ℓg hℓ' (hat e₂ e₂.prop))
  have hLb : ∑ A' : V(M₀.graph), (if A' ∈ Sw then F b A' else 0) = 0 := by
    rw [← finsum_eq_sum_of_fintype]
    exact (finsum_congr fun A' ↦ finsum_eq_if.symm).trans
      (W3.sum_ndEdges_edgeMap_eq_zero h hg ℓg hℓ' hb)
  -- termwise: the two sides differ only at `A₀`
  have hterm : ∀ A' : V(M₀.graph),
      (if A' ∈ Sw then F (M₀.toDTMorphism.edgeMap e₂) A' else 0) =
        (if A' ∈ Sw then F b A' else 0) +
          (if A' = A₀ then F (M₀.toDTMorphism.edgeMap e₂) A₀ - F b A₀ else 0) := by
    intro A'
    by_cases hW : A' ∈ Sw
    · by_cases hAA : A' = A₀
      · subst hAA
        simp only [hW, ↓reduceIte]
        ring
      · simp only [hW, hAA, ↓reduceIte, add_zero]
        have hW' : M₀.toDTMorphism.vertexMap A' = contractVertex {t.val} u := hW
        have hr0 : M₀.toDTMorphism.r A' = 0 := by
          have h1 := W2.r_add_r_le_change M₀ hAA (hW'.trans hA₀.symm)
          have h2 := M₀.toDTMorphism.r_nonneg A'
          rw [hW', hch2, hr] at h1
          omega
        exact R2.r0_terms_eq h hM hg hH' hw A' hW' hr0 (hat e₂ e₂.prop) hb (Ne.symm hba) ℓg
          (hℓA A') c
    · have hAA : A' ≠ A₀ := fun h' ↦ hW (h' ▸ hA₀)
      simp only [hW, hAA, ↓reduceIte, add_zero]
  rw [Finset.sum_congr rfl fun A' _ ↦ hterm A', Finset.sum_add_distrib, hLb, zero_add] at hLa
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hLa
  have h0 : c (ℓg e₂.val) = 0 := by
    have : F (M₀.toDTMorphism.edgeMap e₂) A₀ = c (ℓg e₂.val) + c (ℓg e₂.val) := hFa
    have hb0 : F b A₀ = 0 := hFb
    linarith
  refine L.det_matrix_ne_zero hM ?_
  rw [hdet]
  change c (ℓg e₂.val) + c (ℓg e₂.val) = 0
  rw [h0]
  ring

end W2

end Self

end GluingDatum

end DV19
