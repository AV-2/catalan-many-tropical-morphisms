/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W2Pictures

/-!
# Case {w2}: the contribution of an `r₀ = 0` vertex

DV19, §6.7, Case {w2}, the unlabelled paragraph L3578–3584 (`W2.contribution_r0`), moved here
from Constructions/W2 so that the balance rows (Constructions/W2Balance) can use it below
Constructions/W2.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

namespace W2

/-- DV19, §6.7, Case {w2}, L3578–3584 (unlabelled; it needs its own row). A vertex `A₀` above
`w₀` with `r₀(A₀) = 0` contributes, at an end `x` that gets at most one of the edges at `w₀`, the
terms of its non-dangling edges above the edges at `x`. That is `0` at the leaf end of `T_∅`
(Rem. 51), and `s = σ₀(J₀, 2) = σ₀(J₀, 3)` on `T₂`. -/
theorem contribution_r0 (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 0) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard ≤ 1)
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) (c : Fin m → ℝ) :
    P.contribution c =
      ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x},
      c (ℓ e) / M₀.edgeIndex e := by
  -- `r₀(A₀) = 0`, so the directions of `Neigh_nd(A₀)` are distinct edges at `w₀`; there are two,
  -- so `nd(A₀) ∈ {0, 2}`. For `nd = 2`, by {aux-r0-nd2} the picture is one edge of size `|A₀|`
  -- exactly when the two directions are on different sides.
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  obtain ⟨y', hy'⟩ := hx
  set y : V(N.tree) := ⟨y', hy'.right_mem⟩
  have hxy : N.tree.IsLink N.edge.val x.val y.val := hy'
  have hat : ∀ e ∈ M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap e ∈ W4.edgesAt t u :=
    fun e he ↦ by
      have := M₀.toDTMorphism.map_inc he.1
      rw [hA₀] at this
      exact this
  have hsideYn : ∀ z ∈ W4.edgesAt t u, z ∈ N.side f y ↔ z ∉ N.side f x := fun z hz ↦
    N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy hz
  -- the label of a picture edge is the label of each non-dangling edge it comes from
  have hlabel : ∀ (i : Fin P.length) (e : E(M₀.graph)), e ∈ M₀.graph.ndEdges A₀.val →
      (∀ j : Fin d, Quotient.mk _ j = e.val.2 → ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = P.edgeLabel i) → P.edgeLabel i = ℓ e := fun i e he hP' ↦ by
    obtain ⟨j, hj⟩ := Quotient.exists_rep e.val.2
    obtain ⟨h₁, hm₁, hl₁⟩ := hP' j hj
    obtain ⟨h₂, hm₂, hl₂⟩ := hℓ e he j hj
    rw [← hl₁, ← hl₂,
      Subtype.ext ((val_eq_chain_of_mem hm₁).trans (val_eq_chain_of_mem hm₂).symm)]
  -- a picture of length 1
  have hone : ∀ (e : E(M₀.graph)), P.length = 1 → (∀ i, P.edgeLabel i = ℓ e) →
      (∀ i, P.edgeSize i = M₀.edgeIndex e) → P.contribution c = c (ℓ e) / M₀.edgeIndex e := by
    intro e hl1 hl hs
    unfold LocalPicture.contribution
    have hi : ∀ i : Fin P.length, c (P.edgeLabel i) / (P.edgeSize i : ℝ) =
        c (ℓ e) / M₀.edgeIndex e := fun i ↦ by rw [hl i, hs i]
    rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hl1, one_smul]
  have hinjA := IsLimit.injOn_ndEdges_of_r_eq_zero h hM hg hH A₀ hr
  have hE2 : (W4.edgesAt t u).ncard = 2 := W3.ncard_edgesAt.trans hw
  rcases IsLimit.ndDegree_mem h hM hg hH A₀ with h0 | h2 | h3
  · -- `nd(A₀) = 0`: `A₀` is dangling, so no non-dangling vertex contracts to `f(A₀)`
    exfalso
    have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
    have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
    have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
    have hd : M₀.graph.IsDanglingVertex A₀.val := by
      by_contra hnd
      have := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph A₀.prop hnd
      rw [Set.mem_singleton_iff.mp h0] at this
      omega
    have hd' := (N.isDanglingVertex_vertexEquiv_iff f A₀).mpr hd
    obtain ⟨B, -, -, -, hBr, -⟩ := hP
    obtain ⟨hc, hnd⟩ := (hBr (B 0)).mp ⟨0, rfl⟩
    exact hnd ((N.isLimit.isDanglingVertex_iff (N.genus_limit hM hg hN f) _).mp hd' _ hc)
  · -- `nd(A₀) = 2`
    have hnd : M₀.graph.ndDegree A₀.val = 2 := h2
    have aux := IsLimit.aux_r0_nd2 h huv hM hg A₀ hA₀ hr hnd N hN f hf hP
    obtain ⟨eα, eβ, hαβ, hE⟩ := Set.ncard_eq_two.mp (show (M₀.graph.ndEdges A₀.val).ncard = 2 by
      rw [← ndDegree_eq_ncard_ndEdges, hnd])
    have hαmem : eα ∈ M₀.graph.ndEdges A₀.val := hE ▸ Set.mem_insert _ _
    have hβmem : eβ ∈ M₀.graph.ndEdges A₀.val := hE ▸ Set.mem_insert_of_mem _ rfl
    have hab : M₀.toDTMorphism.edgeMap eα ≠ M₀.toDTMorphism.edgeMap eβ := fun h' ↦
      hαβ (hinjA hαmem hβmem h')
    have hsize : ∀ e ∈ M₀.graph.ndEdges A₀.val, M₀.edgeIndex e = M₀.vertexIndex A₀ :=
      M₀.toDTMorphism.edgeIndex_eq_vertexIndex_of_r_eq_zero hr hnd fun e _ hd ↦ hdngM₀.2 e hd
    have hlab : ∀ i, P.edgeLabel i = ℓ eα ∧ P.edgeLabel i = ℓ eβ := fun i ↦
      ⟨hlabel i eα hαmem (aux.2.2.2.2 i eα hαmem), hlabel i eβ hβmem (aux.2.2.2.2 i eβ hβmem)⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx1 with h0' | h1'
    · -- no edge at `w₀` on the side of `x`: both directions are on the side of `y`
      have hS0 : N.side f x ∩ W4.edgesAt t u = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0'
      have hnot : ∀ e ∈ M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap e ∉ N.side f x :=
        fun e he hx' ↦ by
          have : M₀.toDTMorphism.edgeMap e ∈ N.side f x ∩ W4.edgesAt t u := ⟨hx', hat e he⟩
          rw [hS0] at this
          exact this
      have hset : {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun e ⟨he, hx'⟩ ↦ hnot e he hx'
      rw [hset, finsum_mem_empty]
      exact LocalPicture.contribution_of_length_eq_zero _ (aux.2.1.mpr ⟨y, hxy.inc_right,
        fun e he ↦ (hsideYn _ (hat e he)).mpr (hnot e he)⟩) c
    · -- one edge `a` at `w₀` on the side of `x`
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1'
      have hsideX : ∀ z ∈ W4.edgesAt t u, z ∈ N.side f x ↔ z = a := fun z hz ↦ by
        constructor
        · intro h'
          have : z ∈ N.side f x ∩ W4.edgesAt t u := ⟨h', hz⟩
          rw [ha] at this
          exact this
        · rintro rfl
          have : z ∈ N.side f x ∩ W4.edgesAt t u := by rw [ha]; rfl
          exact this.1
      have hsideY : ∀ z ∈ W4.edgesAt t u, z ∈ N.side f y ↔ z ≠ a := fun z hz ↦ by
        rw [hsideYn z hz, hsideX z hz]
      have hset0 : {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x} =
          {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = a} := by
        ext e
        constructor
        · rintro ⟨he, hx'⟩
          exact ⟨he, (hsideX _ (hat e he)).mp hx'⟩
        · rintro ⟨he, hea⟩
          exact ⟨he, (hsideX _ (hat e he)).mpr hea⟩
      rw [hset0]
      -- the picture has no edge iff both directions are on one side
      have hzero : P.length = 0 ↔ (M₀.toDTMorphism.edgeMap eα = a ↔
          M₀.toDTMorphism.edgeMap eβ = a) := by
        rw [aux.2.1]
        constructor
        · rintro ⟨z, hz, hzall⟩
          have hza := hzall eα hαmem
          have hzb := hzall eβ hβmem
          rcases hz.eq_or_eq_of_isLink hxy with hzx | hzy
          · obtain rfl : z = x := Subtype.ext hzx
            rw [hsideX _ (hat _ hαmem)] at hza
            rw [hsideX _ (hat _ hβmem)] at hzb
            exact ⟨fun _ ↦ hzb, fun _ ↦ hza⟩
          · obtain rfl : z = y := Subtype.ext hzy
            rw [hsideY _ (hat _ hαmem)] at hza
            rw [hsideY _ (hat _ hβmem)] at hzb
            exact ⟨fun h' ↦ absurd h' hza, fun h' ↦ absurd h' hzb⟩
        · intro hiff
          by_cases hα : M₀.toDTMorphism.edgeMap eα = a
          · refine ⟨x, hxy.inc_left, fun e he ↦ ?_⟩
            rw [hE] at he
            rcases he with rfl | rfl
            · exact (hsideX _ (hat _ hαmem)).mpr hα
            · exact (hsideX _ (hat _ hβmem)).mpr (hiff.mp hα)
          · refine ⟨y, hxy.inc_right, fun e he ↦ ?_⟩
            rw [hE] at he
            rcases he with rfl | rfl
            · exact (hsideY _ (hat _ hαmem)).mpr hα
            · exact (hsideY _ (hat _ hβmem)).mpr fun hb ↦ hα (hiff.mpr hb)
      have hset : {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = a} =
          (if M₀.toDTMorphism.edgeMap eα = a then {eα} else ∅) ∪
            (if M₀.toDTMorphism.edgeMap eβ = a then {eβ} else ∅) := by
        ext e
        rw [hE]
        constructor
        · rintro ⟨rfl | rfl, he⟩
          · left
            rw [ite_eq_left he]
            rfl
          · right
            rw [ite_eq_left he]
            rfl
        · rintro (he | he)
          · split_ifs at he with h'
            · rw [Set.mem_singleton_iff.mp he]; exact ⟨.inl rfl, h'⟩
            · exact he.elim
          · split_ifs at he with h'
            · rw [Set.mem_singleton_iff.mp he]; exact ⟨.inr rfl, h'⟩
            · exact he.elim
      rw [hset]
      by_cases hα : M₀.toDTMorphism.edgeMap eα = a <;>
        by_cases hβ : M₀.toDTMorphism.edgeMap eβ = a
      · exact absurd (hα.trans hβ.symm) hab
      · have hl1 : P.length = 1 := by
          have := aux.1
          have := mt hzero.mp (by tauto)
          omega
        simp only [hα, hβ, ↓reduceIte, Set.union_empty, finsum_mem_singleton]
        exact hone eα hl1 (fun i ↦ (hlab i).1) fun i ↦ (aux.2.2.2.1 i).trans (hsize eα hαmem).symm
      · have hl1 : P.length = 1 := by
          have := aux.1
          have := mt hzero.mp (by tauto)
          omega
        simp only [hα, hβ, ↓reduceIte, Set.empty_union, finsum_mem_singleton]
        exact hone eβ hl1 (fun i ↦ (hlab i).2) fun i ↦ (aux.2.2.2.1 i).trans (hsize eβ hβmem).symm
      · simp only [hα, hβ, ↓reduceIte, Set.union_empty, finsum_mem_empty]
        exact LocalPicture.contribution_of_length_eq_zero _ (hzero.mpr (by tauto)) c
  · -- `nd(A₀) = 3` is impossible: three distinct directions among the two edges at `w₀`
    exfalso
    have hsub : M₀.toDTMorphism.edgeMap '' M₀.graph.ndEdges A₀.val ⊆ W4.edgesAt t u :=
      Set.image_subset_iff.mpr hat
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hinjA.ncard_image, ← ndDegree_eq_ncard_ndEdges, Set.mem_singleton_iff.mp h3, hE2] at this
    omega


omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- At a vertex `A₀` of `G₀` with two non-dangling edges, both lie in one chain (`A₀` is divalent
in the core), so their labels `ℓ` (through the edges of `H(M)` over them) agree. -/
theorem label_eq_of_ndDegree_eq_two (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    {L : M.Labelling m m} {A₀ : V(M₀.graph)} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (hnd : M₀.graph.ndDegree A₀.val = 2) {e e' : E(M₀.graph)} (he : e ∈ M₀.graph.ndEdges A₀.val)
    (he' : e' ∈ M₀.graph.ndEdges A₀.val) : ℓ e = ℓ e' := by
  obtain ⟨hh, hmem, hl⟩ := W3.exists_mem_source_eq h ℓ hℓ he
  obtain ⟨hh', hmem', hl'⟩ := W3.exists_mem_source_eq h ℓ hℓ he'
  have hdeg : M₀.graph.deleteDangling.degree A₀.val = 2 := by
    rw [degree_eq_incidenceCount]; exact hnd
  have hc : e'.val ∈ chain M₀.graph e.val :=
    mem_chain_of_inc hdeg (he.1.deleteDangling he.2) (he'.1.deleteDangling he'.2)
  have hc' : h.edgeOver e'.val ∈ chain M.graph (h.edgeOver e.val) :=
    (h.mem_chain_iff hg he.2 e'.val).mp hc
  have hhh : hh = hh' := Subtype.ext ((val_eq_chain_of_mem hmem).trans
    ((chain_eq_of_mem hc').symm.trans (val_eq_chain_of_mem hmem').symm))
  rw [← hl, ← hl', hhh]

/-- DV19, §6.7 (as in Case {w3}): a vertex `A₀` above `w₀` with `r₀(A₀) ≠ 0` is not dangling.
`r₀(A₀)` is the sum of `r` over the vertices of `G` contracting to `A₀` (Prop. 64), and dangling
vertices of `G` have `r = 0`. -/
theorem not_isDanglingVertex_of_r_ne_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {A₀ : V(M₀.graph)}
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ ≠ 0) : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ by
  classical
  have hall := (h.isDanglingVertex_iff hg A₀).mp hd
  have := h.r_eq_finsum huv hg A₀ hA₀
  have hzero : ∑ᶠ (A : V(M.graph)) (_ : ContractsTo M₀ M A A₀), M.toDTMorphism.r A = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun A ↦ by
      rw [finsum_eq_if]
      split_ifs with hA
      · exact M.toDTMorphism.r_eq_zero_of_isDanglingVertex M.connected_graph hM.isChangeMinimal
          hM.hasFullRank (hall A hA)
      · rfl
  rw [hzero] at this
  exact hr this

/-- DV19, §6.5–§6.7, Case {w2-r2}: a member of `P*(M₀)` has a picture above every non-dangling
vertex `A₀` above `w₀` with `r₀(A₀) ≤ 2` and `nd(A₀) ≤ 3`. The fibre is a path with at most `ρ`
inner vertices, `ρ ≤ r₀(A₀)` counting its vertices of types (r1-nd3) and (r2-nd2)
(`card_edgeSet_ndFibre_le`). With `ρ = 2` both are (r1-nd3), since `∑ r = r₀(A₀) ≤ 2`
(Prop. 64), and Lemma 85 gives `nd(A₀) ≥ 2 + 1 + 1 = 4`. So the fibre has at most two edges
(`exists_hasPictureVia_of_card_le_two`). -/
theorem exists_hasPictureVia_of_r_le_two (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) (A₀ : V(M₀.graph))
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ ≤ 2) (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val)
    (hnd₃ : M₀.graph.ndDegree A₀.val ≤ 3) {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit) :
    ∃ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hcmN := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  obtain ⟨x, y, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  set A' := f.toGraphIso.vertexEquiv A₀ with hA'def
  have hA' : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r A' ≤ 2 := by rw [f.r_toGraphIso]; exact hr
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex A'.val := by
    rw [N.isDanglingVertex_vertexEquiv_iff]; exact hnd
  have hnd₃' : N.limit.graph.ndDegree A'.val ≤ 3 := by rw [N.ndDegree_vertexEquiv]; exact hnd₃
  obtain ⟨-, hE, hrr⟩ := card_edgeSet_ndFibre_le N.isLimit hxy hgN hcmN hdngN _ hA' hndgA' hnd₃'
  refine W3.exists_hasPictureVia_of_card_le_two hM hg A₀ hnd N hN f ?_
  by_contra hcon
  rw [← hA'def] at hcon
  -- two vertices of type (r1-nd3) or (r2-nd2) in the fibre
  set S := {A : V(N.datum.graph) | ContractsTo N.limit N.datum A A' ∧
    ((N.datum.toDTMorphism.r A = 1 ∧ N.datum.graph.ndDegree A.val = 3) ∨
      (N.datum.toDTMorphism.r A = 2 ∧ N.datum.graph.ndDegree A.val = 2))} with hS
  have h2 : 1 < S.ncard := by
    have : (2 : ℤ) < Nat.card E(ndFibre N.limit N.datum A') := by omega
    omega
  obtain ⟨B₁, B₂, hB₁, hB₂, hB12⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp h2
  -- two terms bound a nonnegative finite sum from below
  have key : ∀ {X : Type} (s : Set X), s.Finite → ∀ F : X → ℤ, (∀ z ∈ s, 0 ≤ F z) →
      ∀ a b, a ∈ s → b ∈ s → a ≠ b → F a + F b ≤ ∑ᶠ z ∈ s, F z := by
    intro X s hs F hF a b ha hb hab
    rw [← finsum_mem_add_sdiff (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)) hs,
      finsum_mem_pair hab]
    have : 0 ≤ ∑ᶠ z ∈ s \ {a, b}, F z := finsum_nonneg fun z ↦ finsum_nonneg fun hz ↦ hF z hz.1
    linarith
  -- both are (r1-nd3): `r(B₁) + r(B₂) ≤ r₀(A₀) ≤ 2` (Prop. 64)
  have hrsum : N.datum.toDTMorphism.r B₁ + N.datum.toDTMorphism.r B₂ ≤ 2 := by
    have := key {A | ContractsTo N.limit N.datum A A'} (Set.toFinite _)
      (fun A ↦ N.datum.toDTMorphism.r A) (fun _ _ ↦ N.datum.toDTMorphism.r_nonneg _) B₁ B₂
      hB₁.1 hB₂.1 hB12
    have hfin := N.isLimit.r_eq_finsum hxy hgN A' hA'
    have : N.datum.toDTMorphism.r B₁ + N.datum.toDTMorphism.r B₂ ≤
        N.limit.toDTMorphism.r A' := by rw [hfin]; exact this
    omega
  have hn3 : N.datum.graph.ndDegree B₁.val = 3 ∧ N.datum.graph.ndDegree B₂.val = 3 := by
    rcases hB₁.2 with ⟨r1, n1⟩ | ⟨r1, n1⟩ <;> rcases hB₂.2 with ⟨r2, n2⟩ | ⟨r2, n2⟩
    · exact ⟨n1, n2⟩
    all_goals
      have := N.datum.toDTMorphism.r_nonneg B₁
      have := N.datum.toDTMorphism.r_nonneg B₂
      omega
  -- Lemma 85: `nd(A₀) = ∑ (nd - 2) + 2 ≥ 4`
  have hmemF : ∀ B : V(N.datum.graph), N.datum.graph.ndDegree B.val = 3 →
      ContractsTo N.limit N.datum B A' → B.val ∈ V(ndFibre N.limit N.datum A') := fun B hB hc ↦
    ⟨fun hd ↦ by rw [ndDegree_eq_zero_of_isDanglingVertex hd] at hB; omega, B.prop, hc⟩
  have hF : (V(ndFibre N.limit N.datum A')).Finite :=
    (Set.toFinite V(N.datum.graph)).subset fun B hB ↦ hB.2.1
  have hlow := key _ hF (fun B ↦ (N.datum.graph.ndDegree B : ℤ) - 2)
    (fun B hB ↦ by
      have := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph hB.2.1 hB.1
      omega)
    B₁.val B₂.val (hmemF B₁ hn3.1 hB₁.1) (hmemF B₂ hn3.2 hB₂.1)
    (fun h' ↦ hB12 (Subtype.ext h'))
  have h85 := ndDegree_eq_finsum N.isLimit hgN A' hndgA'
  simp only [hn3.1, hn3.2] at hlow
  push_cast at hlow
  omega

end W2

end GluingDatum

end DV19
