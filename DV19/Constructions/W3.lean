/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W4
public import DV19.Constructions.RegrowDatum
public import DV19.Constructions.W3Members

/-!
# Case {w3}: `val w₀ = 3`

DV19, §6.7, Case {w3} (L3139–3571). If `val w₀ = 3` then `ch w₀ = 1` (Eq. (C)), so exactly one
vertex `A₀` above `w₀` has `r₀(A₀) = 1` and the others have `r₀ = 0`. The trees contracting to
`T₀` are `T_2`, `T_3`, `T_4`, with `val u = 2` and `val v = 3`; write `S^(q) = {α}`.

* `members_side`: the ends of the contracted edge of a member get one and two of the three edges
  at `w₀`.
* {w3-r0}, `contribution_r0`: a vertex with `r₀ = 0` contributes `σ₀(J₀, α)`, per vertex.
* {w3-r1-nd3}, `nd3_dichotomy`: `2|A₀| = k₂ + k₃ + k₄`, and `e₂` lies above `t₂` or `t₃`.
* `det_eq_contribution_sub`: a member with `S^(q) = {α}` has `det A^(q) = contribution(P) -
  σ₀(J_{A₀}, α)`, from {w3-r0} and `sum_ndEdges_edgeMap_eq_zero` (the `M`-side, per edge at `w₀`).
* `T2.picture_cases`: in {w3-r1-nd3-t2}, Positions I, II.a, II.b with their sizes (Lemma 54 at the
  vertices of the fibre and balancing), for both leaves `T2Eq`, `T2Gt`.
* `members_unique` (in Constructions/MembersUnique): the side `{α}` and the `edgeData` of the
  picture at the `r₀ = 1` vertex
  determine the member up to isomorphism (Positions I, II.a, II.b have different `edgeData`).
* For each leaf, (C) `picture_mem`, (E) `members_exist` and (B) `balance`: `T2Eq` =
  {w3-r1-nd3-t2-(a=k4)} (Eq. (2)), `T2Gt` = {w3-r1-nd3-t2-(a>k4)} (Eq. (3)), `T3` =
  {w3-r1-nd3-t3} (Eq. (4)), `Nd2` = {w3-r1-nd2} (Eq. (5)).

The rows A.3a–A.3d (the "analogous" sub-cases) are cases of these statements. Labels `ℓ e` are
those of `h(e)` in `M` (hypothesis `hℓ`, as in Case {w4}); sizes `k_i` are `M₀.edgeIndex e_i`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

namespace W3

omit [T.Loopless] [Fintype E(T)] in
/-- The edges of `T₀` at `w₀` number its valency. -/
theorem ncard_edgesAt :
    (W4.edgesAt t u).ncard = (T.contract {t.val}).degree (contractVertex {t.val} u).val := by
  rw [degree_eq_incidenceCount, incidenceCount_def]
  have : Subtype.val '' W4.edgesAt t u =
      (T.contract {t.val}).incidenceSet (contractVertex {t.val} u).val := by
    ext e
    exact ⟨fun ⟨e', he', hee'⟩ ↦ hee' ▸ he', fun he ↦ ⟨⟨e, he.edge_mem⟩, he, rfl⟩⟩
  rw [← this, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- DV19, §6.7, Case {w3} (§6.4). In a member of `P*(M₀)`, the ends of the contracted edge get
one and two of the three edges at `w₀` (`|S|, |S'| ≤ 2`, `|S| + |S'| = 3`): `f` sends `w₀` to the
contracted vertex (`vertexEquiv_eq_contractVertex`, by Eq. (C)), and the member is
change-minimal. -/
theorem members_side (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    {L : M.Labelling m m} (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (x : V(N.tree)) (hx : N.tree.Inc N.edge.val x.val) :
    (N.side f x ∩ W4.edgesAt t u).ncard ∈ ({1, 2} : Set ℕ) := by
  -- Each end gets at most two of the three edges at `w₀` (the member is change-minimal), and
  -- every edge at `w₀` goes to exactly one end (`f` sends `w₀` to the contracted vertex).
  classical
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  obtain ⟨y, hxy⟩ : ∃ y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨y, hy⟩ := hx
    exact ⟨⟨y, hy.right_mem⟩, hy⟩
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have hsplit : ∀ s ∈ W4.edgesAt t u, (s ∈ N.side f y ↔ s ∉ N.side f x) := fun s hs ↦
    N.mem_side_iff_not_mem_side h huv hg hM.isChangeMinimal hcmN f hxy hs
  -- there are three edges at `w₀`
  have h3 : (W4.edgesAt t u).ncard = 3 := ncard_edgesAt.trans hw
  have hx2 := (Set.ncard_le_ncard (Set.inter_subset_left (t := W4.edgesAt t u))
    (Set.toFinite _)).trans (N.ncard_side_le hcmN f hx)
  have hy2 := (Set.ncard_le_ncard (Set.inter_subset_left (t := W4.edgesAt t u))
    (Set.toFinite _)).trans (N.ncard_side_le hcmN f hxy.inc_right)
  have hunion : (N.side f x ∩ W4.edgesAt t u) ∪ (N.side f y ∩ W4.edgesAt t u) =
      W4.edgesAt t u := by
    ext s
    constructor
    · rintro (⟨-, hs⟩ | ⟨-, hs⟩) <;> exact hs
    · intro hs
      by_cases hsx : s ∈ N.side f x
      · exact .inl ⟨hsx, hs⟩
      · exact .inr ⟨(hsplit s hs).mpr hsx, hs⟩
  have hdisj : Disjoint (N.side f x ∩ W4.edgesAt t u) (N.side f y ∩ W4.edgesAt t u) :=
    Set.disjoint_left.mpr fun s ⟨hsx, hs⟩ ⟨hsy, _⟩ ↦ (hsplit s hs).mp hsy hsx
  have hc := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  rw [hunion, h3] at hc
  have : 1 ≤ (N.side f x ∩ W4.edgesAt t u).ncard := by omega
  rcases (show (N.side f x ∩ W4.edgesAt t u).ncard = 1 ∨
      (N.side f x ∩ W4.edgesAt t u).ncard = 2 by omega) with h1 | h2
  · exact .inl h1
  · exact .inr h2

/-- DV19, §6.7, Case {w3-r0} (L3148–3149), per vertex: a vertex `A₀` above `w₀` with
`r₀(A₀) = 0` contributes, in a member with `S^(q) = {α}`, the terms of its non-dangling edges
above `α`: `σ^q(J₀, 1) = σ₀(J₀, α)`. -/
theorem contribution_r0 (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 0) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) (a : E(T.contract {t.val}))
    (ha : N.side f x ∩ W4.edgesAt t u = {a})
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) (c : Fin m → ℝ) :
    P.contribution c = ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = a},
      c (ℓ e) / M₀.edgeIndex e := by
  -- By `nd(A₀) ∈ {0, 2, 3}`: for `nd = 0` there is no picture; for `nd = 2` the picture is one
  -- edge of size `|A₀|` exactly when the two directions are on different sides
  -- ({aux-r0-nd2}); for `nd = 3` the three directions are the three edges at `w₀`, and the end
  -- with one of them is `x` ({aux-r0-nd3}).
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
    rw [N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy hz, hsideX z hz]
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
    have hinjA := IsLimit.injOn_ndEdges_of_r_eq_zero h hM hg hH A₀ hr
    have hab : M₀.toDTMorphism.edgeMap eα ≠ M₀.toDTMorphism.edgeMap eβ := fun h' ↦
      hαβ (hinjA hαmem hβmem h')
    have hsize : ∀ e ∈ M₀.graph.ndEdges A₀.val, M₀.edgeIndex e = M₀.vertexIndex A₀ :=
      M₀.toDTMorphism.edgeIndex_eq_vertexIndex_of_r_eq_zero hr hnd fun e _ hd ↦ hdngM₀.2 e hd
    have hlab : ∀ i, P.edgeLabel i = ℓ eα ∧ P.edgeLabel i = ℓ eβ := fun i ↦
      ⟨hlabel i eα hαmem (aux.2.2.2.2 i eα hαmem), hlabel i eβ hβmem (aux.2.2.2.2 i eβ hβmem)⟩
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
  · -- `nd(A₀) = 3`
    have hnd : M₀.graph.ndDegree A₀.val = 3 := h3
    obtain ⟨eα, ⟨x', hx', hx's⟩, hlen, -, -, hesz, -, -, hlabα⟩ :=
      IsLimit.aux_r0_nd3 h huv hM hg A₀ hA₀ hr hnd N hN f hf hP
    have hinjA := IsLimit.injOn_ndEdges_of_r_eq_zero h hM hg hH A₀ hr
    have h3E : (W4.edgesAt t u).ncard = 3 := ncard_edgesAt.trans hw
    -- the three directions are the three edges at `w₀`
    have himg : M₀.toDTMorphism.edgeMap '' M₀.graph.ndEdges A₀.val = W4.edgesAt t u := by
      refine Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.mpr hat) ?_ (Set.toFinite _)
      rw [hinjA.ncard_image, ← ndDegree_eq_ncard_ndEdges, hnd, h3E]
    rw [himg] at hx's
    have hcover : ∀ z ∈ W4.edgesAt t u, z = a ∨ z ∈ N.side f y := fun z hz ↦ by
      by_cases hza : z = a
      · exact .inl hza
      · exact .inr ((hsideY z hz).mpr hza)
    -- the end with one direction is `x`, and that direction is `a`
    have hxx' : x' = x := by
      rcases hx'.eq_or_eq_of_isLink hxy with h1 | h1
      · exact Subtype.ext h1
      · exfalso
        obtain rfl : x' = y := Subtype.ext h1
        have hsub : W4.edgesAt t u ⊆ {a, M₀.toDTMorphism.edgeMap eα.val} := fun z hz ↦ by
          rcases hcover z hz with h' | h'
          · exact .inl h'
          · have : z ∈ N.side f y ∩ W4.edgesAt t u := ⟨h', hz⟩
            rw [hx's] at this
            exact .inr this
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        have := Set.ncard_insert_le a {M₀.toDTMorphism.edgeMap eα.val}
        rw [Set.ncard_singleton] at this
        omega
    subst hxx'
    have haα : a = M₀.toDTMorphism.edgeMap eα.val := by
      have : a ∈ ({a} : Set _) := rfl
      rw [← ha, hx's] at this
      exact this
    have hset : {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = a} = {eα.val} := by
      ext e
      constructor
      · rintro ⟨he, hea⟩
        exact hinjA he eα.prop (hea.trans haα)
      · rintro rfl
        exact ⟨eα.prop, haα.symm⟩
    rw [hset, finsum_mem_singleton]
    exact hone eα.val hlen (fun i ↦ hlabel i eα.val eα.prop (hlabα i)) hesz

/-- DV19, §6.7, Case {w3-r1-nd3}. For the vertex `A₀` above `w₀` with `r₀(A₀) = 1` and `nd(A₀) =
3`, label `Neigh_nd(A₀) = {e₂, e₃, e₄}` with `k₄` maximal and `e₃`, `e₄` above different edges.
Then `2|A₀| = k₂ + k₃ + k₄` (Lemma 54), and `e₂` is not above `φ₀(e₄)`: it lies above a third
edge (Case t2) or above `φ₀(e₃)` (Case t3). This is local at `A₀`: the edge `t`, `H(M₀) ≅ H(M)`,
`val w₀ = 3` and `A₀` being above `w₀` are not needed. -/
theorem nd3_dichotomy (h : M₀.IsLimit M) (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3) :
    ∃ e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val, e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₃ ≠ e₄ ∧
      M₀.edgeIndex e₂.val ≤ M₀.edgeIndex e₄.val ∧ M₀.edgeIndex e₃.val ≤ M₀.edgeIndex e₄.val ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄ ∧
      2 * M₀.vertexIndex A₀ = M₀.edgeIndex e₂.val + M₀.edgeIndex e₃.val + M₀.edgeIndex e₄.val ∧
      (M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
        M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ ∨
        M₀.toDTMorphism.edgeMap e₂ = M₀.toDTMorphism.edgeMap e₃) := by
  -- Lemma 54 gives `2|A₀| = k₂ + k₃ + k₄`. Two of the edges above one direction have total size
  -- at most `|A₀|` (balancing), so an edge above the direction of a largest one leaves the third
  -- edge of size at least `|A₀|`, more than the largest.
  classical
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  set φ := M₀.toDTMorphism
  obtain ⟨x, y, z, hxy, hxz, hyz, hE⟩ := Set.ncard_eq_three.mp
    (show (M₀.graph.ndEdges A₀.val).ncard = 3 by rw [← ndDegree_eq_ncard_ndEdges, hnd])
  have hx : x ∈ M₀.graph.ndEdges A₀.val := hE ▸ Set.mem_insert _ _
  have hy : y ∈ M₀.graph.ndEdges A₀.val := hE ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hz : z ∈ M₀.graph.ndEdges A₀.val :=
    hE ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have hsum := φ.r_eq_of_ndEdges_eq_triple hdngM₀ hxy hxz hyz hE
  rw [hr] at hsum
  have hpair : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ e' ∈ M₀.graph.ndEdges A₀.val, e ≠ e' →
      φ.edgeMap e = φ.edgeMap e' → φ.edgeIndex e + φ.edgeIndex e' ≤ φ.vertexIndex A₀ := by
    intro e he e' he' hne heq
    have hle := φ.sum_edgeIndex_le_vertexIndex (t := φ.edgeMap e) (φ.map_inc he.1) {e, e'}
      fun g hg ↦ by
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact ⟨he.1, rfl⟩
        · rw [Finset.mem_singleton.mp hg]
          exact ⟨he'.1, heq.symm⟩
    rwa [Finset.sum_pair hne] at hle
  -- an edge is not above the direction of a largest one
  have key : ∀ p ∈ M₀.graph.ndEdges A₀.val, ∀ q ∈ M₀.graph.ndEdges A₀.val,
      ∀ e ∈ M₀.graph.ndEdges A₀.val, p ≠ e → φ.edgeIndex q ≤ φ.edgeIndex e →
      (2 * φ.vertexIndex A₀ : ℤ) = φ.edgeIndex p + φ.edgeIndex q + φ.edgeIndex e →
      φ.edgeMap p ≠ φ.edgeMap e := by
    intro p hp q hq e he hpe hqe hs heq
    have h1 := hpair p hp e he hpe heq
    have h2 := φ.edgeIndex_pos p
    omega
  -- the labelling, given a largest edge `e` and the other two `p`, `q`
  have build : ∀ p ∈ M₀.graph.ndEdges A₀.val, ∀ q ∈ M₀.graph.ndEdges A₀.val,
      ∀ e ∈ M₀.graph.ndEdges A₀.val, p ≠ q → p ≠ e → q ≠ e →
      φ.edgeIndex p ≤ φ.edgeIndex e → φ.edgeIndex q ≤ φ.edgeIndex e →
      (2 * φ.vertexIndex A₀ : ℤ) = φ.edgeIndex p + φ.edgeIndex q + φ.edgeIndex e →
      ∃ e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val, e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₃ ≠ e₄ ∧
        M₀.edgeIndex e₂.val ≤ M₀.edgeIndex e₄.val ∧ M₀.edgeIndex e₃.val ≤ M₀.edgeIndex e₄.val ∧
        φ.edgeMap e₃ ≠ φ.edgeMap e₄ ∧
        2 * M₀.vertexIndex A₀ = M₀.edgeIndex e₂.val + M₀.edgeIndex e₃.val +
          M₀.edgeIndex e₄.val ∧
        (φ.edgeMap e₂ ≠ φ.edgeMap e₃ ∧ φ.edgeMap e₂ ≠ φ.edgeMap e₄ ∨
          φ.edgeMap e₂ = φ.edgeMap e₃) := by
    intro p hp q hq e he hpq hpe hqe hpk hqk hs
    have hpe' := key p hp q hq e he hpe hqk hs
    have hqe' := key q hq p hp e he hqe hpk (by rw [hs]; ring)
    refine ⟨⟨q, hq⟩, ⟨p, hp⟩, ⟨e, he⟩, fun h' ↦ hpq (congrArg Subtype.val h').symm,
      fun h' ↦ hqe (congrArg Subtype.val h'), fun h' ↦ hpe (congrArg Subtype.val h'), hqk, hpk,
      hpe', ?_, ?_⟩
    · change 2 * φ.vertexIndex A₀ = φ.edgeIndex q + φ.edgeIndex p + φ.edgeIndex e
      omega
    by_cases hqp : φ.edgeMap q = φ.edgeMap p
    · exact .inr hqp
    · exact .inl ⟨hqp, hqe'⟩
  have hmax : (φ.edgeIndex x ≤ φ.edgeIndex z ∧ φ.edgeIndex y ≤ φ.edgeIndex z) ∨
      (φ.edgeIndex x ≤ φ.edgeIndex y ∧ φ.edgeIndex z ≤ φ.edgeIndex y) ∨
      (φ.edgeIndex y ≤ φ.edgeIndex x ∧ φ.edgeIndex z ≤ φ.edgeIndex x) := by omega
  rcases hmax with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact build x hx y hy z hz hxy hxz hyz h1 h2 (by linarith)
  · exact build x hx z hz y hy hxz hxy (Ne.symm hyz) h1 h2 (by linarith)
  · exact build y hy z hz x hx hyz (Ne.symm hxy) (Ne.symm hxz) h1 h2 (by linarith)

omit [Fintype E(T)] in
/-- DV19, §6.7, Case {w3} (L3148–3160), the `M`-side for one edge `s` of `T₀` at `w₀`: over the
vertices `A₀` above `w₀`, the terms `c(ℓ e)/|e|` of the non-dangling edges `e` at `A₀` above `s`
sum to `σ(φ⁻¹(s), s) = 0` (Lemma 84, `s ≠ t`). Here `c` is the row of `adj A_M` of `t` and `ℓ e`
the label of the edge of `H(M)` through `e`. -/
theorem sum_ndEdges_edgeMap_eq_zero (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e : E(M₀.graph), ¬ M₀.graph.IsDanglingEdge e.val →
      ∃ hh : E(combinatorialType M.graph), h.edgeOver e.val ∈ hh.val ∧ L.source hh = ℓ e)
    {s : E(T.contract {t.val})} (hs : s ∈ W4.edgesAt t u) :
    ∑ᶠ (A₀ : V(M₀.graph)) (_ : A₀ ∈ {A₀ : V(M₀.graph) |
        M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u}),
      ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = s},
        L.matrix.adjugate (L.tree t) (ℓ e) / M₀.edgeIndex e = 0 := by
  classical
  set c := L.matrix.adjugate (L.tree t)
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite E(T) := M.finite_edgeSet.to_subtype
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  set F : E(M.graph) → ℝ := fun e ↦ ∑ᶠ (hh : E(combinatorialType M.graph)) (_ : e.val ∈ hh.val),
    c (L.source hh) / M.toDTMorphism.edgeIndex e with hF
  have hσ : ∀ J, L.sigma c J = ∑ᶠ e ∈ J, F e := fun J ↦ rfl
  set ι : E(M₀.graph) → E(M.graph) := fun e₀ ↦ ⟨h.edgeOver e₀.val, M.mem_edgeSet_graph' _⟩
  have hι : Function.Injective ι := fun a b hab ↦
    Subtype.ext (h.edgeOver_injective (congrArg Subtype.val hab))
  have hfalse : ∀ {p : Prop} (g : p → ℝ), ¬ p → ∑ᶠ hp : p, g hp = 0 := fun g hp ↦ by
    have := isEmpty_Prop.mpr hp
    exact finsum_of_isEmpty g
  -- the terms: `c(ℓ e)/|e| = F(ι e)` for non-dangling `e`, and `F(ι e) = 0` for dangling `e`
  have hA : ∀ e : E(M₀.graph), ¬ M₀.graph.IsDanglingEdge e.val →
      c (ℓ e) / M₀.edgeIndex e = F (ι e) := fun e he ↦ by
    obtain ⟨h₀, h₀e, h₀l⟩ := hℓ e he
    rw [hF]
    dsimp only
    rw [finsum_eq_single _ h₀ fun hh hne ↦ hfalse _ fun hxh ↦
      hne (Subtype.ext ((val_eq_chain_of_mem hxh).trans (val_eq_chain_of_mem h₀e).symm)),
      finsum_eq_if]
    simp only [h₀e, ↓reduceIte, h₀l]
    rw [show M.toDTMorphism.edgeIndex (ι e) = M₀.edgeIndex e from h.edgeIndex_edgeOver e]
  have hB : ∀ e : E(M₀.graph), M₀.graph.IsDanglingEdge e.val → F (ι e) = 0 := fun e he ↦ by
    have hd : M.graph.IsDanglingEdge (ι e).val := (h.isDanglingEdge_edgeOver_iff hg _).mpr he
    exact finsum_eq_zero_of_forall_eq_zero fun hh ↦ hfalse _ fun hxh ↦
      not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem hxh) hd
  set W := {A₀ : V(M₀.graph) | M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u}
  set I : V(M₀.graph) → Set E(M₀.graph) := fun A₀ ↦ {e | M₀.graph.Inc e.val A₀.val}
  set P : E(T.contract {t.val}) → Set E(M₀.graph) := fun s ↦ {e | M₀.toDTMorphism.edgeMap e = s}
  -- step 1: drop danglingness and pass to `F ∘ ι`
  have h1 : ∀ A₀ : V(M₀.graph), ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val |
      M₀.toDTMorphism.edgeMap e = s}, c (ℓ e) / M₀.edgeIndex e = ∑ᶠ e ∈ I A₀ ∩ P s, F (ι e) :=
    fun A₀ ↦ by
    refine finsum_congr fun e ↦ ?_
    rw [finsum_eq_if, finsum_eq_if]
    by_cases hd : M₀.graph.IsDanglingEdge e.val
    · have : e ∉ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = s} :=
        fun he ↦ he.1.2 hd
      simp only [this, ↓reduceIte, hB e hd]
      split_ifs <;> rfl
    · by_cases hi : M₀.graph.Inc e.val A₀.val ∧ M₀.toDTMorphism.edgeMap e = s
      · have : e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = s} :=
          ⟨⟨hi.1, hd⟩, hi.2⟩
        simp only [this, show e ∈ I A₀ ∩ P s from hi, ↓reduceIte, hA e hd]
      · have : e ∉ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = s} :=
          fun he ↦ hi ⟨he.1.1, he.2⟩
        simp only [this, show e ∉ I A₀ ∩ P s from hi, ↓reduceIte]
  rw [finsum_mem_congr rfl fun A₀ _ ↦ h1 A₀]
  -- step 2: an edge at a vertex above `w₀` has exactly one end above `w₀`, and every edge above
  -- `s` has one, so the sum is over the edges above `s`
  have hdisjW : W.PairwiseDisjoint fun A₀ ↦ I A₀ ∩ P s := by
    intro A₁ hA₁ A₂ hA₂ hne
    refine Set.disjoint_left.mpr fun e he1 he2 ↦ hne ?_
    obtain ⟨w, hw⟩ := he1.1
    rcases he2.1.eq_or_eq_of_isLink hw with h2 | h2
    · exact Subtype.ext h2.symm
    · exfalso
      have hl := M₀.toDTMorphism.map_isLink (e := e) (x := A₁) (y := ⟨w, hw.right_mem⟩) hw
      have hw₂ : M₀.toDTMorphism.vertexMap ⟨w, hw.right_mem⟩ = M₀.toDTMorphism.vertexMap A₂ :=
        congrArg _ (Subtype.ext h2.symm)
      have hA₁' : M₀.toDTMorphism.vertexMap A₁ = contractVertex {t.val} u := hA₁
      have hA₂' : M₀.toDTMorphism.vertexMap A₂ = contractVertex {t.val} u := hA₂
      rw [hA₁', hw₂, hA₂'] at hl
      exact hl.ne rfl
  have hU : ⋃ A₀ ∈ W, (I A₀ ∩ P s) = P s := by
    ext e
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨A₀, -, -, he⟩
      exact he
    · intro hes
      have hes' : M₀.toDTMorphism.edgeMap e = s := hes
      obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet e.prop
      have hl := M₀.toDTMorphism.map_isLink (e := e) (x := ⟨a, hab.left_mem⟩)
        (y := ⟨b, hab.right_mem⟩) hab
      rw [hes'] at hl
      have hs' : (T.contract {t.val}).Inc s.val (contractVertex {t.val} u).val := hs
      rcases hs'.eq_or_eq_of_isLink hl with h' | h'
      · exact ⟨⟨a, hab.left_mem⟩, Subtype.ext h'.symm, hab.inc_left, hes⟩
      · exact ⟨⟨b, hab.right_mem⟩, Subtype.ext h'.symm, hab.inc_right, hes⟩
  rw [← finsum_mem_biUnion hdisjW (Set.toFinite _) fun _ _ ↦ Set.toFinite _, hU]
  -- step 3: above `s ≠ t` the sum is `σ(φ⁻¹(s), s) = 0` (Lemma 84)
  have himg : ι '' P s =
      {e | M.toDTMorphism.edgeMap e = L.tree.symm (L.tree (ofContractEdge s))} := by
    rw [Equiv.symm_apply_apply]
    ext e
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      exact congrArg ofContractEdge (show M₀.toDTMorphism.edgeMap e₀ = s from he₀)
    · intro he
      have he' : e.val.1 = ofContractEdge s := he
      have hmem : e.val ∈ E(M.graph.contract (M.edgesAbove t)) := by
        refine ⟨by simp [edgeSet_graph], fun hF ↦ s.prop.2 ?_⟩
        have hF' : e.val.1 = t := hF
        rw [he'] at hF'
        exact congrArg Subtype.val hF'
      obtain ⟨e₀, he₀⟩ := h.exists_edgeOver_eq hmem
      refine ⟨⟨e₀, M₀.mem_edgeSet_graph' e₀⟩, ?_, Subtype.ext he₀⟩
      change e₀.1 = s
      have h1 : ofContractEdge e₀.1 = ofContractEdge s := (congrArg Sigma.fst he₀).trans he'
      have h2 := congrArg Subtype.val h1
      rw [ofContractEdge_val, ofContractEdge_val] at h2
      exact Subtype.ext h2
  have hne : L.tree (ofContractEdge s) ≠ L.tree t := fun heq ↦ s.prop.2
    (Set.mem_singleton_iff.mpr (congrArg Subtype.val (L.tree.injective heq)))
  have hz := L.sigma_adjugate (L.tree t) (L.tree (ofContractEdge s))
  simp only [hne, ↓reduceIte] at hz
  rw [hσ, ← himg, finsum_mem_image hι.injOn] at hz
  exact hz

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- In a member, the sizes of the edges of a picture are positive. -/
theorem pos_of_mem_edgeData {L : M.Labelling m m} {N : CompatibleMember L M₀}
    {f : M₀.Iso N.limit} {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) {p : ℕ × Fin m} (hp : p ∈ P.edgeData) : 0 < p.1 := by
  obtain ⟨B, e, -, -, -, -, -, -, hsize, -⟩ := hP
  simp only [LocalPicture.edgeData, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
    true_and] at hp
  obtain ⟨i, rfl⟩ := hp
  rw [← hsize i]
  exact N.datum.edgeIndex_pos _

omit [Fintype E(T)] in
/-- DV19, §6.7, Case {w3} (Eq. (C)): `ch w₀ = 1`, so a vertex `A₀` above `w₀` with `r₀(A₀) = 1`
is the only one with `r₀ ≠ 0`. -/
theorem r_eq_zero_of_ne (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.toDTMorphism.IsChangeMinimal) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    {A₀ A₁ : V(M₀.graph)} (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1)
    (hA₁ : M₀.toDTMorphism.vertexMap A₁ = contractVertex {t.val} u) (hne : A₁ ≠ A₀) :
    M₀.toDTMorphism.r A₁ = 0 := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have := Fintype.ofFinite V(M₀.graph)
  have hC := h.change_add_degree huv hg hM
  rw [hw] at hC
  set φ := M₀.toDTMorphism
  set w := contractVertex {t.val} u
  have hsum : φ.r A₀ + φ.r A₁ ≤ φ.change w := by
    rw [DTMorphism.change, finsum_congr fun B ↦ finsum_eq_if, finsum_eq_sum_of_fintype]
    calc φ.r A₀ + φ.r A₁ = ∑ B ∈ {A₀, A₁}, if φ.vertexMap B = w then φ.r B else 0 := by
          rw [Finset.sum_pair hne.symm, ite_eq_left hA₀, ite_eq_left hA₁]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun B _ _ ↦ by
          split_ifs
          exacts [φ.r_nonneg B, le_rfl]
  have := φ.r_nonneg A₁
  push_cast at hC
  omega

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The label `ℓ e` of a non-dangling edge `e` of `G₀`, given through the classes of its sheets,
is the label of the edge of `H(M)` through `h(e)`. -/
theorem exists_mem_source_eq (h : M₀.IsLimit M) {L : M.Labelling m m} {A₀ : V(M₀.graph)}
    (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) {e : E(M₀.graph)} (he : e ∈ M₀.graph.ndEdges A₀.val) :
    ∃ hh : E(combinatorialType M.graph), h.edgeOver e.val ∈ hh.val ∧ L.source hh = ℓ e := by
  obtain ⟨j, hj⟩ := Quotient.exists_rep e.val.2
  obtain ⟨hh, hmem, hl⟩ := hℓ e he j hj
  refine ⟨hh, ?_, hl⟩
  have : h.edgeOver e.val = ⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ := by
    obtain ⟨⟨s', q⟩, hs'⟩ := e
    dsimp only at hj ⊢
    subst hj
    rfl
  rw [this]
  exact hmem

/-- DV19, §6.7, Case {w3} (L3148–3160), a member's determinant: for a member with
`S^(q) = {a}` and picture `P` above the vertex `A₀` with `r₀(A₀) = 1`,
`det A^(q) = contribution(P) - ∑_{e ∈ Neigh_nd(A₀), φ₀(e) = a} c(ℓ e)/|e|`. The vertices with
`r₀ = 0` give `σ₀(J₀, a)` ({w3-r0}), and over all vertices above `w₀` these terms sum to `0`. -/
theorem det_eq_contribution_sub (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) (a : E(T.contract {t.val}))
    (ha : N.side f x ∩ W4.edgesAt t u = {a})
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    N.labelling.matrix.det = P.contribution (L.matrix.adjugate (L.tree t)) -
      ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = a},
        L.matrix.adjugate (L.tree t) (ℓ e) / M₀.edgeIndex e := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have := Fintype.ofFinite V(M₀.graph)
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hgM : 2 ≤ M.graph.genus := IsFD.two_le_genus hM
  set c := L.matrix.adjugate (L.tree t) with hc
  have haW : a ∈ W4.edgesAt t u := (ha.symm ▸ Set.mem_singleton a : a ∈ N.side f x ∩ _).2
  -- the labels `ℓ' e₀` of the edges of `H(M)` through the edges of `G₀`
  set ℓ' : E(M₀.graph) → Fin m := fun e₀ ↦
    if hx : ∃ hh : E(combinatorialType M.graph), h.edgeOver e₀.val ∈ hh.val then
      L.source hx.choose else L.tree t with hℓdef
  have hℓ' : ∀ e : E(M₀.graph), ¬ M₀.graph.IsDanglingEdge e.val →
      ∃ hh : E(combinatorialType M.graph), h.edgeOver e.val ∈ hh.val ∧ L.source hh = ℓ' e := by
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
  have hℓA : ∀ A₁ : V(M₀.graph), ∀ e ∈ M₀.graph.ndEdges A₁.val, ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ hh : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          hh.val ∧ L.source hh = ℓ' e := by
    intro A₁ e he j hj
    obtain ⟨hh, hmem, hl⟩ := hℓ' e he.2
    refine ⟨hh, ?_, hl⟩
    have : h.edgeOver e.val = ⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ := by
      obtain ⟨⟨s', q⟩, hs'⟩ := e
      dsimp only at hj ⊢
      subst hj
      rfl
    rw [← this]
    exact hmem
  -- `ℓ` and `ℓ'` agree at `A₀`
  have hℓℓ : ∀ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = a},
      c (ℓ' e) / M₀.edgeIndex e = c (ℓ e) / M₀.edgeIndex e := by
    intro e he
    obtain ⟨hh, hmem, hl⟩ := exists_mem_source_eq h ℓ hℓ he.1
    obtain ⟨hh', hmem', hl'⟩ := hℓ' e he.1.2
    rw [← hl, ← hl', Subtype.ext ((val_eq_chain_of_mem hmem').trans
      (val_eq_chain_of_mem hmem).symm)]
  -- the member side: `det A^(q) = ∑_{A₁} σ^(q)(J_{f(A₁)}, 1)`
  have hgN : N.limit.graph.genus = N.datum.graph.genus := N.genus_limit hM hg hN f
  have hdet : N.labelling.matrix.det = ∑ᶠ A₁ : V(M₀.graph),
      N.labelling.sigma c (N.edgesAboveInto (f.toGraphIso.vertexEquiv A₁)) := by
    rw [N.det_eq_sigma hg hgN, N.sigma_eq_finsum_edgesAboveInto]
    exact (finsum_comp_equiv f.toGraphIso.vertexEquiv).symm
  -- vertices not above `w₀`, or dangling, contribute `0`
  have hzero : ∀ A₁ : V(M₀.graph), (M₀.graph.IsDanglingVertex A₁.val ∨
      M₀.toDTMorphism.vertexMap A₁ ≠ contractVertex {t.val} u) →
      N.labelling.sigma c (N.edgesAboveInto (f.toGraphIso.vertexEquiv A₁)) = 0 := by
    intro A₁ hA
    obtain ⟨x, y, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
      obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
      exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
    have := N.sigma_edgesAboveInto_eq (f.toGraphIso.vertexEquiv A₁) (n := 0) Fin.elim0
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
        · exact hA'nd ((N.isDanglingVertex_vertexEquiv_iff f A₁).mpr hd)
        · apply hne
          rw [N.vertexMap_vertexEquiv, ← N.vertexEquiv_eq_contractVertex h huv hg hcmM
            hN.1.2.2.1 f hxy] at hA'map
          exact f.tree.vertexEquiv.injective hA'map
  set W := {A₁ : V(M₀.graph) | M₀.toDTMorphism.vertexMap A₁ = contractVertex {t.val} u}
  set X : V(M₀.graph) → ℝ := fun A₁ ↦
    ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₁.val | M₀.toDTMorphism.edgeMap e = a},
      c (ℓ' e) / M₀.edgeIndex e with hX
  -- each vertex: `A₀` gives its picture, the others above `w₀` give `X`
  have hvert : ∀ A₁ : V(M₀.graph),
      N.labelling.sigma c (N.edgesAboveInto (f.toGraphIso.vertexEquiv A₁)) =
        (if A₁ = A₀ then P.contribution c - X A₀ else 0) + (if A₁ ∈ W then X A₁ else 0) := by
    intro A₁
    by_cases h₀ : A₁ = A₀
    · subst h₀
      simp only [↓reduceIte, show A₁ ∈ W from hA₀, sub_add_cancel]
      exact hP.sigma_eq c
    simp only [h₀, ↓reduceIte, zero_add]
    by_cases hW : A₁ ∈ W
    · have hA₁ : M₀.toDTMorphism.vertexMap A₁ = contractVertex {t.val} u := hW
      simp only [hW, ↓reduceIte]
      by_cases hd : M₀.graph.IsDanglingVertex A₁.val
      · rw [hzero A₁ (.inl hd)]
        symm
        refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
        rw [finsum_eq_if]
        split_ifs with he
        · exfalso
          have hee : e.val ∈ E(M₀.graph.deleteDangling) := by
            rw [edgeSet_deleteDangling]; exact ⟨e.prop, he.1.2⟩
          exact not_isDanglingVertex_of_inc hee he.1.1 hd
        · rfl
      · have hr₁ := r_eq_zero_of_ne h huv hcmM hg hw hA₀ hr hA₁ h₀
        have hnd₃ : M₀.graph.ndDegree A₁.val ≤ 3 := by
          have h1 := h.ndDegree_mem hM hg hH' A₁
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
          omega
        obtain ⟨P₁, hP₁⟩ := IsLimit.exists_hasPictureVia_of_r_eq_zero h huv hM hg A₁ hA₁ hr₁ hd
          hnd₃ N hN f
        rw [hP₁.sigma_eq c]
        exact contribution_r0 h huv hM hg hH' hw A₁ hA₁ hr₁ ℓ' (hℓA A₁) N hN f hf x hx a ha hP₁ c
    · simp only [hW, ↓reduceIte]
      exact hzero A₁ (.inr hW)
  have hsumX : ∑ A₁ : V(M₀.graph), (if A₁ ∈ W then X A₁ else 0) = 0 := by
    refine Eq.trans ?_ (sum_ndEdges_edgeMap_eq_zero (u := u) h hg ℓ' hℓ' haW)
    rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun A₁ _ ↦ ?_
    rw [finsum_eq_if]
  rw [hdet, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun A₁ _ ↦ hvert A₁,
    Finset.sum_add_distrib, hsumX, add_zero, Finset.sum_ite_eq' Finset.univ A₀]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact congrArg _ (finsum_mem_congr rfl hℓℓ)

omit [T.Loopless] [Fintype E(T)] in
open scoped Classical in
/-- With `Neigh_nd(A₀) = {e₂, e₃, e₄}` (`nd(A₀) = 3`), a sum over the non-dangling edges at `A₀`
above an edge `a` of `T₀`, term by term. -/
theorem finsum_ndEdges_edgeMap_eq_three {A₀ : V(M₀.graph)}
    (hnd : M₀.graph.ndDegree A₀.val = 3) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val)
    (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₃ ≠ e₄) (F : E(M₀.graph) → ℝ) (a : E(T.contract {t.val})) :
    ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = a}, F e =
      ((if M₀.toDTMorphism.edgeMap e₂ = a then F e₂ else 0) +
        if M₀.toDTMorphism.edgeMap e₃ = a then F e₃ else 0) +
        if M₀.toDTMorphism.edgeMap e₄ = a then F e₄ else 0 := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have h23 : e₂.val ≠ e₃.val := fun h' ↦ he.1 (Subtype.ext h')
  have h24 : e₂.val ≠ e₄.val := fun h' ↦ he.2.1 (Subtype.ext h')
  have h34 : e₃.val ≠ e₄.val := fun h' ↦ he.2.2 (Subtype.ext h')
  have h3 : M₀.graph.ndEdges A₀.val = (({e₂.val, e₃.val, e₄.val} : Finset _) : Set _) := by
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · exact Set.insert_subset_iff.mpr ⟨e₂.prop, Set.insert_subset_iff.mpr ⟨e₃.prop,
        Set.singleton_subset_iff.mpr e₄.prop⟩⟩
    · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_eq_three.mpr ⟨_, _, _, h23, h24, h34, rfl⟩]
  have hS : {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e = a} =
      ((({e₂.val, e₃.val, e₄.val} : Finset _).filter fun e ↦ M₀.toDTMorphism.edgeMap e = a :
        Finset _) : Set _) := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    rw [← Finset.mem_coe, ← h3]
  rw [hS, finsum_mem_coe_finset, Finset.sum_filter, Finset.sum_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24⟩),
    Finset.sum_insert (by simpa only [Finset.mem_singleton] using h34), Finset.sum_singleton,
    add_assoc]

omit [T.Loopless] [Fintype E(T)] in
open scoped Classical in
/-- With `Neigh_nd(A₀) = {e, e'}` (`nd(A₀) = 2`), a sum over the non-dangling edges at `A₀` above
an edge `a` of `T₀`, term by term. -/
theorem finsum_ndEdges_edgeMap_eq_two {A₀ : V(M₀.graph)}
    (hnd : M₀.graph.ndDegree A₀.val = 2) (e e' : M₀.graph.ndEdges A₀.val) (hee : e ≠ e')
    (F : E(M₀.graph) → ℝ) (a : E(T.contract {t.val})) :
    ∑ᶠ x ∈ {x ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap x = a}, F x =
      (if M₀.toDTMorphism.edgeMap e = a then F e else 0) +
        if M₀.toDTMorphism.edgeMap e' = a then F e' else 0 := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hne : e.val ≠ e'.val := fun h' ↦ hee (Subtype.ext h')
  have h2 : M₀.graph.ndEdges A₀.val = (({e.val, e'.val} : Finset _) : Set _) := by
    rw [Finset.coe_insert, Finset.coe_singleton]
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · exact Set.insert_subset_iff.mpr ⟨e.prop, Set.singleton_subset_iff.mpr e'.prop⟩
    · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_pair hne]
  have hS : {x ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap x = a} =
      ((({e.val, e'.val} : Finset _).filter fun x ↦ M₀.toDTMorphism.edgeMap x = a :
        Finset _) : Set _) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    rw [← Finset.mem_coe, ← h2]
  rw [hS, finsum_mem_coe_finset, Finset.sum_filter, Finset.sum_pair hne]

omit [Fintype E(T)] in
/-- DV19, §6.7, Case {w3}: in a member with `S^(q) = {α}` at the end `x` of its contracted edge,
the other end `y` gets the two other edges at `w₀`, so `val y ≥ 3`, `ch y = 0` (the member is
change-minimal), and every vertex of `G^(q)` above `y` has `r = 0`. -/
theorem r_eq_zero_of_fst_eq (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hcm : M.toDTMorphism.IsChangeMinimal) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (hN : N.datum.toDTMorphism.IsChangeMinimal) (f : M₀.Iso N.limit) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1) {B : V(N.datum.graph)} (hB : B.val.1 = y) :
    N.datum.toDTMorphism.r B = 0 := by
  classical
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hsplit : ∀ s ∈ W4.edgesAt t u, (s ∈ N.side f y ↔ s ∉ N.side f x) := fun s hs ↦
    N.mem_side_iff_not_mem_side h huv hg hcm hN f hxy hs
  have h3 : (W4.edgesAt t u).ncard = 3 := ncard_edgesAt.trans hw
  have hunion : (N.side f x ∩ W4.edgesAt t u) ∪ (N.side f y ∩ W4.edgesAt t u) =
      W4.edgesAt t u := by
    ext s
    constructor
    · rintro (⟨-, hs⟩ | ⟨-, hs⟩) <;> exact hs
    · intro hs
      by_cases hsx : s ∈ N.side f x
      · exact .inl ⟨hsx, hs⟩
      · exact .inr ⟨(hsplit s hs).mpr hsx, hs⟩
  have hdisj : Disjoint (N.side f x ∩ W4.edgesAt t u) (N.side f y ∩ W4.edgesAt t u) :=
    Set.disjoint_left.mpr fun s ⟨hsx, hs⟩ ⟨hsy, _⟩ ↦ (hsplit s hs).mp hsy hsx
  have hc := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  rw [hunion, h3, hx1] at hc
  -- `val y ≥ 3`: the two edges at `w₀` on the side of `y`, and the contracted edge
  have hmaps : Set.MapsTo (fun s ↦ (ofContractEdge (f.tree.edgeEquiv s)).val)
      (N.side f y ∩ W4.edgesAt t u) (N.tree.incidenceSet y.val \ {N.edge.val}) := fun s hs ↦
    ⟨hs.1, (f.tree.edgeEquiv s).prop.2⟩
  have hinj : Set.InjOn (fun s ↦ (ofContractEdge (f.tree.edgeEquiv s)).val)
      (N.side f y ∩ W4.edgesAt t u) :=
    fun s _ s' _ hss' ↦ f.tree.edgeEquiv.injective (Subtype.ext hss')
  have hle := Set.ncard_le_ncard_of_injOn _ hmaps hinj
    ((N.tree.finite_incidenceSet y.val).subset Set.sdiff_subset)
  rw [Set.ncard_sdiff_singleton_of_mem hxy.inc_right, ← incidenceCount_def,
    ← degree_eq_incidenceCount] at hle
  have h1 := hN y
  unfold DTMorphism.IsChangeMinimalAt at h1
  have h2 := N.datum.toDTMorphism.r_le_change B
  have h4 := N.datum.toDTMorphism.r_nonneg B
  have hBy : N.datum.toDTMorphism.vertexMap B = y := hB
  rw [hBy] at h2
  omega

/-- DV19, §6.7, Case {w3-r1-nd3-t2} (L3181–3313: Positions I, II.a, II.b). Let `Neigh_nd(A₀) =
{e_a, e_b, e_c}` lie above the three edges at `w₀`, and let a member have `S^(q) = {φ₀(e_a)}`.
Its picture at the `r₀ = 1` vertex `A₀` is: (I) the two edges `(|e_b|, ℓ_b)`, `(|e_c|, ℓ_c)`,
with `|e_a| = |e_b| + |e_c| = |A₀|`; or (II.a) one edge `(|e_a| + 1, ℓ_a)`, with `|e_a| < |A₀|`; or
(II.b) one edge `(|e_a| - 1, ℓ_a)`, with `|e_b|, |e_c| < |A₀|`. The sizes come from Lemma 54
at the vertices of the fibre and balancing; the paper's subset arguments are not needed. -/
theorem T2.picture_cases (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (ea eb ec : M₀.graph.ndEdges A₀.val)
    (he : ea ≠ eb ∧ ea ≠ ec ∧ eb ≠ ec)
    (ht : M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap eb ∧
      M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap ec ∧
      M₀.toDTMorphism.edgeMap eb ≠ M₀.toDTMorphism.edgeMap ec)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val)
    (hα : N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap ea})
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    (P.edgeData = {(M₀.edgeIndex eb.val, ℓ eb.val), (M₀.edgeIndex ec.val, ℓ ec.val)} ∧
        M₀.edgeIndex ea.val = M₀.edgeIndex eb.val + M₀.edgeIndex ec.val ∧
        M₀.vertexIndex A₀ = M₀.edgeIndex ea.val) ∨
      (P.edgeData = {(M₀.edgeIndex ea.val + 1, ℓ ea.val)} ∧
        M₀.edgeIndex ea.val + 1 ≤ M₀.vertexIndex A₀) ∨
      (P.edgeData = {(M₀.edgeIndex ea.val - 1, ℓ ea.val)} ∧
        M₀.edgeIndex eb.val < M₀.vertexIndex A₀ ∧ M₀.edgeIndex ec.val < M₀.vertexIndex A₀) := by
  classical
  have hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1 := by
    rw [hα, Set.ncard_singleton]
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  obtain ⟨y', hxy⟩ := hx
  set y : V(N.tree) := ⟨y', hxy.right_mem⟩
  have hxy : N.tree.IsLink N.edge.val x.val y.val := hxy
  set A' := f.toGraphIso.vertexEquiv A₀ with hA'def
  have hA' : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r A' = 1 := by rw [f.r_toGraphIso]; exact hr
  have hndA' : N.limit.graph.ndDegree A'.val = 3 := by rw [N.ndDegree_vertexEquiv]; exact hnd
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex A'.val := fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega
  have hP' := hP
  obtain ⟨B, e₀, hBi, hei, hBr, her, hlink, hvs, hes, hlab, -⟩ := hP'
  have hBfib : ∀ k, (B k).val ∈ V(ndFibre N.limit N.datum A') := fun k ↦ by
    obtain ⟨hc, hd⟩ := (hBr (B k)).mp ⟨k, rfl⟩
    exact ⟨hd, (B k).prop, hc⟩
  have hrB : ∀ k, N.datum.toDTMorphism.r (B k) ≤ 1 := fun k ↦ by
    have h1 : N.datum.toDTMorphism.r (B k) ≤ _ :=
      N.isLimit.r_le_of_contractsTo hxy hgN _ hA' (hBfib k).2.2
    omega
  have hndB : ∀ k, 2 ≤ N.datum.graph.ndDegree (B k).val ∧
      N.datum.graph.ndDegree (B k).val ≤ 3 := fun k ↦ by
    have h1 := ndDegree_le_of_mem_ndFibre N.isLimit hgN _ hndgA' (hBfib k)
    have h2 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B k).prop
      (hBfib k).1
    omega
  -- Lemma 86: at most two edges
  have hlen : P.length ≤ 2 := by
    obtain ⟨-, hE, hrr⟩ := card_edgeSet_ndFibre_le N.isLimit hxy hgN hcmN hdngN _ hA' hndgA'
      (by omega)
    rw [Nat.card_coe_set_eq, hP.ncard_ndFibre.1] at hE
    omega
  -- Lemma 85: at most one vertex of the fibre has `nd = 3`
  have hV : V(ndFibre N.limit N.datum A') = Set.range fun k ↦ (B k).val := by
    ext A
    constructor
    · rintro ⟨hd, hA, hc⟩
      obtain ⟨k, hk⟩ := (hBr ⟨A, hA⟩).mpr ⟨hc, hd⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact hBfib k
  have hsum : ∑ k, ((N.datum.graph.ndDegree (B k).val : ℤ) - 2) = 1 := by
    have h85 := ndDegree_eq_finsum N.isLimit hgN A' hndgA'
    rw [hV, finsum_mem_range (fun k k' hkk ↦ hBi (Subtype.ext hkk)),
      finsum_eq_sum_of_fintype, hndA'] at h85
    push_cast at h85
    omega
  have huniq : ∀ k k', N.datum.graph.ndDegree (B k).val = 3 →
      N.datum.graph.ndDegree (B k').val = 3 → k = k' := by
    intro k k' h1 h2
    by_contra hne
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k, k'})
      (f := fun j ↦ ((N.datum.graph.ndDegree (B j).val : ℤ) - 2))
      fun j _ _ ↦ by have := (hndB j).1; omega
    rw [Finset.sum_pair hne] at hle
    rw [h1, h2] at hle
    push_cast at hle
    omega
  -- the member's edges over `f(ε)`, `ε ∈ Neigh_nd(A₀)`
  set g : M₀.graph.ndEdges A₀.val → E(N.datum.graph) := fun ε ↦
    ⟨N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε.val).val, N.datum.mem_edgeSet_graph' _⟩
    with hgdef
  have hgsize : ∀ ε : M₀.graph.ndEdges A₀.val, N.datum.edgeIndex (g ε) = M₀.edgeIndex ε.val :=
    fun ε ↦ (N.isLimit.edgeIndex_edgeOver _).trans (f.edgeIndex_toGraphIso ε.val)
  have hginj : Function.Injective g := fun ε ε' h' ↦ Subtype.ext (f.toGraphIso.edgeEquiv.injective
    (Subtype.ext (N.isLimit.edgeOver_injective (congrArg Subtype.val h'))))
  have hgnd : ∀ ε : M₀.graph.ndEdges A₀.val, ¬ N.datum.graph.IsDanglingEdge (g ε).val :=
    fun ε hd ↦ ε.prop.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph ε.val).mp
      ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
  have hgt : ∀ ε, (g ε).val.1 ≠ N.edge := fun ε h' ↦ (f.tree.edgeEquiv ε.val.val.1).prop.2
    (Set.mem_singleton_iff.mpr (congrArg Subtype.val h'))
  have he₀t : ∀ i, (e₀ i).val.1 = N.edge := fun i ↦ ((her (e₀ i)).mp ⟨i, rfl⟩).1.1
  have hnd0 : ∀ i, ¬ N.datum.graph.IsDanglingEdge (e₀ i).val := fun i ↦ ((her (e₀ i)).mp ⟨i, rfl⟩).2
  have hne0g : ∀ i ε, e₀ i ≠ g ε := fun i ε h' ↦ hgt ε (h' ▸ he₀t i)
  have hover : ∀ ε : M₀.graph.ndEdges A₀.val, ∃ k : Fin (P.length + 1),
      N.datum.graph.Inc (g ε).val (B k).val := by
    intro ε
    have hinc' : N.limit.graph.Inc (f.toGraphIso.edgeEquiv ε.val).val A'.val :=
      (f.toGraphIso.map_inc_iff ε.val A₀).mpr ε.prop.1
    obtain ⟨C, hC, hCinc⟩ := N.isLimit.exists_inc_edgeOver hinc'
    have hmemE : (g ε).val ∈ E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨hCinc.edge_mem, hgnd ε⟩
    obtain ⟨k, hk⟩ : C ∈ Set.range B :=
      (hBr C).mpr ⟨hC, not_isDanglingVertex_of_inc hmemE hCinc⟩
    exact ⟨k, hk ▸ hCinc⟩
  -- sides
  have hside : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → M₀.toDTMorphism.edgeMap ε ∈ N.side f (B k).val.1 :=
    fun ε k hk ↦ (N.datum.graph_inc.mp hk).1
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  have hxy' : ∀ k : Fin (P.length + 1), (B k).val.1 = x ∨ (B k).val.1 = y := fun k ↦
    IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' ((hBr (B k)).mp ⟨k, rfl⟩).1
  have hxney : x ≠ y := fun h' ↦ hxy.ne (congrArg Subtype.val h')
  have hnotx : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = y →
      M₀.toDTMorphism.edgeMap ε ∉ N.side f x := fun ε k hk hky ↦
    (N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy (hat ε)).mp (hky ▸ hside ε k hk)
  have hsidex : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = x →
      N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap ε} := by
    intro ε k hk hkx
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hx1
    have hmem : M₀.toDTMorphism.edgeMap ε ∈ N.side f x ∩ W4.edgesAt t u :=
      ⟨hkx ▸ hside ε k hk, hat ε⟩
    rw [ha] at hmem ⊢
    rw [Set.mem_singleton_iff.mp hmem]
  -- `r = 0` above `y`; injectivity at vertices above `y` and at vertices with `nd = 2`
  have hry : ∀ k : Fin (P.length + 1), (B k).val.1 = y → N.datum.toDTMorphism.r (B k) = 0 :=
    fun k hk ↦ r_eq_zero_of_fst_eq h huv hcmM hg hw N hcmN f hxy hx1 hk
  have hinj : ∀ k, ((B k).val.1 = y ∨ N.datum.graph.ndDegree (B k).val = 2) →
      Set.InjOn N.datum.toDTMorphism.edgeMap (N.datum.graph.ndEdges (B k).val) := by
    intro k hk
    have h23 := hndB k
    rcases hk with hky | h2
    · have hr0 := hry k hky
      rcases (show N.datum.graph.ndDegree (B k).val = 2 ∨
          N.datum.graph.ndDegree (B k).val = 3 by omega) with h2 | h3
      · exact (DTMorphism.local_r0_nd2 hcmN hdngN hr0 h2).1
      · exact (DTMorphism.local_r0_nd3 hcmN hdngN hr0 h3).1
    · have := hrB k
      have := N.datum.toDTMorphism.r_nonneg (B k)
      rcases (show N.datum.toDTMorphism.r (B k) = 0 ∨ N.datum.toDTMorphism.r (B k) = 1 by
          omega) with h0 | h1
      · exact (DTMorphism.local_r0_nd2 hcmN hdngN h0 h2).1
      · exact (DTMorphism.local_r1_nd2 hcmN hdngN h1 h2).1
  have hmapg : ∀ ε ε' : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε =
      M₀.toDTMorphism.edgeMap ε' →
      N.datum.toDTMorphism.edgeMap (g ε) = N.datum.toDTMorphism.edgeMap (g ε') := by
    intro ε ε' h'
    change ofContractEdge (f.tree.edgeEquiv ε.val.val.1) =
      ofContractEdge (f.tree.edgeEquiv ε'.val.val.1)
    rw [show ε.val.val.1 = ε'.val.val.1 from h']
  have hmap0 : ∀ i i', N.datum.toDTMorphism.edgeMap (e₀ i) =
      N.datum.toDTMorphism.edgeMap (e₀ i') := fun i i' ↦ (he₀t i).trans (he₀t i').symm
  -- counting non-dangling edges at a vertex
  have hc3 : ∀ k (a b c : E(N.datum.graph)), a ∈ N.datum.graph.ndEdges (B k).val →
      b ∈ N.datum.graph.ndEdges (B k).val → c ∈ N.datum.graph.ndEdges (B k).val →
      a ≠ b → a ≠ c → b ≠ c → 3 ≤ N.datum.graph.ndDegree (B k).val := by
    intro k a b c ha hb hc hab hac hbc
    rw [ndDegree_eq_ncard_ndEdges]
    have h3 : ({a, b, c} : Set E(N.datum.graph)) ⊆ N.datum.graph.ndEdges (B k).val := by
      rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨ha, hb, hc⟩
    have := Set.ncard_le_ncard h3 (Set.toFinite _)
    rwa [Set.ncard_eq_three.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩] at this
  have hc4 : ∀ k (a b c d' : E(N.datum.graph)), a ∈ N.datum.graph.ndEdges (B k).val →
      b ∈ N.datum.graph.ndEdges (B k).val → c ∈ N.datum.graph.ndEdges (B k).val →
      d' ∈ N.datum.graph.ndEdges (B k).val → a ≠ b → a ≠ c → a ≠ d' → b ≠ c → b ≠ d' →
      c ≠ d' → False := by
    intro k a b c d' ha hb hc hd hab hac had hbc hbd hcd
    have h4 : ({a, b, c, d'} : Set E(N.datum.graph)) ⊆ N.datum.graph.ndEdges (B k).val := by
      rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨ha, hb, hc, hd⟩
    have := Set.ncard_le_ncard h4 (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
      Set.ncard_eq_three.mpr ⟨_, _, _, hbc, hbd, hcd, rfl⟩, ← ndDegree_eq_ncard_ndEdges] at this
    have := (hndB k).2
    omega
  -- at a vertex with `nd = 2`, the picture edge `e₀ i` and `g ε` lie on one chain: one label
  have hlb : ∀ (i : Fin P.length) (k : Fin (P.length + 1)) (ε : M₀.graph.ndEdges A₀.val),
      N.datum.graph.ndDegree (B k).val = 2 →
      N.datum.graph.Inc (e₀ i).val (B k).val → N.datum.graph.Inc (g ε).val (B k).val →
      P.edgeLabel i = ℓ ε.val := by
    intro i k ε hk2 hi hε
    obtain ⟨j, hj⟩ := Quotient.exists_rep ε.val.val.2
    obtain ⟨hh, hhm, hhl⟩ := hℓ ε.val ε.prop j hj
    obtain ⟨h₂, he₂, hl₂⟩ := hlab i
    rw [← hl₂, ← hhl]
    refine (hf.2 hh h₂ ε.val.val.1 j hhm ?_).symm
    have hNE : (g ε).val = ⟨ofContractEdge (f.tree.edgeEquiv ε.val.val.1),
        Quotient.mk _ (f.edgePerm ε.val.val.1 j)⟩ := by
      obtain ⟨⟨⟨s, c⟩, hsc⟩, hε'⟩ := ε
      change Quotient.mk _ j = c at hj
      subst hj
      rfl
    have hdeg : N.datum.graph.deleteDangling.degree (B k).val = 2 := by
      rw [degree_eq_incidenceCount]; exact hk2
    rw [val_eq_chain_of_mem he₂, ← hNE]
    exact mem_chain_of_inc hdeg (deleteDangling_inc_iff.mpr ⟨hi, hnd0 i⟩)
      (deleteDangling_inc_iff.mpr ⟨hε, hgnd ε⟩)
  -- a vertex above `y` with `nd = 2`, at the picture edge `e₀ i` and at `g ε`: size and label
  have hpe : ∀ (i : Fin P.length) (k : Fin (P.length + 1)) (ε : M₀.graph.ndEdges A₀.val),
      (B k).val.1 = y → N.datum.graph.ndDegree (B k).val = 2 →
      N.datum.graph.Inc (e₀ i).val (B k).val → N.datum.graph.Inc (g ε).val (B k).val →
      P.edgeSize i = M₀.edgeIndex ε.val ∧ P.edgeLabel i = ℓ ε.val := by
    intro i k ε hky hk2 hi hε
    have hsz := (DTMorphism.local_r0_nd2 hcmN hdngN (hry k hky) hk2).2.2
    refine ⟨?_, hlb i k ε hk2 hi hε⟩
    rw [← hes i, ← hgsize ε]
    exact (hsz (e₀ i) ⟨hi, hnd0 i⟩).trans (hsz (g ε) ⟨hε, hgnd ε⟩).symm
  have hends : ∀ i : Fin P.length, (B i.castSucc).val.1 ≠ (B i.succ).val.1 := by
    intro i h'
    have hl' := (N.datum.graph_isLink.mp (hlink i)).1
    rw [he₀t i, h'] at hl'
    exact hl'.ne rfl
  have hcl : ∀ k (a b : E(N.datum.graph)),
      ((B k).val.1 = y ∨ N.datum.graph.ndDegree (B k).val = 2) →
      a ∈ N.datum.graph.ndEdges (B k).val → b ∈ N.datum.graph.ndEdges (B k).val →
      N.datum.toDTMorphism.edgeMap a = N.datum.toDTMorphism.edgeMap b → a ≠ b → False :=
    fun k a b hk ha hb hab hne ↦ hne (hinj k hk ha hb hab)
  have hin0 : ∀ i k, N.datum.graph.Inc (e₀ i).val (B k).val →
      e₀ i ∈ N.datum.graph.ndEdges (B k).val := fun i k hk ↦ ⟨hk, hnd0 i⟩
  have hing : ∀ ε k, N.datum.graph.Inc (g ε).val (B k).val →
      g ε ∈ N.datum.graph.ndEdges (B k).val := fun ε k hk ↦ ⟨hk, hgnd ε⟩
  -- with one edge `e₀ i`: the two vertices, on different sides
  have hone : P.length = 1 → ∃ i : Fin P.length, (∀ k, k = i.castSucc ∨ k = i.succ) ∧
      ∀ k k', (B k).val.1 = (B k').val.1 → k = k' := by
    intro hl
    refine ⟨⟨0, by omega⟩, fun k ↦ ?_, fun k k' hkk ↦ ?_⟩
    · rcases Nat.lt_or_ge k.val 1 with hk | hk
      · exact .inl (Fin.ext (by rw [Fin.val_castSucc]; change k.val = 0; omega))
      · exact .inr (Fin.ext (by rw [Fin.val_succ]; change k.val = 0 + 1; have := k.isLt; omega))
    · have h01 : ∀ k : Fin (P.length + 1), k.val = 0 ∨ k.val = 1 := fun k ↦ by
        have := k.isLt; omega
      by_contra hne
      have hends0 := hends ⟨0, by omega⟩
      rcases h01 k with h0 | h1 <;> rcases h01 k' with h0' | h1'
      · exact hne (Fin.ext (h0.trans h0'.symm))
      · rw [show k = Fin.castSucc ⟨0, by omega⟩ from Fin.ext h0,
          show k' = Fin.succ ⟨0, by omega⟩ from Fin.ext h1'] at hkk
        exact hends0 hkk
      · rw [show k = Fin.succ ⟨0, by omega⟩ from Fin.ext h1,
          show k' = Fin.castSucc ⟨0, by omega⟩ from Fin.ext h0'] at hkk
        exact hends0 hkk.symm
      · exact hne (Fin.ext (h1.trans h1'.symm))
  -- with two edges `e₀ i₀`, `e₀ i₁`: the middle vertex is above `x`, the ends above `y`
  have htwo : P.length = 2 → ∃ i₀ i₁ : Fin P.length, i₀ ≠ i₁ ∧ i₁.castSucc = i₀.succ ∧
      (∀ k, k = i₀.castSucc ∨ k = i₀.succ ∨ k = i₁.succ) ∧ i₀.castSucc ≠ i₀.succ ∧
      i₀.castSucc ≠ i₁.succ ∧ i₀.succ ≠ i₁.succ ∧ e₀ i₀ ≠ e₀ i₁ ∧
      (B i₀.succ).val.1 = x ∧ (B i₀.castSucc).val.1 = y ∧ (B i₁.succ).val.1 = y := by
    intro hl
    set i₀ : Fin P.length := ⟨0, by omega⟩
    set i₁ : Fin P.length := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀, i₁])
    have hv1 : i₁.castSucc = i₀.succ := Fin.ext rfl
    have he01 : e₀ i₀ ≠ e₀ i₁ := fun h' ↦ h01 (hei h')
    have hin1 : e₀ i₁ ∈ N.datum.graph.ndEdges (B i₀.succ).val :=
      hin0 i₁ _ (hv1 ▸ (hlink i₁).inc_left)
    have h1x : (B i₀.succ).val.1 = x := (hxy' _).resolve_right fun h1y ↦
      hcl i₀.succ (e₀ i₀) (e₀ i₁) (.inl h1y) (hin0 i₀ _ (hlink i₀).inc_right) hin1
        (hmap0 i₀ i₁) he01
    refine ⟨i₀, i₁, h01, hv1, fun k ↦ ?_, fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀]),
      fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀, i₁]),
      fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀, i₁]), he01, h1x,
      (hxy' _).resolve_left fun h' ↦ hends i₀ (h'.trans h1x.symm),
      (hxy' _).resolve_left fun h' ↦ hends i₁ (by rw [hv1, h1x, h'])⟩
    rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 by have := k.isLt; omega) with h' | h' | h'
    · exact .inl (Fin.ext h')
    · exact .inr (.inl (Fin.ext h'))
    · exact .inr (.inr (Fin.ext h'))
  -- the picture with one edge, and with two edges
  have hED1 : ∀ i : Fin P.length, P.length = 1 →
      P.edgeData = {(P.edgeSize i, P.edgeLabel i)} := by
    intro i hl
    have hcard : Multiset.card P.edgeData = 1 := by simp [LocalPicture.edgeData, hl]
    obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp hcard
    have hpmem : (P.edgeSize i, P.edgeLabel i) ∈ P.edgeData :=
      Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [hp, Multiset.mem_singleton] at hpmem
    rw [hp, hpmem]
  have hED2 : ∀ i₀ i₁ : Fin P.length, i₀ ≠ i₁ → P.length = 2 →
      P.edgeData = {(P.edgeSize i₀, P.edgeLabel i₀), (P.edgeSize i₁, P.edgeLabel i₁)} := by
    intro i₀ i₁ h01 hl
    have huniv : (Finset.univ : Finset (Fin P.length)) = {i₀, i₁} := by
      refine (Finset.eq_univ_of_card _ ?_).symm
      rw [Finset.card_pair h01, Fintype.card_fin, hl]
    rw [LocalPicture.edgeData, huniv]
    simp [h01]
  -- Lemma 54 at `A₀`: `2|A₀| = |e_a| + |e_b| + |e_c|`
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hab : ea.val ≠ eb.val := fun h' ↦ he.1 (Subtype.ext h')
  have hac : ea.val ≠ ec.val := fun h' ↦ he.2.1 (Subtype.ext h')
  have hbc : eb.val ≠ ec.val := fun h' ↦ he.2.2 (Subtype.ext h')
  have hA3 : M₀.graph.ndEdges A₀.val = {ea.val, eb.val, ec.val} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · exact Set.insert_subset_iff.mpr ⟨ea.prop, Set.insert_subset_iff.mpr ⟨eb.prop,
        Set.singleton_subset_iff.mpr ec.prop⟩⟩
    · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_eq_three.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩]
  have h54 := M₀.toDTMorphism.r_eq_of_ndEdges_eq_triple hdngM₀ hab hac hbc hA3
  have hEI₀ : M₀.toDTMorphism.edgeIndex = M₀.edgeIndex := rfl
  have hVI₀ : M₀.toDTMorphism.vertexIndex = M₀.vertexIndex := rfl
  have hEI : N.datum.toDTMorphism.edgeIndex = N.datum.edgeIndex := rfl
  have hVI : N.datum.toDTMorphism.vertexIndex = N.datum.vertexIndex := rfl
  rw [hr, hEI₀, hVI₀] at h54
  -- balancing: one edge, or two edges above one edge of the tree, at a vertex
  have hbal1 : ∀ k (z : E(N.datum.graph)), N.datum.graph.Inc z.val (B k).val →
      N.datum.edgeIndex z ≤ N.datum.vertexIndex (B k) := fun k z hz ↦ by
    have := N.datum.toDTMorphism.sum_edgeIndex_le_vertexIndex
      (t := N.datum.toDTMorphism.edgeMap z) (N.datum.toDTMorphism.map_inc hz) {z}
      fun e he ↦ by rw [Finset.mem_singleton.mp he]; exact ⟨hz, rfl⟩
    rw [Finset.sum_singleton] at this
    exact this
  have hbal2 : ∀ k (z z' : E(N.datum.graph)), z ≠ z' → N.datum.graph.Inc z.val (B k).val →
      N.datum.graph.Inc z'.val (B k).val →
      N.datum.toDTMorphism.edgeMap z = N.datum.toDTMorphism.edgeMap z' →
      N.datum.edgeIndex z + N.datum.edgeIndex z' ≤ N.datum.vertexIndex (B k) := by
    intro k z z' hne hz hz' hzz
    have := N.datum.toDTMorphism.sum_edgeIndex_le_vertexIndex
      (t := N.datum.toDTMorphism.edgeMap z) (N.datum.toDTMorphism.map_inc hz) {z, z'}
      fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | he
        · exact ⟨hz, rfl⟩
        · rw [Finset.mem_singleton.mp he]; exact ⟨hz', hzz.symm⟩
    rwa [Finset.sum_pair hne] at this
  -- `e_a` meets a vertex above `x`, `e_b` and `e_c` vertices above `y`
  obtain ⟨ka, hka⟩ := hover ea
  obtain ⟨kb, hkb⟩ := hover eb
  obtain ⟨kc, hkc⟩ := hover ec
  have hmema : M₀.toDTMorphism.edgeMap ea ∈ N.side f x ∩ W4.edgesAt t u := by
    rw [hα]; exact Set.mem_singleton _
  have hkax : (B ka).val.1 = x := (hxy' ka).resolve_right fun h' ↦ hnotx ea ka hka h' hmema.1
  have hyε : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      M₀.toDTMorphism.edgeMap ε ≠ M₀.toDTMorphism.edgeMap ea →
      N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = y := fun ε k hne hk ↦
    (hxy' k).resolve_left fun h' ↦
      hne (Set.singleton_eq_singleton_iff.mp ((hsidex ε k hk h').symm.trans hα))
  have hkby := hyε eb kb (Ne.symm ht.1) hkb
  have hkcy := hyε ec kc (Ne.symm ht.2.1) hkc
  have hgbc : g eb ≠ g ec := fun h' ↦ he.2.2 (hginj h')
  rcases (show P.length = 0 ∨ P.length = 1 ∨ P.length = 2 by omega) with hl | hl | hl
  · exfalso
    have : ka = kb := Fin.ext (by have := ka.isLt; have := kb.isLt; omega)
    rw [this] at hkax
    exact hxney (hkax.symm.trans hkby)
  · -- Position II: one edge `e₀ i` from `B ka` (above `x`, `nd = 2`) to `B kb` (above `y`,
    -- `nd = 3`, at `e_b` and `e_c`)
    right
    obtain ⟨i, hk01, hsame⟩ := hone hl
    have hinc0 : ∀ k, N.datum.graph.Inc (e₀ i).val (B k).val := fun k ↦ by
      rcases hk01 k with rfl | rfl
      · exact (hlink i).inc_left
      · exact (hlink i).inc_right
    have hcb : kc = kb := hsame kc kb (hkcy.trans hkby.symm)
    have hkab : ka ≠ kb := fun h' ↦ by
      rw [h'] at hkax
      exact hxney (hkax.symm.trans hkby)
    have hYnd : N.datum.graph.ndDegree (B kb).val = 3 := by
      have := hc3 kb (e₀ i) (g eb) (g ec) (hin0 i kb (hinc0 kb)) (hing eb kb hkb)
        (hing ec kb (hcb ▸ hkc)) (hne0g _ _) (hne0g _ _) hgbc
      have := (hndB kb).2
      omega
    have hXnd : N.datum.graph.ndDegree (B ka).val = 2 := by
      have := hndB ka
      have : N.datum.graph.ndDegree (B ka).val ≠ 3 := fun h3 ↦ hkab (huniq ka kb h3 hYnd)
      omega
    have hYE : N.datum.graph.ndEdges (B kb).val = {e₀ i, g eb, g ec} := by
      symm
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · exact Set.insert_subset_iff.mpr ⟨hin0 i kb (hinc0 kb), Set.insert_subset_iff.mpr
          ⟨hing eb kb hkb, Set.singleton_subset_iff.mpr (hing ec kb (hcb ▸ hkc))⟩⟩
      · rw [← ndDegree_eq_ncard_ndEdges, hYnd,
          Set.ncard_eq_three.mpr ⟨_, _, _, hne0g _ _, hne0g _ _, hgbc, rfl⟩]
    have hXE : N.datum.graph.ndEdges (B ka).val = {e₀ i, g ea} := by
      symm
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · exact Set.insert_subset_iff.mpr ⟨hin0 i ka (hinc0 ka),
          Set.singleton_subset_iff.mpr (hing ea ka hka)⟩
      · rw [← ndDegree_eq_ncard_ndEdges, hXnd, Set.ncard_pair (hne0g _ _)]
    have hrY := N.datum.toDTMorphism.r_eq_of_ndEdges_eq_triple hdngN (hne0g _ _) (hne0g _ _)
      hgbc hYE
    have hrX := N.datum.toDTMorphism.r_eq_of_ndEdges_eq_pair hdngN (hne0g _ _) hXE
    rw [hry kb hkby, hEI, hVI] at hrY
    rw [hEI, hVI] at hrX
    have hrX1 := hrB ka
    have hrX0 := N.datum.toDTMorphism.r_nonneg (B ka)
    have b1 := hbal1 ka (e₀ i) (hinc0 ka)
    have b2 := hbal1 ka (g ea) hka
    have b3 := hbal1 kb (e₀ i) (hinc0 kb)
    have b4 := hbal1 kb (g eb) hkb
    have b5 := hbal1 kb (g ec) (hcb ▸ hkc)
    have s0 := hes i
    have sa := hgsize ea
    have sb := hgsize eb
    have sc := hgsize ec
    rw [hED1 i hl, hlb i ka ea hXnd (hinc0 ka) hka]
    have key : (P.edgeSize i = M₀.edgeIndex ea.val + 1 ∧
        M₀.edgeIndex ea.val + 1 ≤ M₀.vertexIndex A₀) ∨
        (P.edgeSize i = M₀.edgeIndex ea.val - 1 ∧ M₀.edgeIndex eb.val < M₀.vertexIndex A₀ ∧
          M₀.edgeIndex ec.val < M₀.vertexIndex A₀) := by
      omega
    rcases key with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨by rw [h1], h2⟩
    · exact .inr ⟨by rw [h1], h2, h3⟩
  · -- Position I: two edges, the middle vertex above `x` at `e_a`, the ends at `e_b`, `e_c`
    left
    obtain ⟨i₀, i₁, h01, hv1, hv, hv01, hv02, hv12, he01, h1x, h0y, h2y⟩ := htwo hl
    have hxv : ∀ k, (B k).val.1 = x → k = i₀.succ := fun k hk ↦ by
      rcases hv k with rfl | rfl | rfl
      · exact absurd (h0y.symm.trans hk) hxney.symm
      · rfl
      · exact absurd (h2y.symm.trans hk) hxney.symm
    have hka1 := hxv ka hkax
    rw [hka1] at hka
    have hin1 : e₀ i₁ ∈ N.datum.graph.ndEdges (B i₀.succ).val :=
      hin0 i₁ _ (hv1 ▸ (hlink i₁).inc_left)
    have hXnd : N.datum.graph.ndDegree (B i₀.succ).val = 3 := by
      have := hc3 i₀.succ (e₀ i₀) (e₀ i₁) (g ea) (hin0 i₀ _ (hlink i₀).inc_right) hin1
        (hing ea _ hka) he01 (hne0g _ _) (hne0g _ _)
      have := (hndB i₀.succ).2
      omega
    have hXE : N.datum.graph.ndEdges (B i₀.succ).val = {e₀ i₀, e₀ i₁, g ea} := by
      symm
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · exact Set.insert_subset_iff.mpr ⟨hin0 i₀ _ (hlink i₀).inc_right,
          Set.insert_subset_iff.mpr ⟨hin1, Set.singleton_subset_iff.mpr (hing ea _ hka)⟩⟩
      · rw [← ndDegree_eq_ncard_ndEdges, hXnd,
          Set.ncard_eq_three.mpr ⟨_, _, _, he01, hne0g _ _, hne0g _ _, rfl⟩]
    have hnd02 : ∀ k, k ≠ i₀.succ → N.datum.graph.ndDegree (B k).val = 2 := fun k hk ↦ by
      have := hndB k
      have : N.datum.graph.ndDegree (B k).val ≠ 3 := fun h3 ↦ hk (huniq k _ h3 hXnd)
      omega
    have hyv : ∀ k, (B k).val.1 = y → k = i₀.castSucc ∨ k = i₁.succ := fun k hk ↦ by
      rcases hv k with h' | h' | h'
      · exact .inl h'
      · rw [h'] at hk
        exact absurd (h1x.symm.trans hk) hxney
      · exact .inr h'
    have hrX := N.datum.toDTMorphism.r_eq_of_ndEdges_eq_triple hdngN he01 (hne0g _ _)
      (hne0g _ _) hXE
    rw [hEI, hVI] at hrX
    have hrX1 := hrB i₀.succ
    have b1 := hbal2 i₀.succ (e₀ i₀) (e₀ i₁) he01 (hlink i₀).inc_right
      (hv1 ▸ (hlink i₁).inc_left) (hmap0 i₀ i₁)
    have b2 := hbal1 i₀.succ (g ea) hka
    have s0 := hes i₀
    have s1 := hes i₁
    have sa := hgsize ea
    rw [hED2 i₀ i₁ h01 hl]
    rcases hyv kb hkby with hb | hb <;> rcases hyv kc hkcy with hc | hc
    · exfalso
      rw [hb, ← hc] at hkb
      have := hc3 kc (e₀ i₀) (g eb) (g ec) (hin0 i₀ _ (hc ▸ (hlink i₀).inc_left))
        (hing eb _ hkb) (hing ec _ hkc) (hne0g _ _) (hne0g _ _) hgbc
      have := hnd02 kc (by rw [hc]; exact hv01)
      omega
    · obtain ⟨hs0, hl0⟩ := hpe i₀ i₀.castSucc eb h0y (hnd02 _ hv01) (hlink i₀).inc_left
        (hb ▸ hkb)
      obtain ⟨hs1, hl1⟩ := hpe i₁ i₁.succ ec h2y (hnd02 _ hv12.symm) (hlink i₁).inc_right
        (hc ▸ hkc)
      refine ⟨by rw [hs0, hl0, hs1, hl1], ?_⟩
      omega
    · obtain ⟨hs0, hl0⟩ := hpe i₀ i₀.castSucc ec h0y (hnd02 _ hv01) (hlink i₀).inc_left
        (hc ▸ hkc)
      obtain ⟨hs1, hl1⟩ := hpe i₁ i₁.succ eb h2y (hnd02 _ hv12.symm) (hlink i₁).inc_right
        (hb ▸ hkb)
      refine ⟨by rw [hs0, hl0, hs1, hl1, Multiset.pair_comm], ?_⟩
      omega
    · exfalso
      rw [hb, ← hc] at hkb
      have := hc3 kc (e₀ i₁) (g eb) (g ec) (hin0 i₁ _ (hc ▸ (hlink i₁).inc_right))
        (hing eb _ hkb) (hing ec _ hkc) (hne0g _ _) (hne0g _ _) hgbc
      have := hnd02 kc (by rw [hc]; exact hv12.symm)
      omega

/-- DV19, §6.7, Case {w3-r1-nd3-t2-(a=k4)} (C, Figure 28). With `S^(q) = {α}` at the end `x`, the
picture of the member at the `r₀ = 1` vertex `A₀` is one of the listed ones: for `α = t₄`,
Position I (edges `k₂`, `k₃`) or II.b (one edge `k₄ - 1`); for `α = t₂`, II.a (one edge `k₂ +
1`); for `α = t₃`, II.a (one edge `k₃ + 1`; row A.3a). From `T2.picture_cases`; `H(M₀) ≅ H(M)` is
not needed. -/
theorem T2Eq.picture_mem (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧
            e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (hmax : M₀.edgeIndex e₂.val ≤ M₀.edgeIndex e₄.val ∧ M₀.edgeIndex e₃.val ≤ M₀.edgeIndex e₄.val)
    (hA : M₀.vertexIndex A₀ = M₀.edgeIndex e₄.val)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1)
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₄} ∧
      P.edgeData = {(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)})
      ∨ (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₄} ∧
        P.edgeData = {(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)})
      ∨ (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₂} ∧
        P.edgeData = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)})
      ∨ (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₃} ∧
        P.edgeData = {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)}) := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  have hE3 : W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₂, M₀.toDTMorphism.edgeMap e₃,
      M₀.toDTMorphism.edgeMap e₄} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · exact Set.insert_subset_iff.mpr ⟨hat e₂, Set.insert_subset_iff.mpr ⟨hat e₃,
        Set.singleton_subset_iff.mpr (hat e₄)⟩⟩
    · rw [ncard_edgesAt, hw, Set.ncard_eq_three.mpr ⟨_, _, _, ht.1, ht.2.1, ht.2.2, rfl⟩]
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hx1
  have haE : a ∈ W4.edgesAt t u := by
    have : a ∈ N.side f x ∩ W4.edgesAt t u := by rw [ha]; exact Set.mem_singleton a
    exact this.2
  rw [hE3] at haE
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at haE
  have hk2 := M₀.edgeIndex_pos e₂.val
  have hk3 := M₀.edgeIndex_pos e₃.val
  have hk4 := M₀.edgeIndex_pos e₄.val
  have he₃ : e₃ ≠ e₂ ∧ e₃ ≠ e₄ ∧ e₂ ≠ e₄ := ⟨he.1.symm, he.2.2, he.2.1⟩
  have ht₃ : M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ := ⟨ht.1.symm, ht.2.2, ht.2.1⟩
  have he₄ : e₄ ≠ e₂ ∧ e₄ ≠ e₃ ∧ e₂ ≠ e₃ := ⟨he.2.1.symm, he.2.2.symm, he.1⟩
  have ht₄ : M₀.toDTMorphism.edgeMap e₄ ≠ M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₄ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ := ⟨ht.2.1.symm, ht.2.2.symm, ht.1⟩
  rcases haE with rfl | rfl | rfl
  · -- `α = t₂`: Position I would need `k₂ = k₃ + k₄ > k₄`, II.b `k₄ < |A₀|`
    rcases T2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ e₄ he ht N hN f hf x hx ha hP
      with ⟨-, hk, -⟩ | ⟨hD, -⟩ | ⟨-, -, hk⟩
    · omega
    · exact .inr (.inr (.inl ⟨ha, hD⟩))
    · omega
  · -- `α = t₃`: as for `t₂`
    rcases T2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₃ e₂ e₄ he₃ ht₃ N hN f hf x hx ha
      hP with ⟨-, hk, -⟩ | ⟨hD, -⟩ | ⟨-, -, hk⟩
    · omega
    · exact .inr (.inr (.inr ⟨ha, hD⟩))
    · omega
  · -- `α = t₄`: Position II.a would need `k₄ < |A₀|`
    rcases T2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₄ e₂ e₃ he₄ ht₄ N hN f hf x hx ha
      hP with ⟨hD, -⟩ | ⟨-, hk⟩ | ⟨hD, -⟩
    · exact .inl ⟨ha, hD⟩
    · omega
    · exact .inr (.inl ⟨ha, hD⟩)

/-- DV19, §6.7, Case {w3-r1-nd3-t2-(a=k4)} (B, Eq. (2)). For members `N q`, one for each listed
pair, the balancing condition holds with the paper's weights `K = (1, (M₀.edgeIndex e₄.val : ℝ) -
1, (M₀.edgeIndex e₂.val : ℝ) + 1, (M₀.edgeIndex e₃.val : ℝ) + 1)`. -/
theorem T2Eq.balance (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧
            e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (N : Fin 4 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      (N q).side (f q) x ∩ W4.edgesAt t u = {(![M₀.toDTMorphism.edgeMap e₄,
        M₀.toDTMorphism.edgeMap e₄,
        M₀.toDTMorphism.edgeMap e₂,
        M₀.toDTMorphism.edgeMap e₃] : Fin 4 → E(T.contract {t.val})) q} ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)},
        {(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)},
        {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)}] :
        Fin 4 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (![1,
        (M₀.edgeIndex e₄.val : ℝ) - 1,
        (M₀.edgeIndex e₂.val : ℝ) + 1,
        (M₀.edgeIndex e₃.val : ℝ) + 1] : Fin 4 → ℝ) q *
      (N q).labelling.matrix.det = 0 := by
  -- `det A^(q) = contribution(P_q) - σ₀(J_{A₀}, α_q)` with `σ₀(J_{A₀}, φ₀(e_i)) = c(ℓ e_i)/k_i`;
  -- then `K` makes the terms cancel. The picture `k₄ - 1` has a positive size, so `k₄ ≥ 2`.
  set c := L.matrix.adjugate (L.tree t)
  have hdet : ∀ q, (N q).labelling.matrix.det =
      (((![{(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)},
        {(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)},
        {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)}] :
        Fin 4 → Multiset (ℕ × Fin m)) q).map fun p ↦ c p.2 / p.1).sum -
      ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e =
        (![M₀.toDTMorphism.edgeMap e₄, M₀.toDTMorphism.edgeMap e₄, M₀.toDTMorphism.edgeMap e₂,
          M₀.toDTMorphism.edgeMap e₃] : Fin 4 → E(T.contract {t.val})) q},
        c (ℓ e) / M₀.edgeIndex e := by
    intro q
    obtain ⟨x, P, hx, hside, hP, hD⟩ := hpic q
    rw [det_eq_contribution_sub h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ (N q) (hN q) (f q) (hf q) x hx _
      hside hP, P.contribution_eq_edgeData, hD]
  have hk4 : 0 < M₀.edgeIndex e₄.val - 1 := by
    obtain ⟨x, P, hx, hside, hP, hD⟩ := hpic 1
    exact pos_of_mem_edgeData hP (p := (M₀.edgeIndex e₄.val - 1, ℓ e₄.val)) (by simp [hD])
  have hc4 : ((M₀.edgeIndex e₄.val - 1 : ℕ) : ℝ) = (M₀.edgeIndex e₄.val : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.sub_pos_iff_lt.mp hk4).le, Nat.cast_one]
  have hk2 : (M₀.edgeIndex e₂.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M₀.edgeIndex_pos _).ne'
  have hk3 : (M₀.edgeIndex e₃.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M₀.edgeIndex_pos _).ne'
  have hk4' : (M₀.edgeIndex e₄.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M₀.edgeIndex_pos _).ne'
  have hk4'' : (M₀.edgeIndex e₄.val : ℝ) - 1 ≠ 0 := by
    rw [← hc4]
    exact Nat.cast_ne_zero.mpr hk4.ne'
  have hk2' : (M₀.edgeIndex e₂.val : ℝ) + 1 ≠ 0 := by positivity
  have hk3' : (M₀.edgeIndex e₃.val : ℝ) + 1 ≠ 0 := by positivity
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    one_mul, add_zero, hdet, finsum_ndEdges_edgeMap_eq_three hnd e₂ e₃ e₄ he, ht.1,
    ht.2.1, ht.2.2, ht.1.symm, ht.2.1.symm, ht.2.2.symm, ↓reduceIte, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton, hc4]
  push_cast
  field_simp
  ring

/-- DV19, §6.7, Case {w3-r1-nd3-t2-(a>k4)} (C, Figure 29). With `S^(q) = {α}` at the end `x`, the
picture of the member at the `r₀ = 1` vertex `A₀` is one of the listed ones: for each `α = t_i`,
Position II.a (one edge `k_i + 1`) or II.b (one edge `k_i - 1`); rows A.3b, A.3c for `α = t₂,
t₃`. From `T2.picture_cases`; `H(M₀) ≅ H(M)` is not needed. -/
theorem T2Gt.picture_mem (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧
            e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (hmax : M₀.edgeIndex e₂.val ≤ M₀.edgeIndex e₄.val ∧ M₀.edgeIndex e₃.val ≤ M₀.edgeIndex e₄.val)
    (hA : M₀.edgeIndex e₄.val < M₀.vertexIndex A₀)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1)
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₄} ∧
      P.edgeData = {(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)})
      ∨ (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₄} ∧
        P.edgeData = {(M₀.edgeIndex e₄.val + 1, ℓ e₄.val)})
      ∨ (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₂} ∧
        P.edgeData = {(M₀.edgeIndex e₂.val - 1, ℓ e₂.val)})
      ∨ (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₂} ∧
        P.edgeData = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)})
      ∨ (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₃} ∧
        P.edgeData = {(M₀.edgeIndex e₃.val - 1, ℓ e₃.val)})
      ∨ (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₃} ∧
        P.edgeData = {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)}) := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  have hE3 : W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₂, M₀.toDTMorphism.edgeMap e₃,
      M₀.toDTMorphism.edgeMap e₄} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · exact Set.insert_subset_iff.mpr ⟨hat e₂, Set.insert_subset_iff.mpr ⟨hat e₃,
        Set.singleton_subset_iff.mpr (hat e₄)⟩⟩
    · rw [ncard_edgesAt, hw, Set.ncard_eq_three.mpr ⟨_, _, _, ht.1, ht.2.1, ht.2.2, rfl⟩]
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hx1
  have haE : a ∈ W4.edgesAt t u := by
    have : a ∈ N.side f x ∩ W4.edgesAt t u := by rw [ha]; exact Set.mem_singleton a
    exact this.2
  rw [hE3] at haE
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at haE
  have hk2 := M₀.edgeIndex_pos e₂.val
  have hk3 := M₀.edgeIndex_pos e₃.val
  have hk4 := M₀.edgeIndex_pos e₄.val
  have he₃ : e₃ ≠ e₂ ∧ e₃ ≠ e₄ ∧ e₂ ≠ e₄ := ⟨he.1.symm, he.2.2, he.2.1⟩
  have ht₃ : M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ := ⟨ht.1.symm, ht.2.2, ht.2.1⟩
  have he₄ : e₄ ≠ e₂ ∧ e₄ ≠ e₃ ∧ e₂ ≠ e₃ := ⟨he.2.1.symm, he.2.2.symm, he.1⟩
  have ht₄ : M₀.toDTMorphism.edgeMap e₄ ≠ M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₄ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ := ⟨ht.2.1.symm, ht.2.2.symm, ht.1⟩
  rcases haE with rfl | rfl | rfl
  · -- `α = t₂`: Position I would need `|A₀| = k₂ ≤ k₄`
    rcases T2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ e₄ he ht N hN f hf x hx ha hP
      with ⟨-, -, hk⟩ | ⟨hD, -⟩ | ⟨hD, -⟩
    · omega
    · exact .inr (.inr (.inr (.inl ⟨ha, hD⟩)))
    · exact .inr (.inr (.inl ⟨ha, hD⟩))
  · -- `α = t₃`: as for `t₂`
    rcases T2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₃ e₂ e₄ he₃ ht₃ N hN f hf x hx ha
      hP with ⟨-, -, hk⟩ | ⟨hD, -⟩ | ⟨hD, -⟩
    · omega
    · exact .inr (.inr (.inr (.inr (.inr ⟨ha, hD⟩))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨ha, hD⟩))))
  · -- `α = t₄`: Position I would need `|A₀| = k₄`
    rcases T2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₄ e₂ e₃ he₄ ht₄ N hN f hf x hx ha
      hP with ⟨-, -, hk⟩ | ⟨hD, -⟩ | ⟨hD, -⟩
    · omega
    · exact .inr (.inl ⟨ha, hD⟩)
    · exact .inl ⟨ha, hD⟩

/-- DV19, §6.7, Case {w3-r1-nd3-t2-(a>k4)} (B, Eq. (3)). For members `N q`, one for each listed
pair, the balancing condition holds with the paper's weights `K = ((M₀.edgeIndex e₄.val : ℝ) - 1,
(M₀.edgeIndex e₄.val : ℝ) + 1, (M₀.edgeIndex e₂.val : ℝ) - 1, (M₀.edgeIndex e₂.val : ℝ) + 1,
(M₀.edgeIndex e₃.val : ℝ) - 1, (M₀.edgeIndex e₃.val : ℝ) + 1)`. -/
theorem T2Gt.balance (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧
            e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (N : Fin 6 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      (N q).side (f q) x ∩ W4.edgesAt t u = {(![M₀.toDTMorphism.edgeMap e₄,
        M₀.toDTMorphism.edgeMap e₄,
        M₀.toDTMorphism.edgeMap e₂,
        M₀.toDTMorphism.edgeMap e₂,
        M₀.toDTMorphism.edgeMap e₃,
        M₀.toDTMorphism.edgeMap e₃] : Fin 6 → E(T.contract {t.val})) q} ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)},
        {(M₀.edgeIndex e₄.val + 1, ℓ e₄.val)},
        {(M₀.edgeIndex e₂.val - 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₃.val - 1, ℓ e₃.val)},
        {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)}] :
        Fin 6 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (![(M₀.edgeIndex e₄.val : ℝ) - 1,
        (M₀.edgeIndex e₄.val : ℝ) + 1,
        (M₀.edgeIndex e₂.val : ℝ) - 1,
        (M₀.edgeIndex e₂.val : ℝ) + 1,
        (M₀.edgeIndex e₃.val : ℝ) - 1,
        (M₀.edgeIndex e₃.val : ℝ) + 1] : Fin 6 → ℝ) q *
      (N q).labelling.matrix.det = 0 := by
  -- As Eq. (2): for each `i`, `(k_i - 1)(c_i/(k_i - 1) - c_i/k_i) + (k_i + 1)(c_i/(k_i + 1) -
  -- c_i/k_i) = 0`. The pictures `k_i - 1` have positive sizes, so `k_i ≥ 2`.
  set c := L.matrix.adjugate (L.tree t)
  have hdet : ∀ q, (N q).labelling.matrix.det =
      (((![{(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)},
        {(M₀.edgeIndex e₄.val + 1, ℓ e₄.val)},
        {(M₀.edgeIndex e₂.val - 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₃.val - 1, ℓ e₃.val)},
        {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)}] :
        Fin 6 → Multiset (ℕ × Fin m)) q).map fun p ↦ c p.2 / p.1).sum -
      ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e =
        (![M₀.toDTMorphism.edgeMap e₄, M₀.toDTMorphism.edgeMap e₄, M₀.toDTMorphism.edgeMap e₂,
          M₀.toDTMorphism.edgeMap e₂, M₀.toDTMorphism.edgeMap e₃, M₀.toDTMorphism.edgeMap e₃] :
          Fin 6 → E(T.contract {t.val})) q},
        c (ℓ e) / M₀.edgeIndex e := by
    intro q
    obtain ⟨x, P, hx, hside, hP, hD⟩ := hpic q
    rw [det_eq_contribution_sub h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ (N q) (hN q) (f q) (hf q) x hx _
      hside hP, P.contribution_eq_edgeData, hD]
  have hp4 : 0 < M₀.edgeIndex e₄.val - 1 := by
    obtain ⟨x, P, hx, hside, hP, hD⟩ := hpic 0
    exact pos_of_mem_edgeData hP (p := (M₀.edgeIndex e₄.val - 1, ℓ e₄.val)) (by simp [hD])
  have hp2 : 0 < M₀.edgeIndex e₂.val - 1 := by
    obtain ⟨x, P, hx, hside, hP, hD⟩ := hpic 2
    exact pos_of_mem_edgeData hP (p := (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)) (by simp [hD])
  have hp3 : 0 < M₀.edgeIndex e₃.val - 1 := by
    obtain ⟨x, P, hx, hside, hP, hD⟩ := hpic 4
    exact pos_of_mem_edgeData hP (p := (M₀.edgeIndex e₃.val - 1, ℓ e₃.val)) (by simp [hD])
  have hc : ∀ i : M₀.graph.ndEdges A₀.val, 0 < M₀.edgeIndex i.val - 1 →
      ((M₀.edgeIndex i.val - 1 : ℕ) : ℝ) = (M₀.edgeIndex i.val : ℝ) - 1 ∧
        (M₀.edgeIndex i.val : ℝ) - 1 ≠ 0 ∧ (M₀.edgeIndex i.val : ℝ) ≠ 0 ∧
        (M₀.edgeIndex i.val : ℝ) + 1 ≠ 0 := by
    intro i hi
    have h1 : ((M₀.edgeIndex i.val - 1 : ℕ) : ℝ) = (M₀.edgeIndex i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.sub_pos_iff_lt.mp hi).le, Nat.cast_one]
    refine ⟨h1, ?_, Nat.cast_ne_zero.mpr (M₀.edgeIndex_pos _).ne', by positivity⟩
    rw [← h1]
    exact Nat.cast_ne_zero.mpr hi.ne'
  obtain ⟨hc4, hk4, hk4', hk4''⟩ := hc e₄ hp4
  obtain ⟨hc2, hk2, hk2', hk2''⟩ := hc e₂ hp2
  obtain ⟨hc3, hk3, hk3', hk3''⟩ := hc e₃ hp3
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero, hdet,
    finsum_ndEdges_edgeMap_eq_three hnd e₂ e₃ e₄ he, ht.1, ht.2.1, ht.2.2, ht.1.symm,
    ht.2.1.symm, ht.2.2.symm, ↓reduceIte, Multiset.map_singleton, Multiset.sum_singleton, hc4,
    hc2, hc3]
  push_cast
  field_simp
  ring

/-- DV19, §6.7, Case {w3-r1-nd3-t3} (C, Figure 30). With `S^(q) = {α}` at the end `x`, the picture
of the member at the `r₀ = 1` vertex `A₀` is one of the listed ones: for `α = φ₀(e₃) = φ₀(e₂)`, one
edge `k₄`; for `α = φ₀(e₄)`, edges `k₂`, `k₃`. The third edge at `w₀` gives no member. `H(M₀) ≅
H(M)` is not needed. -/
theorem T3.picture_mem (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧
            e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ = M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1)
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₃} ∧
      P.edgeData = {(M₀.edgeIndex e₄.val, ℓ e₄.val)})
      ∨ (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₄} ∧
        P.edgeData = {(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)}) := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  obtain ⟨y', hxy⟩ := hx
  set y : V(N.tree) := ⟨y', hxy.right_mem⟩
  have hxy : N.tree.IsLink N.edge.val x.val y.val := hxy
  set A' := f.toGraphIso.vertexEquiv A₀ with hA'def
  have hA' : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r A' = 1 := by rw [f.r_toGraphIso]; exact hr
  have hndA' : N.limit.graph.ndDegree A'.val = 3 := by rw [N.ndDegree_vertexEquiv]; exact hnd
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex A'.val := fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega
  have hP' := hP
  obtain ⟨B, e₀, hBi, hei, hBr, her, hlink, hvs, hes, hlab, -⟩ := hP'
  have hBfib : ∀ k, (B k).val ∈ V(ndFibre N.limit N.datum A') := fun k ↦ by
    obtain ⟨hc, hd⟩ := (hBr (B k)).mp ⟨k, rfl⟩
    exact ⟨hd, (B k).prop, hc⟩
  have hrB : ∀ k, N.datum.toDTMorphism.r (B k) ≤ 1 := fun k ↦ by
    have h1 : N.datum.toDTMorphism.r (B k) ≤ _ :=
      N.isLimit.r_le_of_contractsTo hxy hgN _ hA' (hBfib k).2.2
    omega
  have hndB : ∀ k, 2 ≤ N.datum.graph.ndDegree (B k).val ∧
      N.datum.graph.ndDegree (B k).val ≤ 3 := fun k ↦ by
    have h1 := ndDegree_le_of_mem_ndFibre N.isLimit hgN _ hndgA' (hBfib k)
    have h2 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B k).prop
      (hBfib k).1
    omega
  -- Lemma 86: at most two edges
  have hlen : P.length ≤ 2 := by
    obtain ⟨-, hE, hrr⟩ := card_edgeSet_ndFibre_le N.isLimit hxy hgN hcmN hdngN _ hA' hndgA'
      (by omega)
    rw [Nat.card_coe_set_eq, hP.ncard_ndFibre.1] at hE
    omega
  -- Lemma 85: at most one vertex of the fibre has `nd = 3`
  have hV : V(ndFibre N.limit N.datum A') = Set.range fun k ↦ (B k).val := by
    ext A
    constructor
    · rintro ⟨hd, hA, hc⟩
      obtain ⟨k, hk⟩ := (hBr ⟨A, hA⟩).mpr ⟨hc, hd⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact hBfib k
  have hsum : ∑ k, ((N.datum.graph.ndDegree (B k).val : ℤ) - 2) = 1 := by
    have h85 := ndDegree_eq_finsum N.isLimit hgN A' hndgA'
    rw [hV, finsum_mem_range (fun k k' hkk ↦ hBi (Subtype.ext hkk)),
      finsum_eq_sum_of_fintype, hndA'] at h85
    push_cast at h85
    omega
  have huniq : ∀ k k', N.datum.graph.ndDegree (B k).val = 3 →
      N.datum.graph.ndDegree (B k').val = 3 → k = k' := by
    intro k k' h1 h2
    by_contra hne
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k, k'})
      (f := fun j ↦ ((N.datum.graph.ndDegree (B j).val : ℤ) - 2))
      fun j _ _ ↦ by have := (hndB j).1; omega
    rw [Finset.sum_pair hne] at hle
    rw [h1, h2] at hle
    push_cast at hle
    omega
  -- the member's edges over `f(ε)`, `ε ∈ Neigh_nd(A₀)`
  set g : M₀.graph.ndEdges A₀.val → E(N.datum.graph) := fun ε ↦
    ⟨N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε.val).val, N.datum.mem_edgeSet_graph' _⟩
    with hgdef
  have hgsize : ∀ ε : M₀.graph.ndEdges A₀.val, N.datum.edgeIndex (g ε) = M₀.edgeIndex ε.val :=
    fun ε ↦ (N.isLimit.edgeIndex_edgeOver _).trans (f.edgeIndex_toGraphIso ε.val)
  have hginj : Function.Injective g := fun ε ε' h' ↦ Subtype.ext (f.toGraphIso.edgeEquiv.injective
    (Subtype.ext (N.isLimit.edgeOver_injective (congrArg Subtype.val h'))))
  have hgnd : ∀ ε : M₀.graph.ndEdges A₀.val, ¬ N.datum.graph.IsDanglingEdge (g ε).val :=
    fun ε hd ↦ ε.prop.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph ε.val).mp
      ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
  have hgt : ∀ ε, (g ε).val.1 ≠ N.edge := fun ε h' ↦ (f.tree.edgeEquiv ε.val.val.1).prop.2
    (Set.mem_singleton_iff.mpr (congrArg Subtype.val h'))
  have he₀t : ∀ i, (e₀ i).val.1 = N.edge := fun i ↦ ((her (e₀ i)).mp ⟨i, rfl⟩).1.1
  have hnd0 : ∀ i, ¬ N.datum.graph.IsDanglingEdge (e₀ i).val := fun i ↦ ((her (e₀ i)).mp ⟨i, rfl⟩).2
  have hne0g : ∀ i ε, e₀ i ≠ g ε := fun i ε h' ↦ hgt ε (h' ▸ he₀t i)
  have hover : ∀ ε : M₀.graph.ndEdges A₀.val, ∃ k : Fin (P.length + 1),
      N.datum.graph.Inc (g ε).val (B k).val := by
    intro ε
    have hinc' : N.limit.graph.Inc (f.toGraphIso.edgeEquiv ε.val).val A'.val :=
      (f.toGraphIso.map_inc_iff ε.val A₀).mpr ε.prop.1
    obtain ⟨C, hC, hCinc⟩ := N.isLimit.exists_inc_edgeOver hinc'
    have hmemE : (g ε).val ∈ E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨hCinc.edge_mem, hgnd ε⟩
    obtain ⟨k, hk⟩ : C ∈ Set.range B :=
      (hBr C).mpr ⟨hC, not_isDanglingVertex_of_inc hmemE hCinc⟩
    exact ⟨k, hk ▸ hCinc⟩
  -- sides
  have hside : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → M₀.toDTMorphism.edgeMap ε ∈ N.side f (B k).val.1 :=
    fun ε k hk ↦ (N.datum.graph_inc.mp hk).1
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  have hxy' : ∀ k : Fin (P.length + 1), (B k).val.1 = x ∨ (B k).val.1 = y := fun k ↦
    IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' ((hBr (B k)).mp ⟨k, rfl⟩).1
  have hxney : x ≠ y := fun h' ↦ hxy.ne (congrArg Subtype.val h')
  have hnotx : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = y →
      M₀.toDTMorphism.edgeMap ε ∉ N.side f x := fun ε k hk hky ↦
    (N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy (hat ε)).mp (hky ▸ hside ε k hk)
  have hsidex : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = x →
      N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap ε} := by
    intro ε k hk hkx
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hx1
    have hmem : M₀.toDTMorphism.edgeMap ε ∈ N.side f x ∩ W4.edgesAt t u :=
      ⟨hkx ▸ hside ε k hk, hat ε⟩
    rw [ha] at hmem ⊢
    rw [Set.mem_singleton_iff.mp hmem]
  -- `r = 0` above `y`; injectivity at vertices above `y` and at vertices with `nd = 2`
  have hry : ∀ k : Fin (P.length + 1), (B k).val.1 = y → N.datum.toDTMorphism.r (B k) = 0 :=
    fun k hk ↦ r_eq_zero_of_fst_eq h huv hcmM hg hw N hcmN f hxy hx1 hk
  have hinj : ∀ k, ((B k).val.1 = y ∨ N.datum.graph.ndDegree (B k).val = 2) →
      Set.InjOn N.datum.toDTMorphism.edgeMap (N.datum.graph.ndEdges (B k).val) := by
    intro k hk
    have h23 := hndB k
    rcases hk with hky | h2
    · have hr0 := hry k hky
      rcases (show N.datum.graph.ndDegree (B k).val = 2 ∨
          N.datum.graph.ndDegree (B k).val = 3 by omega) with h2 | h3
      · exact (DTMorphism.local_r0_nd2 hcmN hdngN hr0 h2).1
      · exact (DTMorphism.local_r0_nd3 hcmN hdngN hr0 h3).1
    · have := hrB k
      have := N.datum.toDTMorphism.r_nonneg (B k)
      rcases (show N.datum.toDTMorphism.r (B k) = 0 ∨ N.datum.toDTMorphism.r (B k) = 1 by
          omega) with h0 | h1
      · exact (DTMorphism.local_r0_nd2 hcmN hdngN h0 h2).1
      · exact (DTMorphism.local_r1_nd2 hcmN hdngN h1 h2).1
  have hmapg : ∀ ε ε' : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε =
      M₀.toDTMorphism.edgeMap ε' →
      N.datum.toDTMorphism.edgeMap (g ε) = N.datum.toDTMorphism.edgeMap (g ε') := by
    intro ε ε' h'
    change ofContractEdge (f.tree.edgeEquiv ε.val.val.1) =
      ofContractEdge (f.tree.edgeEquiv ε'.val.val.1)
    rw [show ε.val.val.1 = ε'.val.val.1 from h']
  have hmap0 : ∀ i i', N.datum.toDTMorphism.edgeMap (e₀ i) =
      N.datum.toDTMorphism.edgeMap (e₀ i') := fun i i' ↦ (he₀t i).trans (he₀t i').symm
  -- counting non-dangling edges at a vertex
  have hc3 : ∀ k (a b c : E(N.datum.graph)), a ∈ N.datum.graph.ndEdges (B k).val →
      b ∈ N.datum.graph.ndEdges (B k).val → c ∈ N.datum.graph.ndEdges (B k).val →
      a ≠ b → a ≠ c → b ≠ c → 3 ≤ N.datum.graph.ndDegree (B k).val := by
    intro k a b c ha hb hc hab hac hbc
    rw [ndDegree_eq_ncard_ndEdges]
    have h3 : ({a, b, c} : Set E(N.datum.graph)) ⊆ N.datum.graph.ndEdges (B k).val := by
      rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨ha, hb, hc⟩
    have := Set.ncard_le_ncard h3 (Set.toFinite _)
    rwa [Set.ncard_eq_three.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩] at this
  have hc4 : ∀ k (a b c d' : E(N.datum.graph)), a ∈ N.datum.graph.ndEdges (B k).val →
      b ∈ N.datum.graph.ndEdges (B k).val → c ∈ N.datum.graph.ndEdges (B k).val →
      d' ∈ N.datum.graph.ndEdges (B k).val → a ≠ b → a ≠ c → a ≠ d' → b ≠ c → b ≠ d' →
      c ≠ d' → False := by
    intro k a b c d' ha hb hc hd hab hac had hbc hbd hcd
    have h4 : ({a, b, c, d'} : Set E(N.datum.graph)) ⊆ N.datum.graph.ndEdges (B k).val := by
      rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨ha, hb, hc, hd⟩
    have := Set.ncard_le_ncard h4 (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
      Set.ncard_eq_three.mpr ⟨_, _, _, hbc, hbd, hcd, rfl⟩, ← ndDegree_eq_ncard_ndEdges] at this
    have := (hndB k).2
    omega
  -- a vertex above `y` with `nd = 2`, at the picture edge `e₀ i` and at `g ε`: size and label
  have hpe : ∀ (i : Fin P.length) (k : Fin (P.length + 1)) (ε : M₀.graph.ndEdges A₀.val),
      (B k).val.1 = y → N.datum.graph.ndDegree (B k).val = 2 →
      N.datum.graph.Inc (e₀ i).val (B k).val → N.datum.graph.Inc (g ε).val (B k).val →
      P.edgeSize i = M₀.edgeIndex ε.val ∧ P.edgeLabel i = ℓ ε.val := by
    intro i k ε hky hk2 hi hε
    have hsz := (DTMorphism.local_r0_nd2 hcmN hdngN (hry k hky) hk2).2.2
    refine ⟨?_, ?_⟩
    · rw [← hes i, ← hgsize ε]
      exact (hsz (e₀ i) ⟨hi, hnd0 i⟩).trans (hsz (g ε) ⟨hε, hgnd ε⟩).symm
    · obtain ⟨j, hj⟩ := Quotient.exists_rep ε.val.val.2
      obtain ⟨hh, hhm, hhl⟩ := hℓ ε.val ε.prop j hj
      obtain ⟨h₂, he₂, hl₂⟩ := hlab i
      rw [← hl₂, ← hhl]
      refine (hf.2 hh h₂ ε.val.val.1 j hhm ?_).symm
      have hNE : (g ε).val = ⟨ofContractEdge (f.tree.edgeEquiv ε.val.val.1),
          Quotient.mk _ (f.edgePerm ε.val.val.1 j)⟩ := by
        obtain ⟨⟨⟨s, c⟩, hsc⟩, hε'⟩ := ε
        change Quotient.mk _ j = c at hj
        subst hj
        rfl
      have hdeg : N.datum.graph.deleteDangling.degree (B k).val = 2 := by
        rw [degree_eq_incidenceCount]; exact hk2
      rw [val_eq_chain_of_mem he₂, ← hNE]
      exact mem_chain_of_inc hdeg (deleteDangling_inc_iff.mpr ⟨hi, hnd0 i⟩)
        (deleteDangling_inc_iff.mpr ⟨hε, hgnd ε⟩)
  have hends : ∀ i : Fin P.length, (B i.castSucc).val.1 ≠ (B i.succ).val.1 := by
    intro i h'
    have hl' := (N.datum.graph_isLink.mp (hlink i)).1
    rw [he₀t i, h'] at hl'
    exact hl'.ne rfl
  have hne23 : g e₂ ≠ g e₃ := fun h' ↦ he.1 (hginj h')
  obtain ⟨k2, hk2⟩ := hover e₂
  obtain ⟨k3, hk3⟩ := hover e₃
  obtain ⟨k4, hk4⟩ := hover e₄
  have hφ24 : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ := ht.1 ▸ ht.2
  have hcl : ∀ k (a b : E(N.datum.graph)),
      ((B k).val.1 = y ∨ N.datum.graph.ndDegree (B k).val = 2) →
      a ∈ N.datum.graph.ndEdges (B k).val → b ∈ N.datum.graph.ndEdges (B k).val →
      N.datum.toDTMorphism.edgeMap a = N.datum.toDTMorphism.edgeMap b → a ≠ b → False :=
    fun k a b hk ha hb hab hne ↦ hne (hinj k hk ha hb hab)
  have hin0 : ∀ i k, N.datum.graph.Inc (e₀ i).val (B k).val →
      e₀ i ∈ N.datum.graph.ndEdges (B k).val := fun i k hk ↦ ⟨hk, hnd0 i⟩
  have hing : ∀ ε k, N.datum.graph.Inc (g ε).val (B k).val →
      g ε ∈ N.datum.graph.ndEdges (B k).val := fun ε k hk ↦ ⟨hk, hgnd ε⟩
  -- with one edge `e₀ i`: the two vertices, on different sides
  have hone : P.length = 1 → ∃ i : Fin P.length, (∀ k, k = i.castSucc ∨ k = i.succ) ∧
      ∀ k k', (B k).val.1 = (B k').val.1 → k = k' := by
    intro hl
    refine ⟨⟨0, by omega⟩, fun k ↦ ?_, fun k k' hkk ↦ ?_⟩
    · rcases Nat.lt_or_ge k.val 1 with hk | hk
      · exact .inl (Fin.ext (by rw [Fin.val_castSucc]; change k.val = 0; omega))
      · exact .inr (Fin.ext (by rw [Fin.val_succ]; change k.val = 0 + 1; have := k.isLt; omega))
    · have h01 : ∀ k : Fin (P.length + 1), k.val = 0 ∨ k.val = 1 := fun k ↦ by
        have := k.isLt; omega
      by_contra hne
      have hends0 := hends ⟨0, by omega⟩
      rcases h01 k with h0 | h1 <;> rcases h01 k' with h0' | h1'
      · exact hne (Fin.ext (h0.trans h0'.symm))
      · rw [show k = Fin.castSucc ⟨0, by omega⟩ from Fin.ext h0,
          show k' = Fin.succ ⟨0, by omega⟩ from Fin.ext h1'] at hkk
        exact hends0 hkk
      · rw [show k = Fin.succ ⟨0, by omega⟩ from Fin.ext h1,
          show k' = Fin.castSucc ⟨0, by omega⟩ from Fin.ext h0'] at hkk
        exact hends0 hkk.symm
      · exact hne (Fin.ext (h1.trans h1'.symm))
  -- with two edges `e₀ i₀`, `e₀ i₁`: the middle vertex is above `x`, the ends above `y`
  have htwo : P.length = 2 → ∃ i₀ i₁ : Fin P.length, i₀ ≠ i₁ ∧ i₁.castSucc = i₀.succ ∧
      (∀ k, k = i₀.castSucc ∨ k = i₀.succ ∨ k = i₁.succ) ∧ i₀.castSucc ≠ i₀.succ ∧
      i₀.castSucc ≠ i₁.succ ∧ i₀.succ ≠ i₁.succ ∧ e₀ i₀ ≠ e₀ i₁ ∧
      (B i₀.succ).val.1 = x ∧ (B i₀.castSucc).val.1 = y ∧ (B i₁.succ).val.1 = y := by
    intro hl
    set i₀ : Fin P.length := ⟨0, by omega⟩
    set i₁ : Fin P.length := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀, i₁])
    have hv1 : i₁.castSucc = i₀.succ := Fin.ext rfl
    have he01 : e₀ i₀ ≠ e₀ i₁ := fun h' ↦ h01 (hei h')
    have hin1 : e₀ i₁ ∈ N.datum.graph.ndEdges (B i₀.succ).val :=
      hin0 i₁ _ (hv1 ▸ (hlink i₁).inc_left)
    have h1x : (B i₀.succ).val.1 = x := (hxy' _).resolve_right fun h1y ↦
      hcl i₀.succ (e₀ i₀) (e₀ i₁) (.inl h1y) (hin0 i₀ _ (hlink i₀).inc_right) hin1
        (hmap0 i₀ i₁) he01
    refine ⟨i₀, i₁, h01, hv1, fun k ↦ ?_, fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀]),
      fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀, i₁]),
      fun h' ↦ absurd (congrArg Fin.val h') (by simp [i₀, i₁]), he01, h1x,
      (hxy' _).resolve_left fun h' ↦ hends i₀ (h'.trans h1x.symm),
      (hxy' _).resolve_left fun h' ↦ hends i₁ (by rw [hv1, h1x, h'])⟩
    rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 by have := k.isLt; omega) with h' | h' | h'
    · exact .inl (Fin.ext h')
    · exact .inr (.inl (Fin.ext h'))
    · exact .inr (.inr (Fin.ext h'))
  -- the picture with one edge, and with two edges
  have hED1 : ∀ i : Fin P.length, P.length = 1 →
      P.edgeData = {(P.edgeSize i, P.edgeLabel i)} := by
    intro i hl
    have hcard : Multiset.card P.edgeData = 1 := by simp [LocalPicture.edgeData, hl]
    obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp hcard
    have hpmem : (P.edgeSize i, P.edgeLabel i) ∈ P.edgeData :=
      Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [hp, Multiset.mem_singleton] at hpmem
    rw [hp, hpmem]
  have hED2 : ∀ i₀ i₁ : Fin P.length, i₀ ≠ i₁ → P.length = 2 →
      P.edgeData = {(P.edgeSize i₀, P.edgeLabel i₀), (P.edgeSize i₁, P.edgeLabel i₁)} := by
    intro i₀ i₁ h01 hl
    have huniv : (Finset.univ : Finset (Fin P.length)) = {i₀, i₁} := by
      refine (Finset.eq_univ_of_card _ ?_).symm
      rw [Finset.card_pair h01, Fintype.card_fin, hl]
    rw [LocalPicture.edgeData, huniv]
    simp [h01]
  rcases hxy' k2 with hk2x | hk2y
  · -- `α = φ₀(e₂) = φ₀(e₃)`: `e₂`, `e₃` above `x`, `e₄` above `y`; one edge, at `e₄`
    left
    have hsx := hsidex e₂ k2 hk2 hk2x
    have hmem2 : M₀.toDTMorphism.edgeMap e₂ ∈ N.side f x := hk2x ▸ hside e₂ k2 hk2
    have hk3x : (B k3).val.1 = x := (hxy' k3).resolve_right fun h3 ↦
      hnotx e₃ k3 hk3 h3 (ht.1 ▸ hmem2)
    have hk4y : (B k4).val.1 = y := (hxy' k4).resolve_left fun h4 ↦
      hφ24 (Set.singleton_eq_singleton_iff.mp ((hsidex e₄ k4 hk4 h4).symm.trans hsx)).symm
    refine ⟨by rw [hsx, ht.1], ?_⟩
    rcases (show P.length = 0 ∨ P.length = 1 ∨ P.length = 2 by omega) with hl | hl | hl
    · exfalso
      have : k2 = k4 := Fin.ext (by have := k2.isLt; have := k4.isLt; omega)
      rw [this] at hk2x
      exact hxney (hk2x.symm.trans hk4y)
    · obtain ⟨i, hk01, hsame⟩ := hone hl
      have hinc0 : ∀ k, N.datum.graph.Inc (e₀ i).val (B k).val := fun k ↦ by
        rcases hk01 k with rfl | rfl
        · exact (hlink i).inc_left
        · exact (hlink i).inc_right
      have h32 : k3 = k2 := hsame k3 k2 (hk3x.trans hk2x.symm)
      have hnd2 : N.datum.graph.ndDegree (B k2).val = 3 := by
        have := hc3 k2 (e₀ i) (g e₂) (g e₃) (hin0 i k2 (hinc0 k2)) (hing e₂ k2 hk2)
          (hing e₃ k2 (h32 ▸ hk3)) (hne0g _ _) (hne0g _ _) hne23
        have := (hndB k2).2
        omega
      have hnd4 : N.datum.graph.ndDegree (B k4).val = 2 := by
        have := hndB k4
        have : N.datum.graph.ndDegree (B k4).val ≠ 3 := fun h3 ↦ by
          have := huniq k4 k2 h3 hnd2
          rw [this] at hk4y
          exact hxney (hk2x.symm.trans hk4y)
        omega
      obtain ⟨hsz, hlb⟩ := hpe i k4 e₄ hk4y hnd4 (hinc0 k4) hk4
      rw [hED1 i hl, hsz, hlb]
    · exfalso
      obtain ⟨i₀, i₁, h01, hv1, hv, -, -, -, he01, h1x, h0y, h2y⟩ := htwo hl
      have hxv : ∀ k, (B k).val.1 = x → k = i₀.succ := fun k hk ↦ by
        rcases hv k with rfl | rfl | rfl
        · exact absurd (h0y.symm.trans hk) hxney.symm
        · rfl
        · exact absurd (h2y.symm.trans hk) hxney.symm
      have h2 := hxv k2 hk2x
      have h3 := hxv k3 hk3x
      exact hc4 i₀.succ (e₀ i₀) (e₀ i₁) (g e₂) (g e₃) (hin0 i₀ _ (hlink i₀).inc_right)
        (hin0 i₁ _ (hv1 ▸ (hlink i₁).inc_left)) (hing e₂ _ (h2 ▸ hk2)) (hing e₃ _ (h3 ▸ hk3))
        he01 (hne0g _ _) (hne0g _ _) (hne0g _ _) (hne0g _ _) hne23
  · -- `e₂`, `e₃` above `y`, at different vertices: two edges, the middle vertex above `x`
    have hk3y : (B k3).val.1 = y := (hxy' k3).resolve_left fun h3 ↦
      hnotx e₂ k2 hk2 hk2y (by rw [ht.1]; exact h3 ▸ hside e₃ k3 hk3)
    have hk23 : k2 ≠ k3 := fun h' ↦ hcl k2 (g e₂) (g e₃) (.inl hk2y) (hing e₂ k2 hk2)
      (hing e₃ k2 (h' ▸ hk3)) (hmapg e₂ e₃ ht.1) hne23
    rcases (show P.length = 0 ∨ P.length = 1 ∨ P.length = 2 by omega) with hl | hl | hl
    · exact absurd (Fin.ext (by have := k2.isLt; have := k3.isLt; omega)) hk23
    · obtain ⟨i, -, hsame⟩ := hone hl
      exact absurd (hsame k2 k3 (hk2y.trans hk3y.symm)) hk23
    obtain ⟨i₀, i₁, h01, hv1, hv, hv01, hv02, hv12, he01, h1x, h0y, h2y⟩ := htwo hl
    have hin1 : e₀ i₁ ∈ N.datum.graph.ndEdges (B i₀.succ).val :=
      hin0 i₁ _ (hv1 ▸ (hlink i₁).inc_left)
    have hnd1 : N.datum.graph.ndDegree (B i₀.succ).val = 3 := by
      have := hndB i₀.succ
      have : N.datum.graph.ndDegree (B i₀.succ).val ≠ 2 := fun h2 ↦
        hcl i₀.succ (e₀ i₀) (e₀ i₁) (.inr h2) (hin0 i₀ _ (hlink i₀).inc_right) hin1
          (hmap0 i₀ i₁) he01
      omega
    have hnd02 : ∀ k, k ≠ i₀.succ → N.datum.graph.ndDegree (B k).val = 2 := fun k hk ↦ by
      have := hndB k
      have : N.datum.graph.ndDegree (B k).val ≠ 3 := fun h3 ↦ hk (huniq k _ h3 hnd1)
      omega
    have hyv : ∀ k, (B k).val.1 = y → k = i₀.castSucc ∨ k = i₁.succ := fun k hk ↦ by
      rcases hv k with h' | h' | h'
      · exact .inl h'
      · rw [h'] at hk
        exact absurd (h1x.symm.trans hk) hxney
      · exact .inr h'
    have hyne : ∀ k, (B k).val.1 = y → k ≠ i₀.succ := fun k hk h' ↦ by
      rw [h'] at hk
      exact hxney (h1x.symm.trans hk)
    rcases hxy' k4 with hk4x | hk4y
    · -- `α = φ₀(e₄)`: the ends carry `e₂` and `e₃`
      right
      refine ⟨hsidex e₄ k4 hk4 hk4x, ?_⟩
      rw [hED2 i₀ i₁ h01 hl]
      rcases hyv k2 hk2y with h2 | h2 <;> rcases hyv k3 hk3y with h3 | h3
      · exact absurd (h2.trans h3.symm) hk23
      · obtain ⟨hs0, hl0⟩ := hpe i₀ i₀.castSucc e₂ h0y (hnd02 _ hv01) (hlink i₀).inc_left
          (h2 ▸ hk2)
        obtain ⟨hs1, hl1⟩ := hpe i₁ i₁.succ e₃ h2y (hnd02 _ hv12.symm) (hlink i₁).inc_right
          (h3 ▸ hk3)
        rw [hs0, hl0, hs1, hl1]
      · obtain ⟨hs0, hl0⟩ := hpe i₀ i₀.castSucc e₃ h0y (hnd02 _ hv01) (hlink i₀).inc_left
          (h3 ▸ hk3)
        obtain ⟨hs1, hl1⟩ := hpe i₁ i₁.succ e₂ h2y (hnd02 _ hv12.symm) (hlink i₁).inc_right
          (h2 ▸ hk2)
        rw [hs0, hl0, hs1, hl1, Multiset.pair_comm]
      · exact absurd (h2.trans h3.symm) hk23
    · -- the third edge at `w₀`: `e₄` shares an end with `e₂` or `e₃`, three edges there
      exfalso
      have hfib : ∀ k, (B k).val.1 = y → ∃ i, e₀ i ∈ N.datum.graph.ndEdges (B k).val :=
        fun k hk ↦ by
          rcases hyv k hk with rfl | rfl
          · exact ⟨i₀, hin0 i₀ _ (hlink i₀).inc_left⟩
          · exact ⟨i₁, hin0 i₁ _ (hlink i₁).inc_right⟩
      obtain ⟨i, hi⟩ := hfib k4 hk4y
      have h4 := hnd02 k4 (hyne k4 hk4y)
      have hk : k4 = k2 ∨ k4 = k3 := by
        rcases hyv k4 hk4y with h4' | h4' <;> rcases hyv k2 hk2y with h2 | h2 <;>
          rcases hyv k3 hk3y with h3 | h3
        all_goals first
          | exact absurd (h2.trans h3.symm) hk23
          | exact .inl (h4'.trans h2.symm)
          | exact .inr (h4'.trans h3.symm)
      rcases hk with rfl | rfl
      · have := hc3 k4 (e₀ i) (g e₄) (g e₂) hi (hing e₄ _ hk4) (hing e₂ _ hk2) (hne0g _ _)
          (hne0g _ _) fun h' ↦ he.2.1 (hginj h').symm
        omega
      · have := hc3 k4 (e₀ i) (g e₄) (g e₃) hi (hing e₄ _ hk4) (hing e₃ _ hk3) (hne0g _ _)
          (hne0g _ _) fun h' ↦ he.2.2 (hginj h').symm
        omega

/-- DV19, §6.7, Case {w3-r1-nd3-t3} (B, Eq. (4)). For members `N q`, one for each listed pair, the
balancing condition holds with the paper's weights `K = (1, 1)`. -/
theorem T3.balance (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧
            e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ = M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (N : Fin 2 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      (N q).side (f q) x ∩ W4.edgesAt t u = {(![M₀.toDTMorphism.edgeMap e₃,
        M₀.toDTMorphism.edgeMap e₄] : Fin 2 → E(T.contract {t.val})) q} ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(M₀.edgeIndex e₄.val, ℓ e₄.val)},
        {(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)}] :
        Fin 2 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (![1,
        1] : Fin 2 → ℝ) q *
      (N q).labelling.matrix.det = 0 := by
  -- `det A^(q) = contribution(P_q) - σ₀(J_{A₀}, α_q)`: the edge `k₄` against `e₂, e₃` above
  -- `φ₀(e₃)`, and the edges `k₂, k₃` against `e₄` above `φ₀(e₄)`.
  set c := L.matrix.adjugate (L.tree t)
  have hdet : ∀ q, (N q).labelling.matrix.det =
      (((![{(M₀.edgeIndex e₄.val, ℓ e₄.val)},
        {(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)}] :
        Fin 2 → Multiset (ℕ × Fin m)) q).map fun p ↦ c p.2 / p.1).sum -
      ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e =
        (![M₀.toDTMorphism.edgeMap e₃, M₀.toDTMorphism.edgeMap e₄] :
          Fin 2 → E(T.contract {t.val})) q}, c (ℓ e) / M₀.edgeIndex e := by
    intro q
    obtain ⟨x, P, hx, hside, hP, hD⟩ := hpic q
    rw [det_eq_contribution_sub h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ (N q) (hN q) (f q) (hf q) x hx _
      hside hP, P.contribution_eq_edgeData, hD]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, hdet, finsum_ndEdges_edgeMap_eq_three hnd e₂ e₃ e₄ he, ht.1, ht.2, ht.2.symm,
    ↓reduceIte, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring

/-- DV19, §6.7, Case {w3-r1-nd2}. For the vertex `A₀` above `w₀` with `r₀(A₀) = 1` and
`Neigh_nd(A₀) = {e, e'}`, `|e| ≤ |e'|`: the two edges lie above different edges of `T₀`
(no-return), and `|A₀| = |e'| = |e| + 1` (Lemma 54). Local at `A₀`: the directions differ by
balancing alone, and `t`, `H(M₀) ≅ H(M)`, `val w₀ = 3` and `A₀` above `w₀` are not needed. -/
theorem Nd2.sizes (h : M₀.IsLimit M) (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 2)
    (e e' : M₀.graph.ndEdges A₀.val) (hee : e ≠ e')
    (hle : M₀.edgeIndex e.val ≤ M₀.edgeIndex e'.val) :
    M₀.toDTMorphism.edgeMap e ≠ M₀.toDTMorphism.edgeMap e' ∧
      M₀.vertexIndex A₀ = M₀.edgeIndex e'.val ∧ M₀.edgeIndex e'.val = M₀.edgeIndex e.val + 1 := by
  -- Lemma 54: `|e| + |e'| = 2|A₀| - 1`. Edges above one direction have total size at most `|A₀|`
  -- (balancing), so the directions differ, and then `|e|, |e'| ≤ |A₀|`.
  classical
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  set φ := M₀.toDTMorphism
  have hne : e.val ≠ e'.val := fun h' ↦ hee (Subtype.ext h')
  have hE : M₀.graph.ndEdges A₀.val = {e.val, e'.val} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · rintro x (rfl | rfl)
      exacts [e.prop, e'.prop]
    · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_pair hne]
  have hsum := φ.r_eq_of_ndEdges_eq_pair hdngM₀ hne hE
  rw [hr] at hsum
  have hone : ∀ x ∈ M₀.graph.ndEdges A₀.val, φ.edgeIndex x ≤ φ.vertexIndex A₀ := fun x hx ↦ by
    have hle := φ.sum_edgeIndex_le_vertexIndex (t := φ.edgeMap x) (φ.map_inc hx.1) {x}
      fun g hg ↦ by rw [Finset.mem_singleton.mp hg]; exact ⟨hx.1, rfl⟩
    rwa [Finset.sum_singleton] at hle
  have h1 := hone e.val e.prop
  have h2 := hone e'.val e'.prop
  have hp1 := φ.edgeIndex_pos e.val
  refine ⟨fun heq ↦ ?_, ?_, ?_⟩
  · have hle := φ.sum_edgeIndex_le_vertexIndex (t := φ.edgeMap e) (φ.map_inc e.prop.1)
      {e.val, e'.val} fun g hg ↦ by
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact ⟨e.prop.1, rfl⟩
        · rw [Finset.mem_singleton.mp hg]
          exact ⟨e'.prop.1, heq.symm⟩
    rw [Finset.sum_pair hne] at hle
    have hp2 := φ.edgeIndex_pos e'.val
    omega
  · change φ.vertexIndex A₀ = φ.edgeIndex e'.val
    change φ.edgeIndex e.val ≤ φ.edgeIndex e'.val at hle
    omega
  · change φ.edgeIndex e'.val = φ.edgeIndex e.val + 1
    change φ.edgeIndex e.val ≤ φ.edgeIndex e'.val at hle
    omega

/-- DV19, §6.7, Case {w3-r1-nd2} (C, Figure 31). With `S^(q) = {α}` at the end `x`, the picture of
the member at the `r₀ = 1` vertex `A₀` is one of the listed ones: for `α = φ₀(e)`, one edge `|e| +
1`; for `α = φ₀(e')`, one edge `|e|`; both in the edge `h` of `H` of `e` and `e'`. The third edge at
`w₀` gives no member (row A.3d). `H(M₀) ≅ H(M)` is not needed: the fibre's vertices have `nd = 2` by
Lemma 85 alone. -/
theorem Nd2.picture_mem (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 2)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e e' : M₀.graph.ndEdges A₀.val) (hee : e ≠ e')
    (hle : M₀.edgeIndex e.val ≤ M₀.edgeIndex e'.val)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1)
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e} ∧
      P.edgeData = {(M₀.edgeIndex e.val + 1, ℓ e.val)})
      ∨ (N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e'} ∧
        P.edgeData = {(M₀.edgeIndex e.val, ℓ e.val)}) := by
  -- The fibre above `A₀` is a path of vertices with `nd = 2` and at most one edge (Lemma 86).
  -- Above the end `y` with two edges at `w₀` the vertices have `r = 0` (Prop. 57 (r0-nd2)), so
  -- one vertex of the fibre cannot carry both `e`, `e'` (`|e| ≠ |e'|`, or both on the side of
  -- `x`), and with one edge `e₁` its end above `y` gives `|e₁| = |e_y|`, `h(e₁) = h(e_y)`.
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  obtain ⟨y', hxy⟩ := hx
  set y : V(N.tree) := ⟨y', hxy.right_mem⟩
  have hxy : N.tree.IsLink N.edge.val x.val y.val := hxy
  set A' := f.toGraphIso.vertexEquiv A₀ with hA'def
  have hA' : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r A' = 1 := by rw [f.r_toGraphIso]; exact hr
  have hndA' : N.limit.graph.ndDegree A'.val = 2 := by rw [N.ndDegree_vertexEquiv]; exact hnd
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex A'.val := fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega
  obtain ⟨hφ, -, hsize⟩ := Nd2.sizes h hM hg A₀ hr hnd e e' hee hle
  have hP' := hP
  obtain ⟨B, e₀, hBi, hei, hBr, her, hlink, hvs, hes, hlab, -⟩ := hP'
  have hBfib : ∀ i, (B i).val ∈ V(ndFibre N.limit N.datum A') := fun i ↦ by
    obtain ⟨hc, hd⟩ := (hBr (B i)).mp ⟨i, rfl⟩
    exact ⟨hd, (B i).prop, hc⟩
  have hndB : ∀ i, N.datum.graph.ndDegree (B i).val = 2 := fun i ↦ by
    have h1 := ndDegree_le_of_mem_ndFibre N.isLimit hgN _ hndgA' (hBfib i)
    have h2 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B i).prop
      (hBfib i).1
    omega
  -- (i) at most one edge (Lemma 86: no vertex of the fibre is in case (r1-nd3) or (r2-nd2))
  have hlen : P.length ≤ 1 := by
    obtain ⟨-, hE, -⟩ := card_edgeSet_ndFibre_le N.isLimit hxy hgN hcmN hdngN _ hA' hndgA'
      (by omega)
    have hr0 : {A : V(N.datum.graph) | ContractsTo N.limit N.datum A A' ∧
        ((N.datum.toDTMorphism.r A = 1 ∧ N.datum.graph.ndDegree A.val = 3) ∨
          (N.datum.toDTMorphism.r A = 2 ∧ N.datum.graph.ndDegree A.val = 2))}.ncard = 0 := by
      rw [Set.ncard_eq_zero (Set.toFinite _)]
      refine Set.eq_empty_of_forall_notMem fun A ⟨hA, hcase⟩ ↦ ?_
      have hAd : ¬ N.datum.graph.IsDanglingVertex A.val := fun hd ↦ by
        have := ndDegree_eq_zero_of_isDanglingVertex hd
        omega
      have hAfib : A.val ∈ V(ndFibre N.limit N.datum A') := ⟨hAd, A.prop, hA⟩
      have h1 := ndDegree_le_of_mem_ndFibre N.isLimit hgN _ hndgA' hAfib
      have h2 := N.isLimit.r_le_of_contractsTo hxy hgN _ hA' hA
      omega
    rw [hr0, Nat.card_coe_set_eq, hP.ncard_ndFibre.1] at hE
    omega
  -- the edge of `G^(q)` over `f(ε)`, for `ε ∈ Neigh_nd(A₀)`, and the vertex of the picture at it
  have hover : ∀ ε ∈ M₀.graph.ndEdges A₀.val, ∃ k : Fin (P.length + 1),
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε).val) (B k).val ∧
      ¬ N.datum.graph.IsDanglingEdge (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε).val) := by
    intro ε hε
    have hinc' : N.limit.graph.Inc (f.toGraphIso.edgeEquiv ε).val A'.val :=
      (f.toGraphIso.map_inc_iff ε A₀).mpr hε.1
    obtain ⟨C, hC, hCinc⟩ := N.isLimit.exists_inc_edgeOver hinc'
    have hnde : ¬ N.datum.graph.IsDanglingEdge
        (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε).val) :=
      fun hd ↦ hε.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph ε).mp
        ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
    have hmemE : N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε).val ∈
        E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨hCinc.edge_mem, hnde⟩
    obtain ⟨k, hk⟩ : C ∈ Set.range B :=
      (hBr C).mpr ⟨hC, not_isDanglingVertex_of_inc hmemE hCinc⟩
    exact ⟨k, hk ▸ hCinc, hnde⟩
  -- the member's edges over `f(e)`, `f(e')` as edges of `G^(q)`
  set g : M₀.graph.ndEdges A₀.val → E(N.datum.graph) := fun ε ↦
    ⟨N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε.val).val, N.datum.mem_edgeSet_graph' _⟩
    with hgdef
  have hgsize : ∀ ε : M₀.graph.ndEdges A₀.val, N.datum.edgeIndex (g ε) = M₀.edgeIndex ε.val :=
    fun ε ↦ (N.isLimit.edgeIndex_edgeOver _).trans (f.edgeIndex_toGraphIso ε.val)
  have hgne : g e ≠ g e' := fun h' ↦ hee (Subtype.ext (f.toGraphIso.edgeEquiv.injective
    (Subtype.ext (N.isLimit.edgeOver_injective (congrArg Subtype.val h')))))
  have hgnd : ∀ ε : M₀.graph.ndEdges A₀.val, ¬ N.datum.graph.IsDanglingEdge (g ε).val :=
    fun ε hd ↦ ε.prop.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph ε.val).mp
      ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
  have hgt : ∀ ε, (g ε).val.1 ≠ N.edge := fun ε h' ↦ (f.tree.edgeEquiv ε.val.val.1).prop.2
    (Set.mem_singleton_iff.mpr (congrArg Subtype.val h'))
  have he₀t : ∀ i, (e₀ i).val.1 = N.edge := fun i ↦ ((her (e₀ i)).mp ⟨i, rfl⟩).1.1
  -- the tree side of the vertex at `g ε`
  have hside : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → M₀.toDTMorphism.edgeMap ε ∈ N.side f (B k).val.1 :=
    fun ε k hk ↦ (N.datum.graph_inc.mp hk).1
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  have hxy' : ∀ k : Fin (P.length + 1), (B k).val.1 = x ∨ (B k).val.1 = y := fun k ↦
    IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' ((hBr (B k)).mp ⟨k, rfl⟩).1
  have hnotx : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = y →
      M₀.toDTMorphism.edgeMap ε ∉ N.side f x := fun ε k hk hky ↦
    (N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy (hat ε)).mp (hky ▸ hside ε k hk)
  -- `r = 0` above `y`
  have hry : ∀ k : Fin (P.length + 1), (B k).val.1 = y → N.datum.toDTMorphism.r (B k) = 0 :=
    fun k hk ↦ r_eq_zero_of_fst_eq h huv hcmM hg hw N hcmN f hxy hx1 hk
  -- the size of an edge of `G^(q)` at a vertex `B k` above `y` is `|B k|`
  have hsz : ∀ (k : Fin (P.length + 1)) (z : E(N.datum.graph)), (B k).val.1 = y →
      N.datum.graph.Inc z.val (B k).val → ¬ N.datum.graph.IsDanglingEdge z.val →
      N.datum.edgeIndex z = N.datum.vertexIndex (B k) := fun k z hky hz hzd ↦
    (DTMorphism.local_r0_nd2 hcmN hdngN (hry k hky) (hndB k)).2.2 z ⟨hz, hzd⟩
  obtain ⟨ke, hke, hnde⟩ := hover e.val e.prop
  obtain ⟨ke', hke', hnde'⟩ := hover e'.val e'.prop
  have hsizeR : (M₀.edgeIndex e'.val : ℕ) ≠ M₀.edgeIndex e.val := by omega
  rcases Nat.lt_or_ge P.length 1 with hl0 | hl1
  · -- no edge: one vertex carries both `e` and `e'`
    exfalso
    have hkk : ke = ke' := Fin.ext (by have := ke.isLt; have := ke'.isLt; omega)
    rw [← hkk] at hke'
    rcases hxy' ke with hkx | hky
    · have h2 : ({M₀.toDTMorphism.edgeMap e, M₀.toDTMorphism.edgeMap e'} :
          Set E(T.contract {t.val})) ⊆ N.side f x ∩ W4.edgesAt t u := by
        rw [Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨⟨hkx ▸ hside e ke hke, hat e⟩, ⟨hkx ▸ hside e' ke hke', hat e'⟩⟩
      have := Set.ncard_le_ncard h2 (Set.toFinite _)
      rw [Set.ncard_pair hφ, hx1] at this
      omega
    · have h1 := hsz ke (g e) hky hke hnde
      have h2 := hsz ke (g e') hky hke' hnde'
      rw [hgsize] at h1 h2
      exact hsizeR (h2.trans h1.symm)
  · -- one edge `e₀ i` from `B i.castSucc` to `B i.succ`
    have hl : P.length = 1 := by omega
    set i : Fin P.length := ⟨0, by omega⟩
    have hk01 : ∀ k : Fin (P.length + 1), k = i.castSucc ∨ k = i.succ := fun k ↦ by
      rcases Nat.lt_or_ge k.val 1 with hk | hk
      · exact .inl (Fin.ext (by rw [Fin.val_castSucc]; change k.val = 0; omega))
      · exact .inr (Fin.ext (by rw [Fin.val_succ]; change k.val = 0 + 1; have := k.isLt; omega))
    have hinc0 : ∀ k : Fin (P.length + 1), N.datum.graph.Inc (e₀ i).val (B k).val := fun k ↦ by
      rcases hk01 k with rfl | rfl
      · exact (hlink i).inc_left
      · exact (hlink i).inc_right
    have hnd0 : ¬ N.datum.graph.IsDanglingEdge (e₀ i).val := ((her (e₀ i)).mp ⟨i, rfl⟩).2
    -- `e` and `e'` meet different vertices
    have hkne : ke ≠ ke' := by
      intro hkk
      rw [← hkk] at hke'
      have h3 : ({e₀ i, g e, g e'} : Set E(N.datum.graph)) ⊆ N.datum.graph.ndEdges (B ke).val := by
        rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨⟨hinc0 ke, hnd0⟩, ⟨hke, hnde⟩, ⟨hke', hnde'⟩⟩
      have hne1 : e₀ i ≠ g e := fun h' ↦ hgt e (h' ▸ he₀t i)
      have hne2 : e₀ i ≠ g e' := fun h' ↦ hgt e' (h' ▸ he₀t i)
      have := Set.ncard_le_ncard h3 (Set.toFinite _)
      rw [Set.ncard_eq_three.mpr ⟨_, _, _, hne1, hne2, hgne, rfl⟩, ← ndDegree_eq_ncard_ndEdges,
        hndB] at this
      omega
    -- the two vertices lie above different ends
    have hends : (B i.castSucc).val.1 ≠ (B i.succ).val.1 := by
      intro h'
      have hl' := (N.datum.graph_isLink.mp (hlink i)).1
      rw [he₀t i, h'] at hl'
      exact hl'.ne rfl
    -- the label of `e₀ i` is that of the edge `ε` of `Neigh_nd(A₀)` at its end above `y`
    have hlabel : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
        N.datum.graph.Inc (g ε).val (B k).val → (B k).val.1 = y → P.edgeLabel i = ℓ ε.val := by
      intro ε k hk hky
      obtain ⟨j, hj⟩ := Quotient.exists_rep ε.val.val.2
      obtain ⟨hh, hhm, hhl⟩ := hℓ ε.val ε.prop j hj
      obtain ⟨h₂, he₂, hl₂⟩ := hlab i
      rw [← hl₂, ← hhl]
      refine (hf.2 hh h₂ ε.val.val.1 j hhm ?_).symm
      have hNE : (g ε).val = ⟨ofContractEdge (f.tree.edgeEquiv ε.val.val.1),
          Quotient.mk _ (f.edgePerm ε.val.val.1 j)⟩ := by
        obtain ⟨⟨⟨s, c⟩, hsc⟩, hε⟩ := ε
        change Quotient.mk _ j = c at hj
        subst hj
        rfl
      have hdeg : N.datum.graph.deleteDangling.degree (B k).val = 2 := by
        rw [degree_eq_incidenceCount]; exact hndB k
      rw [val_eq_chain_of_mem he₂, ← hNE]
      exact mem_chain_of_inc hdeg (deleteDangling_inc_iff.mpr ⟨hinc0 k, hnd0⟩)
        (deleteDangling_inc_iff.mpr ⟨hk, hgnd ε⟩)
    -- the picture from the vertex above `y`: one edge of size `|ε_y|`, label `ℓ ε_y`
    have hpic : ∀ (εx εy : M₀.graph.ndEdges A₀.val) (kx ky : Fin (P.length + 1)),
        N.datum.graph.Inc (g εx).val (B kx).val → N.datum.graph.Inc (g εy).val (B ky).val →
        (B kx).val.1 = x → (B ky).val.1 = y →
        N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap εx} ∧
          P.edgeData = {(M₀.edgeIndex εy.val, ℓ εy.val)} := by
      intro εx εy kx ky hkx hky hx' hy'
      refine ⟨?_, ?_⟩
      · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hx1
        have hmem : M₀.toDTMorphism.edgeMap εx ∈ N.side f x ∩ W4.edgesAt t u :=
          ⟨hx' ▸ hside εx kx hkx, hat εx⟩
        rw [ha] at hmem ⊢
        rw [Set.mem_singleton_iff.mp hmem]
      · have hsz0 := hsz ky (e₀ i) hy' (hinc0 ky) hnd0
        have hszy := hsz ky (g εy) hy' hky (hgnd εy)
        rw [hgsize] at hszy
        have hcard : Multiset.card P.edgeData = 1 := by simp [LocalPicture.edgeData, hl]
        rw [Multiset.card_eq_one] at hcard
        obtain ⟨p, hp⟩ := hcard
        have hpmem : (P.edgeSize i, P.edgeLabel i) ∈ P.edgeData :=
          Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
        rw [hp, Multiset.mem_singleton] at hpmem
        rw [hp, ← hpmem, ← hes i, hsz0, ← hszy, hlabel εy ky hky hy']
    have hℓee : ℓ e'.val = ℓ e.val := by
      obtain ⟨hh, hmem, hl⟩ := exists_mem_source_eq h ℓ hℓ e.prop
      obtain ⟨hh', hmem', hl'⟩ := exists_mem_source_eq h ℓ hℓ e'.prop
      have : M₀.graph.deleteDangling.Loopless := Loopless.anti deleteDangling_le
      have hdeg : M₀.graph.deleteDangling.degree A₀.val = 2 := by
        rw [degree_eq_incidenceCount]
        exact hnd
      have hin : e'.val.val ∈ chain M₀.graph e.val.val :=
        mem_chain_of_inc hdeg (e.prop.1.deleteDangling e.prop.2)
          (e'.prop.1.deleteDangling e'.prop.2)
      have hin' := (h.mem_chain_iff hg e.prop.2 _).mp hin
      rw [← hl, ← hl', Subtype.ext ((val_eq_chain_of_mem hmem').trans
        ((chain_eq_of_mem hin').trans (val_eq_chain_of_mem hmem).symm))]
    have hdiff : (B ke).val.1 ≠ (B ke').val.1 := by
      rcases hk01 ke with h0 | h0 <;> rcases hk01 ke' with h1 | h1
      · exact absurd (h0.trans h1.symm) hkne
      · rw [h0, h1]; exact hends
      · rw [h0, h1]; exact fun h' ↦ hends h'.symm
      · exact absurd (h0.trans h1.symm) hkne
    rcases hxy' ke with hkx | hky
    · have hy2 : (B ke').val.1 = y := (hxy' ke').resolve_left fun h' ↦ hdiff (hkx.trans h'.symm)
      left
      obtain ⟨h1, h2⟩ := hpic e e' ke ke' hke hke' hkx hy2
      rw [hsize, hℓee] at h2
      exact ⟨h1, h2⟩
    · have hx2 : (B ke').val.1 = x := (hxy' ke').resolve_right fun h' ↦ hdiff (hky.trans h'.symm)
      right
      exact hpic e' e ke' ke hke' hke hx2 hky

/-- DV19, §6.7, Case {w3-r1-nd2} (B, Eq. (5)). For members `N q`, one for each listed pair, the
balancing condition holds with the paper's weights `K = (1, 1)`. -/
theorem Nd2.balance (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 2)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e e' : M₀.graph.ndEdges A₀.val) (hee : e ≠ e')
    (hle : M₀.edgeIndex e.val ≤ M₀.edgeIndex e'.val)
    (N : Fin 2 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      (N q).side (f q) x ∩ W4.edgesAt t u = {(![M₀.toDTMorphism.edgeMap e,
        M₀.toDTMorphism.edgeMap e'] : Fin 2 → E(T.contract {t.val})) q} ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(M₀.edgeIndex e.val + 1, ℓ e.val)},
        {(M₀.edgeIndex e.val, ℓ e.val)}] :
        Fin 2 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (![1,
        1] : Fin 2 → ℝ) q *
      (N q).labelling.matrix.det = 0 := by
  -- `|e'| = |e| + 1`, the directions differ ({w3-r1-nd2}), and `e, e'` lie on one chain of `G₀`
  -- through the divalent `A₀`, so on one edge of `H`: `ℓ e = ℓ e'`.
  set c := L.matrix.adjugate (L.tree t)
  obtain ⟨hφ, -, hsize⟩ := Nd2.sizes h hM hg A₀ hr hnd e e' hee hle
  have hℓee : ℓ e'.val = ℓ e.val := by
    obtain ⟨hh, hmem, hl⟩ := exists_mem_source_eq h ℓ hℓ e.prop
    obtain ⟨hh', hmem', hl'⟩ := exists_mem_source_eq h ℓ hℓ e'.prop
    have : M₀.graph.deleteDangling.Loopless := Loopless.anti deleteDangling_le
    have hdeg : M₀.graph.deleteDangling.degree A₀.val = 2 := by
      rw [degree_eq_incidenceCount]
      exact hnd
    have hin : e'.val.val ∈ chain M₀.graph e.val.val :=
      mem_chain_of_inc hdeg (e.prop.1.deleteDangling e.prop.2)
        (e'.prop.1.deleteDangling e'.prop.2)
    have hin' := (h.mem_chain_iff hg e.prop.2 _).mp hin
    rw [← hl, ← hl', Subtype.ext ((val_eq_chain_of_mem hmem').trans
      ((chain_eq_of_mem hin').trans (val_eq_chain_of_mem hmem).symm))]
  have hdet : ∀ q, (N q).labelling.matrix.det =
      (((![{(M₀.edgeIndex e.val + 1, ℓ e.val)}, {(M₀.edgeIndex e.val, ℓ e.val)}] :
        Fin 2 → Multiset (ℕ × Fin m)) q).map fun p ↦ c p.2 / p.1).sum -
      ∑ᶠ x ∈ {x ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap x =
        (![M₀.toDTMorphism.edgeMap e, M₀.toDTMorphism.edgeMap e'] :
          Fin 2 → E(T.contract {t.val})) q}, c (ℓ x) / M₀.edgeIndex x := by
    intro q
    obtain ⟨x, P, hx, hside, hP, hD⟩ := hpic q
    rw [det_eq_contribution_sub h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ (N q) (hN q) (f q) (hf q) x hx _
      hside hP, P.contribution_eq_edgeData, hD]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, hdet, finsum_ndEdges_edgeMap_eq_two hnd e e' hee, hφ, hφ.symm, ↓reduceIte,
    Multiset.map_singleton, Multiset.sum_singleton, hℓee, hsize]
  push_cast
  ring

/-- DV19, §6.7, Case {w3} (L3141): `ch w₀ = 1` (Eq. (C)), so some vertex `A₀` above `w₀` has
`r₀(A₀) = 1`. It is not dangling (the vertices of `G` contracting to a dangling vertex are dangling,
with `r = 0` by Lemma 52, and `r₀(A₀)` is their sum, Prop. 64), so `nd(A₀) ∈ {2, 3}`. -/
theorem exists_r_eq_one (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3) :
    ∃ A₀ : V(M₀.graph), M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u ∧
      M₀.toDTMorphism.r A₀ = 1 ∧
      (M₀.graph.ndDegree A₀.val = 2 ∨ M₀.graph.ndDegree A₀.val = 3) := by
  classical
  have hcmM := hM.isChangeMinimal
  have hfrM := hM.hasFullRank
  have hC := h.change_add_degree huv hg hcmM
  rw [hw] at hC
  have hch : M₀.toDTMorphism.change (contractVertex {t.val} u) = 1 := by
    push_cast at hC
    omega
  obtain ⟨A₀, hA₀, hr0⟩ : ∃ A₀ : V(M₀.graph),
      M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u ∧ M₀.toDTMorphism.r A₀ ≠ 0 := by
    by_contra hno
    push Not at hno
    have : M₀.toDTMorphism.change (contractVertex {t.val} u) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun A ↦ by
        rw [finsum_eq_if]
        split_ifs with hA
        · exact hno A hA
        · rfl
    omega
  have hr1 : M₀.toDTMorphism.r A₀ = 1 := by
    have h1 := M₀.toDTMorphism.r_le_change A₀
    have h2 := M₀.toDTMorphism.r_nonneg A₀
    rw [hA₀, hch] at h1
    omega
  have hnd : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ by
    have hall := (h.isDanglingVertex_iff hg A₀).mp hd
    have := h.r_eq_finsum huv hg A₀ hA₀
    have hzero : ∑ᶠ (A : V(M.graph)) (_ : ContractsTo M₀ M A A₀), M.toDTMorphism.r A = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun A ↦ by
        rw [finsum_eq_if]
        split_ifs with hA
        · exact M.toDTMorphism.r_eq_zero_of_isDanglingVertex M.connected_graph hcmM hfrM
            (hall A hA)
        · rfl
    rw [hzero] at this
    omega
  refine ⟨A₀, hA₀, hr1, ?_⟩
  have h1 := h.ndDegree_mem hM hg hH A₀
  have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph A₀.prop hnd
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
  omega

/-- DV19, §6.5–§6.7: a member of `P*(M₀)` has a picture above every non-dangling vertex `A₀` of
`G₀` whose fibre `ndG^q_{A₀}` has at most two edges: the fibre is a tree (Lemma 86's
`isTree_ndFibre`), so a point, an edge or a path `b₀ – b₁ – b₂`. -/
theorem exists_hasPictureVia_of_card_le_two (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hE2 : Nat.card E(ndFibre N.limit N.datum (f.toGraphIso.vertexEquiv A₀)) ≤ 2) :
    ∃ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P := by
  classical
  have hgN := N.genus_limit hM hg hN f
  set A' := f.toGraphIso.vertexEquiv A₀ with hA'def
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex A'.val := by
    rw [N.isDanglingVertex_vertexEquiv_iff]; exact hnd
  set F := ndFibre N.limit N.datum A' with hFdef
  have hT := isTree_ndFibre N.isLimit hgN A' hndgA'
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  have hVfin : V(F).Finite := (Set.toFinite V(N.datum.graph)).subset fun D hD ↦ hD.2.1
  have hEfin : E(F).Finite := (Set.toFinite E(N.datum.graph)).subset fun e he ↦ by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he
    exact (deleteDangling_isLink.mp hab.1.2).1.edge_mem
  have : Finite V(F) := hVfin.to_subtype
  have : Finite E(F) := hEfin.to_subtype
  have hE1 : E(F).ncard ≤ 2 := by rw [← Nat.card_coe_set_eq]; exact hE2
  have hVE : (V(F).ncard : ℤ) = E(F).ncard + 1 := by
    have := ((isTree_iff_connected_and_genus_eq_zero F).mp hT).2
    rw [genus_def] at this
    omega
  -- membership in `F`
  have hmemV : ∀ A : V(N.datum.graph), A.val ∈ V(F) ↔
      N.limit.ContractsTo N.datum A A' ∧ ¬ N.datum.graph.IsDanglingVertex A.val :=
    fun A ↦ ⟨fun ⟨hd, _, hc⟩ ↦ ⟨hc, hd⟩, fun ⟨hc, hd⟩ ↦ ⟨hd, A.prop, hc⟩⟩
  have hmemE : ∀ z : E(N.datum.graph), z.val ∈ E(F) ↔
      z ∈ N.edgesAboveInto A' ∧ ¬ N.datum.graph.IsDanglingEdge z.val := by
    intro z
    rw [edge_mem_iff_exists_isLink]
    constructor
    · rintro ⟨a, b, ⟨⟨hzF, hl⟩, ha, hb⟩⟩
      obtain ⟨hlG, hzd, -, -⟩ := deleteDangling_isLink.mp hl
      exact ⟨⟨hzF, ⟨a, ha.2.1⟩, hlG.inc_left, ha.2.2⟩, hzd⟩
    · rintro ⟨⟨hz1, b, hinc, hc⟩, hzd⟩
      obtain ⟨w, hl⟩ := hinc
      have hwV : w ∈ V(N.datum.graph) := hl.right_mem
      have hze : z.val ∈ E(N.datum.graph.deleteDangling) := by
        rw [edgeSet_deleteDangling]; exact ⟨z.prop, hzd⟩
      have hcw : ContractsTo N.limit N.datum ⟨w, hwV⟩ A' := by
        rw [N.isLimit.contractsTo_iff_below_eq] at hc ⊢
        rw [← hc]
        exact (N.isLimit.below_eq_of_contractLink ⟨z.val, hz1, hl⟩).symm
      exact ⟨b.val, w, ⟨⟨hz1, deleteDangling_isLink.mpr ⟨hl, hzd,
        not_isDanglingVertex_of_inc hze hl.inc_left,
        not_isDanglingVertex_of_inc hze hl.inc_right⟩⟩,
        ⟨not_isDanglingVertex_of_inc hze hl.inc_left, b.prop, hc⟩,
        ⟨not_isDanglingVertex_of_inc hze hl.inc_right, hwV, hcw⟩⟩⟩
  -- an edge of `F` is an edge of `H`
  have hg2N : 2 ≤ N.datum.graph.genus := by
    have := hN.1.2.1
    have := IsFD.two_le_genus hM
    have := hM.2.2
    omega
  have hch : ∀ z : E(N.datum.graph), z.val ∈ E(F) →
      ∃ hh : E(combinatorialType N.datum.graph), z.val ∈ hh.val := fun z hz ↦ by
    have hze : z.val ∈ E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨z.prop, ((hmemE z).mp hz).2⟩
    exact ⟨⟨_, chain_mem_edgeSet_combinatorialType N.datum.connected_graph hg2N hze⟩,
      mem_chain_self hze⟩
  -- each carried edge of `Neigh_nd(A₀)` meets a vertex of `F`
  have hover : ∀ e : M₀.graph.ndEdges A₀.val, ∃ C : V(N.datum.graph), C.val ∈ V(F) ∧
      ∀ (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
        f.graphEdge e.val.val = ⟨s, Quotient.mk _ j⟩ →
        N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ C.val := by
    intro e
    have hinc' : N.limit.graph.Inc (f.toGraphIso.edgeEquiv e.val).val A'.val :=
      (f.toGraphIso.map_inc_iff e.val A₀).mpr e.prop.1
    obtain ⟨C, hC, hCinc⟩ := N.isLimit.exists_inc_edgeOver hinc'
    have hnde : ¬ N.datum.graph.IsDanglingEdge
        (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e.val).val) :=
      fun hd ↦ e.prop.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph e.val).mp
        ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
    have hmE : N.isLimit.edgeOver (f.toGraphIso.edgeEquiv e.val).val ∈
        E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨hCinc.edge_mem, hnde⟩
    refine ⟨C, (hmemV C).mpr ⟨hC, not_isDanglingVertex_of_inc hmE hCinc⟩, fun s j hsj ↦ ?_⟩
    rw [Iso.toGraphIso_edgeEquiv_apply, hsj] at hCinc
    exact hCinc
  -- the two shapes of `F`
  rcases (show E(F).ncard = 0 ∨ E(F).ncard = 1 ∨ E(F).ncard = 2 by omega) with h0 | h1 | h2
  · -- one vertex `b`, no edge
    obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp (show V(F).ncard = 1 by omega)
    have hbV : b ∈ V(N.datum.graph) := (hb ▸ Set.mem_singleton b : b ∈ V(F)).2.1
    have hE0 : E(F) = ∅ := (Set.ncard_eq_zero hEfin).mp h0
    refine CompatibleMember.HasPictureVia.exists_of_enum N f A₀ (n := 0) (fun _ ↦ ⟨b, hbV⟩)
      Fin.elim0      (fun i j _ ↦ Fin.ext (by omega)) (fun i ↦ i.elim0) (fun A ↦ ?_) (fun z ↦ ?_)
      (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun e ↦ ⟨0, ?_⟩)
    · rw [← hmemV, hb, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hA⟩ ↦ hA ▸ rfl, fun hA ↦ ⟨0, Subtype.ext hA.symm⟩⟩
    · rw [← hmemE, hE0]
      simp
    · obtain ⟨C, hCF, hC⟩ := hover e
      rw [hb, Set.mem_singleton_iff] at hCF
      have : C = ⟨b, hbV⟩ := Subtype.ext hCF
      exact this ▸ hC
  · -- one edge `a` joining `p ≠ q`
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
    have haF : a ∈ E(F) := ha ▸ Set.mem_singleton a
    obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet haF
    have := hT.isForest.loopless
    have hpqne := hpq.ne
    have hV2 : V(F) = {p, q} := by
      symm
      refine Set.eq_of_subset_of_ncard_le (by
        rintro z (rfl | rfl)
        exacts [hpq.left_mem, hpq.right_mem]) (by rw [Set.ncard_pair hpqne]; omega) hVfin
    obtain ⟨⟨haF', hl⟩, hp, hq⟩ := hpq
    have hlG := (deleteDangling_isLink.mp hl).1
    let B : Fin 2 → V(N.datum.graph) := ![⟨p, hp.2.1⟩, ⟨q, hq.2.1⟩]
    let ea : E(N.datum.graph) := ⟨a, hlG.edge_mem⟩
    refine CompatibleMember.HasPictureVia.exists_of_enum N f A₀ (n := 1) B (fun _ ↦ ea)
      (fun i j hij ↦ ?_) (fun i j _ ↦ Fin.ext (by omega)) (fun A ↦ ?_) (fun z ↦ ?_)
      (fun i ↦ ?_) (fun i ↦ hch ea haF) (fun e ↦ ?_)
    · fin_cases i <;> fin_cases j <;> simp_all [B, Subtype.ext_iff]
    · rw [← hmemV, hV2]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (hA | hA)
        · exact ⟨0, Subtype.ext hA.symm⟩
        · exact ⟨1, Subtype.ext hA.symm⟩
    · rw [← hmemE, ha, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hz⟩ ↦ hz ▸ rfl, fun hz ↦ ⟨0, Subtype.ext hz.symm⟩⟩
    · fin_cases i
      exact hlG
    · obtain ⟨C, hCF, hC⟩ := hover e
      rw [hV2] at hCF
      rcases hCF with hCp | hCq
      · exact ⟨0, fun s j hsj ↦ (show C = B 0 from Subtype.ext hCp) ▸ hC s j hsj⟩
      · exact ⟨1, fun s j hsj ↦ (show C = B 1 from Subtype.ext hCq) ▸ hC s j hsj⟩
  · -- two edges `a₁`, `a₂`: a path `b₀ –a₁– b₁ –a₂– b₂`
    obtain ⟨a₁, a₂, ha12, ha⟩ := Set.ncard_eq_two.mp h2
    have ha₁F : a₁ ∈ E(F) := by rw [ha]; exact Set.mem_insert _ _
    have ha₂F : a₂ ∈ E(F) := by rw [ha]; exact Set.mem_insert_of_mem _ rfl
    have := hT.isForest.loopless
    obtain ⟨b₀, b₁, b₂, h01, h12, h02, hl₁, hl₂⟩ : ∃ b₀ b₁ b₂, b₀ ≠ b₁ ∧ b₁ ≠ b₂ ∧ b₀ ≠ b₂ ∧
        F.IsLink a₁ b₀ b₁ ∧ F.IsLink a₂ b₁ b₂ := by
      obtain ⟨p₁, q₁, h₁⟩ := exists_isLink_of_mem_edgeSet ha₁F
      obtain ⟨p₂, q₂, h₂⟩ := exists_isLink_of_mem_edgeSet ha₂F
      have hpar : ∀ {x y}, F.IsLink a₁ x y → F.IsLink a₂ x y → False :=
        fun h h' ↦ ha12 (hT.isForest.eq_of_isLink h' h)
      have hshare : p₁ = p₂ ∨ p₁ = q₂ ∨ q₁ = p₂ ∨ q₁ = q₂ := by
        by_contra hno
        push Not at hno
        obtain ⟨n1, n2, n3, n4⟩ := hno
        have hsub : ({p₁, q₁, p₂, q₂} : Set _) ⊆ V(F) := by
          rintro z (rfl | rfl | rfl | rfl)
          exacts [h₁.left_mem, h₁.right_mem, h₂.left_mem, h₂.right_mem]
        have hle := Set.ncard_le_ncard hsub hVfin
        rw [Set.ncard_insert_of_notMem (by simp [h₁.ne, n1, n2]),
          Set.ncard_insert_of_notMem (by simp [n3, n4]), Set.ncard_pair h₂.ne] at hle
        omega
      rcases hshare with h | h | h | h
      · rw [← h] at h₂
        exact ⟨q₁, p₁, q₂, h₁.ne.symm, h₂.ne, fun h' ↦ hpar h₁ (by rw [h']; exact h₂),
          h₁.symm, h₂⟩
      · rw [← h] at h₂
        exact ⟨q₁, p₁, p₂, h₁.ne.symm, h₂.ne.symm,
          fun h' ↦ hpar h₁ (by rw [h']; exact h₂.symm), h₁.symm, h₂.symm⟩
      · rw [← h] at h₂
        exact ⟨p₁, q₁, q₂, h₁.ne, h₂.ne, fun h' ↦ hpar h₁ (by rw [h']; exact h₂.symm), h₁, h₂⟩
      · rw [← h] at h₂
        exact ⟨p₁, q₁, p₂, h₁.ne, h₂.ne.symm, fun h' ↦ hpar h₁ (by rw [h']; exact h₂), h₁,
          h₂.symm⟩
    have hV : V(F) = {b₀, b₁, b₂} := by
      symm
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ hVfin
      · rintro z (rfl | rfl | rfl)
        exacts [hl₁.left_mem, hl₁.right_mem, hl₂.right_mem]
      · rw [Set.ncard_insert_of_notMem (by simp [h01, h02]), Set.ncard_pair h12]
        omega
    obtain ⟨⟨-, hl₁'⟩, hb₀, hb₁⟩ := hl₁
    obtain ⟨⟨-, hl₂'⟩, -, hb₂⟩ := hl₂
    have hlG₁ := (deleteDangling_isLink.mp hl₁').1
    have hlG₂ := (deleteDangling_isLink.mp hl₂').1
    let B : Fin 3 → V(N.datum.graph) := ![⟨b₀, hb₀.2.1⟩, ⟨b₁, hb₁.2.1⟩, ⟨b₂, hb₂.2.1⟩]
    let ee : Fin 2 → E(N.datum.graph) := ![⟨a₁, hlG₁.edge_mem⟩, ⟨a₂, hlG₂.edge_mem⟩]
    refine CompatibleMember.HasPictureVia.exists_of_enum N f A₀ (n := 2) B ee
      (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) (fun A ↦ ?_) (fun z ↦ ?_)
      (fun i ↦ ?_) (fun i ↦ ?_) (fun e ↦ ?_)
    · have hv := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | exact (h01 hv).elim | exact (h01 hv.symm).elim | exact (h12 hv).elim
        | exact (h12 hv.symm).elim | exact (h02 hv).elim | exact (h02 hv.symm).elim
    · have hv := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | exact (ha12 hv).elim | exact (ha12 hv.symm).elim
    · rw [← hmemV, hV]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (hA | hA | hA)
        · exact ⟨0, Subtype.ext hA.symm⟩
        · exact ⟨1, Subtype.ext hA.symm⟩
        · exact ⟨2, Subtype.ext hA.symm⟩
    · rw [← hmemE, ha]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (hz | hz)
        · exact ⟨0, Subtype.ext hz.symm⟩
        · exact ⟨1, Subtype.ext hz.symm⟩
    · fin_cases i
      · exact hlG₁
      · exact hlG₂
    · fin_cases i
      · exact hch _ ha₁F
      · exact hch _ ha₂F
    · obtain ⟨C, hCF, hC⟩ := hover e
      rw [hV] at hCF
      rcases hCF with hC0 | hC1 | hC2
      · exact ⟨0, fun s j hsj ↦ (show C = B 0 from Subtype.ext hC0) ▸ hC s j hsj⟩
      · exact ⟨1, fun s j hsj ↦ (show C = B 1 from Subtype.ext hC1) ▸ hC s j hsj⟩
      · exact ⟨2, fun s j hsj ↦ (show C = B 2 from Subtype.ext hC2) ▸ hC s j hsj⟩

/-- DV19, §6.5–§6.7: a member of `P*(M₀)` has a picture above every non-dangling vertex `A₀` above
`w₀` with `r₀(A₀) ≤ 1` (and `nd(A₀) ≤ 3`): by Lemma 86 the fibre is a path with at most two edges
(`exists_hasPictureVia_of_card_le_two`). -/
theorem exists_hasPictureVia_of_r_le_one (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) (A₀ : V(M₀.graph))
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ ≤ 1) (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val)
    (hnd₃ : M₀.graph.ndDegree A₀.val ≤ 3) {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit) :
    ∃ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P := by
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hcmN := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  obtain ⟨x, y, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  set A' := f.toGraphIso.vertexEquiv A₀ with hA'def
  have hA' : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r A' ≤ 1 := by rw [f.r_toGraphIso]; exact hr
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex A'.val := by
    rw [N.isDanglingVertex_vertexEquiv_iff]; exact hnd
  have hnd₃' : N.limit.graph.ndDegree A'.val ≤ 3 := by rw [N.ndDegree_vertexEquiv]; exact hnd₃
  obtain ⟨-, hE, hrr⟩ := card_edgeSet_ndFibre_le N.isLimit hxy hgN hcmN hdngN _ hA' hndgA' hnd₃'
  exact exists_hasPictureVia_of_card_le_two hM hg A₀ hnd N hN f
    (show Nat.card E(ndFibre N.limit N.datum A') ≤ 2 by omega)

omit [Fintype E(T)] in
/-- DV19, §6.7, Case {w3} (§6.4): the two ends of the contracted edge of a member share the three
edges at `w₀`. -/
theorem ncard_side_add (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hcm : M.toDTMorphism.IsChangeMinimal) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (hN : N.datum.toDTMorphism.IsChangeMinimal) (f : M₀.Iso N.limit) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) :
    (N.side f x ∩ W4.edgesAt t u).ncard + (N.side f y ∩ W4.edgesAt t u).ncard = 3 := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hsplit : ∀ s ∈ W4.edgesAt t u, (s ∈ N.side f y ↔ s ∉ N.side f x) := fun s hs ↦
    N.mem_side_iff_not_mem_side h huv hg hcm hN f hxy hs
  have hunion : (N.side f x ∩ W4.edgesAt t u) ∪ (N.side f y ∩ W4.edgesAt t u) =
      W4.edgesAt t u := by
    ext s
    constructor
    · rintro (⟨-, hs⟩ | ⟨-, hs⟩) <;> exact hs
    · intro hs
      by_cases hsx : s ∈ N.side f x
      · exact .inl ⟨hsx, hs⟩
      · exact .inr ⟨(hsplit s hs).mpr hsx, hs⟩
  have hdisj : Disjoint (N.side f x ∩ W4.edgesAt t u) (N.side f y ∩ W4.edgesAt t u) :=
    Set.disjoint_left.mpr fun s ⟨hsx, hs⟩ ⟨hsy, _⟩ ↦ (hsplit s hs).mp hsy hsx
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion, ncard_edgesAt, hw]

section Members

/-! The E rows (`members_exist`) build members with `CompatibleMember.regrow`, whose base tree
lives on `Option` of the vertex and edge types of `T`: they are stated for `α β : Type`, like
`CompatibleMember` itself. -/

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

/-- DV19, §6.7, Case {w3-r1-nd3-t3} (E, L3417–3499, Figure 30). Every listed picture occurs: for
each
listed pair `(α, edgeData)` there is a member with `S^(q) = {α}` and that picture at `A₀`. -/
theorem T3.members_exist (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧
            e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ = M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (s : E(T.contract {t.val})) (D : Multiset (ℕ × Fin m))
    (hsD : (s = M₀.toDTMorphism.edgeMap e₃ ∧ D = {(M₀.edgeIndex e₄.val, ℓ e₄.val)})
      ∨ (s = M₀.toDTMorphism.edgeMap e₄ ∧
        D = {(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = {s} ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D := by
  classical
  obtain ⟨N, f, x, hN, hf, hx, hside⟩ := T3.exists_member h huv hM hg hH hw A₀ hA₀ hr hnd L e₂ e₃ e₄
    he ht s (hsD.imp (·.1) (·.1))
  have hside' : N.side f x ∩ W4.edgesAt t u = {s} := hside
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₂.prop.2 (hd.2 _ e₂.prop.1)
  obtain ⟨P, hP⟩ := exists_hasPictureVia_of_r_le_one h huv hM hg A₀ hA₀ hr.le hndA hnd.le N hN f
  have hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1 := by rw [hside', Set.ncard_singleton]
  refine ⟨N, f, x, P, hN, hf, hx, hside', hP, ?_⟩
  rcases T3.picture_mem h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ e₄ he ht N hN f hf x hx hx1 hP
    with ⟨hs₁, hD₁⟩ | ⟨hs₁, hD₁⟩ <;> rcases hsD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hD₁
  · exact absurd (Set.singleton_eq_singleton_iff.mp (hside'.symm.trans hs₁)) ht.2.symm
  · exact absurd (Set.singleton_eq_singleton_iff.mp (hside'.symm.trans hs₁)) ht.2
  · exact hD₁

/-- DV19, §6.7, Case {w3-r1-nd2} (E, L3504–3568, Figure 31). Every listed picture occurs: for each
listed pair `(α, edgeData)` there is a member with `S^(q) = {α}` and that picture at `A₀`. -/
theorem Nd2.members_exist (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 2)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e e' : M₀.graph.ndEdges A₀.val) (hee : e ≠ e')
    (hle : M₀.edgeIndex e.val ≤ M₀.edgeIndex e'.val)
    (s : E(T.contract {t.val})) (D : Multiset (ℕ × Fin m))
    (hsD : (s = M₀.toDTMorphism.edgeMap e ∧ D = {(M₀.edgeIndex e.val + 1, ℓ e.val)})
      ∨ (s = M₀.toDTMorphism.edgeMap e' ∧ D = {(M₀.edgeIndex e.val, ℓ e.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = {s} ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D := by
  classical
  obtain ⟨hτ, hA, hk⟩ := Nd2.sizes h hM hg A₀ hr hnd e e' hee hle
  obtain ⟨N, f, x, hN, hf, hx, hside⟩ := Nd2.exists_member h huv hM hg hH hw A₀ hA₀ hnd L e e'
    hee hτ hA hk s (hsD.imp (·.1) (·.1))
  have hside' : N.side f x ∩ W4.edgesAt t u = {s} := hside
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e.prop.2 (hd.2 _ e.prop.1)
  obtain ⟨P, hP⟩ := exists_hasPictureVia_of_r_le_one h huv hM hg A₀ hA₀ hr.le hndA (by omega) N hN
    f
  have hx1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1 := by rw [hside', Set.ncard_singleton]
  refine ⟨N, f, x, P, hN, hf, hx, hside', hP, ?_⟩
  rcases Nd2.picture_mem h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e e' hee hle N hN f hf x hx hx1 hP
    with ⟨hs₁, hD₁⟩ | ⟨hs₁, hD₁⟩ <;> rcases hsD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hD₁
  · exact absurd (Set.singleton_eq_singleton_iff.mp (hside'.symm.trans hs₁)) (Ne.symm hτ)
  · exact absurd (Set.singleton_eq_singleton_iff.mp (hside'.symm.trans hs₁)) hτ
  · exact hD₁

/-- DV19, §6.7, Case {w3-r1-nd3-t2-(a=k4)} (E, L3181–3313, Figure 28). Every listed picture occurs:
for
each listed pair `(α, edgeData)` there is a member with `S^(q) = {α}` and that picture at `A₀`. -/
theorem T2Eq.members_exist (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧
            e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (hmax : M₀.edgeIndex e₂.val ≤ M₀.edgeIndex e₄.val ∧ M₀.edgeIndex e₃.val ≤ M₀.edgeIndex e₄.val)
    (hA : M₀.vertexIndex A₀ = M₀.edgeIndex e₄.val)
    (s : E(T.contract {t.val})) (D : Multiset (ℕ × Fin m))
    (hsD : (s = M₀.toDTMorphism.edgeMap e₄ ∧
      D = {(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)})
      ∨ (s = M₀.toDTMorphism.edgeMap e₄ ∧ D = {(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)})
      ∨ (s = M₀.toDTMorphism.edgeMap e₂ ∧ D = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)})
      ∨ (s = M₀.toDTMorphism.edgeMap e₃ ∧ D = {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = {s} ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D := by
  classical
  have hcmM := hM.isChangeMinimal
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have h23 : e₂.val ≠ e₃.val := fun h' ↦ he.1 (Subtype.ext h')
  have h24 : e₂.val ≠ e₄.val := fun h' ↦ he.2.1 (Subtype.ext h')
  have h34 : e₃.val ≠ e₄.val := fun h' ↦ he.2.2 (Subtype.ext h')
  have hnd3 : M₀.graph.ndEdges A₀.val = {e₂.val, e₃.val, e₄.val} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ (rfl | rfl | rfl)
      · exact e₂.prop
      · exact e₃.prop
      · exact e₄.prop
    · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨h23, h24⟩), Set.ncard_pair h34]
  have hr54 := DTMorphism.r_eq_of_ndEdges_eq_triple _ hdng₀ h23 h24 h34 hnd3
  rw [hr] at hr54
  have hp2 := M₀.edgeIndex_pos e₂.val
  have hp3 := M₀.edgeIndex_pos e₃.val
  change (1 : ℤ) = 1 + 2 * (M₀.vertexIndex A₀ : ℤ) - M₀.edgeIndex e₂.val - M₀.edgeIndex e₃.val -
    M₀.edgeIndex e₄.val at hr54
  have hk23 : M₀.edgeIndex e₂.val + M₀.edgeIndex e₃.val = M₀.vertexIndex A₀ := by omega
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₂.prop.2 (hd.2 _ e₂.prop.1)
  have hcard2 : ∀ (a b : ℕ × Fin m), Multiset.card ({a, b} : Multiset (ℕ × Fin m)) = 2 :=
    fun _ _ ↦ rfl
  have hmem1 : ∀ {x y : ℕ} {l l' : Fin m}, (x, l) ∈ ({(y, l')} : Multiset (ℕ × Fin m)) →
      x = y := fun h' ↦ congrArg Prod.fst (Multiset.mem_singleton.mp h')
  obtain ⟨ht23, ht24, ht34⟩ := ht
  rcases hsD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Position I, side `{φ₀(e₄)}`
    obtain ⟨N, f, x, hN, hf, hx, hside, hpic⟩ := T2.exists_I h huv hM hg hH hw A₀ hA₀ hr hnd L
      e₄ e₂ e₃ ⟨Ne.symm ht24, Ne.symm ht34, ht23⟩ hk23
    obtain ⟨P, hP⟩ := exists_hasPictureVia_of_r_le_one h huv hM hg A₀ hA₀ hr.le hndA hnd.le N
      hN f
    refine ⟨N, f, x, P, hN, hf, hx, hside, hP, ?_⟩
    rcases T2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₄ e₂ e₃
      ⟨Ne.symm he.2.1, Ne.symm he.2.2, he.1⟩ ⟨Ne.symm ht24, Ne.symm ht34, ht23⟩ N hN f hf x hx
      hside hP with ⟨hD, -⟩ | ⟨-, hlt⟩ | ⟨hD, -⟩
    · exact hD
    · omega
    · have := hpic P hP
      rw [← P.card_edgeData, hD, Multiset.card_singleton] at this
      omega
  · -- Position II.b, side `{φ₀(e₄)}`
    obtain ⟨N, f, x, hN, hf, hx, hside, hpic⟩ := T2.exists_IIb h huv hM hg hH hw A₀ hA₀ hr hnd L
      e₄ e₂ e₃ ⟨Ne.symm ht24, Ne.symm ht34, ht23⟩ (by omega) (by omega)
    obtain ⟨P, hP⟩ := exists_hasPictureVia_of_r_le_one h huv hM hg A₀ hA₀ hr.le hndA hnd.le N
      hN f
    refine ⟨N, f, x, P, hN, hf, hx, hside, hP, ?_⟩
    rcases T2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₄ e₂ e₃
      ⟨Ne.symm he.2.1, Ne.symm he.2.2, he.1⟩ ⟨Ne.symm ht24, Ne.symm ht34, ht23⟩ N hN f hf x hx
      hside hP with ⟨hD, -⟩ | ⟨-, hlt⟩ | ⟨hD, -⟩
    · have := (hpic P hP).2
      rw [← P.card_edgeData, hD, hcard2] at this
      omega
    · omega
    · exact hD
  · -- Position II.a, side `{φ₀(e₂)}`
    obtain ⟨N, f, x, hN, hf, hx, hside, hpic⟩ := T2.exists_IIa h huv hM hg hH hw A₀ hA₀ hr hnd L
      e₂ e₃ e₄ ⟨ht23, ht24, ht34⟩ (by omega)
    obtain ⟨P, hP⟩ := exists_hasPictureVia_of_r_le_one h huv hM hg A₀ hA₀ hr.le hndA hnd.le N
      hN f
    refine ⟨N, f, x, P, hN, hf, hx, hside, hP, ?_⟩
    rcases T2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ e₄ he ⟨ht23, ht24, ht34⟩
      N hN f hf x hx hside hP with ⟨-, -, hAa⟩ | ⟨hD, -⟩ | ⟨hD, -⟩
    · omega
    · exact hD
    · obtain ⟨l, hl⟩ := hpic P hP
      rw [hD] at hl
      have := hmem1 hl
      omega
  · -- Position II.a, side `{φ₀(e₃)}`
    obtain ⟨N, f, x, hN, hf, hx, hside, hpic⟩ := T2.exists_IIa h huv hM hg hH hw A₀ hA₀ hr hnd L
      e₃ e₂ e₄ ⟨Ne.symm ht23, ht34, ht24⟩ (by omega)
    obtain ⟨P, hP⟩ := exists_hasPictureVia_of_r_le_one h huv hM hg A₀ hA₀ hr.le hndA hnd.le N
      hN f
    refine ⟨N, f, x, P, hN, hf, hx, hside, hP, ?_⟩
    rcases T2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₃ e₂ e₄
      ⟨Ne.symm he.1, he.2.2, he.2.1⟩ ⟨Ne.symm ht23, ht34, ht24⟩ N hN f hf x hx hside hP
      with ⟨-, -, hAa⟩ | ⟨hD, -⟩ | ⟨hD, -⟩
    · omega
    · exact hD
    · obtain ⟨l, hl⟩ := hpic P hP
      rw [hD] at hl
      have := hmem1 hl
      omega

/-- DV19, §6.7, Case {w3-r1-nd3-t2-(a>k4)} (E, L3318–3412, Figure 29). Every listed picture occurs:
for
each listed pair `(α, edgeData)` there is a member with `S^(q) = {α}` and that picture at `A₀`. -/
theorem T2Gt.members_exist (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧
            e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (hmax : M₀.edgeIndex e₂.val ≤ M₀.edgeIndex e₄.val ∧ M₀.edgeIndex e₃.val ≤ M₀.edgeIndex e₄.val)
    (hA : M₀.edgeIndex e₄.val < M₀.vertexIndex A₀)
    (s : E(T.contract {t.val})) (D : Multiset (ℕ × Fin m))
    (hsD : (s = M₀.toDTMorphism.edgeMap e₄ ∧ D = {(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)})
      ∨ (s = M₀.toDTMorphism.edgeMap e₄ ∧ D = {(M₀.edgeIndex e₄.val + 1, ℓ e₄.val)})
      ∨ (s = M₀.toDTMorphism.edgeMap e₂ ∧ D = {(M₀.edgeIndex e₂.val - 1, ℓ e₂.val)})
      ∨ (s = M₀.toDTMorphism.edgeMap e₂ ∧ D = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)})
      ∨ (s = M₀.toDTMorphism.edgeMap e₃ ∧ D = {(M₀.edgeIndex e₃.val - 1, ℓ e₃.val)})
      ∨ (s = M₀.toDTMorphism.edgeMap e₃ ∧ D = {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = {s} ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D := by
  classical
  have hcmM := hM.isChangeMinimal
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have h23 : e₂.val ≠ e₃.val := fun h' ↦ he.1 (Subtype.ext h')
  have h24 : e₂.val ≠ e₄.val := fun h' ↦ he.2.1 (Subtype.ext h')
  have h34 : e₃.val ≠ e₄.val := fun h' ↦ he.2.2 (Subtype.ext h')
  have hnd3 : M₀.graph.ndEdges A₀.val = {e₂.val, e₃.val, e₄.val} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ (rfl | rfl | rfl)
      · exact e₂.prop
      · exact e₃.prop
      · exact e₄.prop
    · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨h23, h24⟩), Set.ncard_pair h34]
  have hr54 := DTMorphism.r_eq_of_ndEdges_eq_triple _ hdng₀ h23 h24 h34 hnd3
  rw [hr] at hr54
  have hp2 := M₀.edgeIndex_pos e₂.val
  have hp3 := M₀.edgeIndex_pos e₃.val
  change (1 : ℤ) = 1 + 2 * (M₀.vertexIndex A₀ : ℤ) - M₀.edgeIndex e₂.val - M₀.edgeIndex e₃.val -
    M₀.edgeIndex e₄.val at hr54
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₂.prop.2 (hd.2 _ e₂.prop.1)
  have hcard2 : ∀ (a b : ℕ × Fin m), Multiset.card ({a, b} : Multiset (ℕ × Fin m)) = 2 :=
    fun _ _ ↦ rfl
  have hmem1 : ∀ {x y : ℕ} {l l' : Fin m}, (x, l) ∈ ({(y, l')} : Multiset (ℕ × Fin m)) →
      x = y := fun h' ↦ congrArg Prod.fst (Multiset.mem_singleton.mp h')
  have hp4 := M₀.edgeIndex_pos e₄.val
  obtain ⟨ht23, ht24, ht34⟩ := ht
  -- Position II.b (one edge `|e_a| - 1`) and II.a (one edge `|e_a| + 1`) for each `a`
  have hIIb : ∀ (ea eb ec : M₀.graph.ndEdges A₀.val), (ea ≠ eb ∧ ea ≠ ec ∧ eb ≠ ec) →
      (M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap eb ∧
        M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap ec ∧
        M₀.toDTMorphism.edgeMap eb ≠ M₀.toDTMorphism.edgeMap ec) →
      M₀.edgeIndex ea.val < M₀.vertexIndex A₀ →
      M₀.edgeIndex eb.val < M₀.vertexIndex A₀ → M₀.edgeIndex ec.val < M₀.vertexIndex A₀ →
      ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
        (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧
          N.tree.Inc N.edge.val x.val ∧
          N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap ea} ∧
          N.HasPictureVia f A₀ P ∧ P.edgeData = {(M₀.edgeIndex ea.val - 1, ℓ ea.val)} := by
    intro ea eb ec he' ht' ha hb hc
    obtain ⟨N, f, x, hN, hf, hx, hside, hpic⟩ :=
      T2.exists_IIb h huv hM hg hH hw A₀ hA₀ hr hnd L ea eb ec ht' hb hc
    obtain ⟨P, hP⟩ := exists_hasPictureVia_of_r_le_one h huv hM hg A₀ hA₀ hr.le hndA hnd.le N
      hN f
    refine ⟨N, f, x, P, hN, hf, hx, hside, hP, ?_⟩
    rcases T2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ ea eb ec he' ht' N hN f hf x hx
      hside hP with ⟨-, -, hAa⟩ | ⟨hD, -⟩ | ⟨hD, -⟩
    · omega
    · obtain ⟨⟨l, hl⟩, -⟩ := hpic P hP
      rw [hD] at hl
      have := hmem1 hl
      have := M₀.edgeIndex_pos ea.val
      omega
    · exact hD
  have hIIa : ∀ (ea eb ec : M₀.graph.ndEdges A₀.val), (ea ≠ eb ∧ ea ≠ ec ∧ eb ≠ ec) →
      (M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap eb ∧
        M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap ec ∧
        M₀.toDTMorphism.edgeMap eb ≠ M₀.toDTMorphism.edgeMap ec) →
      M₀.edgeIndex ea.val < M₀.vertexIndex A₀ →
      ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
        (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧
          N.tree.Inc N.edge.val x.val ∧
          N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap ea} ∧
          N.HasPictureVia f A₀ P ∧ P.edgeData = {(M₀.edgeIndex ea.val + 1, ℓ ea.val)} := by
    intro ea eb ec he' ht' ha
    obtain ⟨N, f, x, hN, hf, hx, hside, hpic⟩ :=
      T2.exists_IIa h huv hM hg hH hw A₀ hA₀ hr hnd L ea eb ec ht' ha
    obtain ⟨P, hP⟩ := exists_hasPictureVia_of_r_le_one h huv hM hg A₀ hA₀ hr.le hndA hnd.le N
      hN f
    refine ⟨N, f, x, P, hN, hf, hx, hside, hP, ?_⟩
    rcases T2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ ea eb ec he' ht' N hN f hf x hx
      hside hP with ⟨-, -, hAa⟩ | ⟨hD, -⟩ | ⟨hD, -⟩
    · omega
    · exact hD
    · obtain ⟨l, hl⟩ := hpic P hP
      rw [hD] at hl
      have := hmem1 hl
      omega
  have h4 : M₀.edgeIndex e₄.val < M₀.vertexIndex A₀ := hA
  have h2 : M₀.edgeIndex e₂.val < M₀.vertexIndex A₀ := by omega
  have h3 : M₀.edgeIndex e₃.val < M₀.vertexIndex A₀ := by omega
  have he4 : e₄ ≠ e₂ ∧ e₄ ≠ e₃ ∧ e₂ ≠ e₃ := ⟨Ne.symm he.2.1, Ne.symm he.2.2, he.1⟩
  have ht4 : M₀.toDTMorphism.edgeMap e₄ ≠ M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₄ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ :=
    ⟨Ne.symm ht24, Ne.symm ht34, ht23⟩
  have he3 : e₃ ≠ e₂ ∧ e₃ ≠ e₄ ∧ e₂ ≠ e₄ := ⟨Ne.symm he.1, he.2.2, he.2.1⟩
  have ht3 : M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ :=
    ⟨Ne.symm ht23, ht34, ht24⟩
  rcases hsD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hIIb e₄ e₂ e₃ he4 ht4 h4 h2 h3
  · exact hIIa e₄ e₂ e₃ he4 ht4 h4
  · exact hIIb e₂ e₃ e₄ he ⟨ht23, ht24, ht34⟩ h2 h3 h4
  · exact hIIa e₂ e₃ e₄ he ⟨ht23, ht24, ht34⟩ h2
  · exact hIIb e₃ e₂ e₄ he3 ht3 h3 h2 h4
  · exact hIIa e₃ e₂ e₄ he3 ht3 h3

end Members

section Family

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u : V(T)} {m : ℕ}

/-- The members for a list of slots `(s q, D q)` of §6.7 (a side `{s q}` and the `edgeData` of the
picture above `A₀`): `M` itself in its own slot `q₀`, and a member given by `hex` in each other
slot. -/
theorem exists_members_family (L : M.Labelling m m) (h : M₀.IsLimit M)
    (hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1) (hM : M.IsFD g) (A₀ : V(M₀.graph))
    {n : ℕ} (s : Fin n → E(T.contract {t.val})) (D : Fin n → Multiset (ℕ × Fin m)) (q₀ : Fin n)
    (x₀ : V(T)) (P₀ : LocalPicture M₀ A₀ m) (hx₀ : T.Inc t.val x₀.val)
    (hs₀ : (CompatibleMember.self L h hm).side (Iso.refl M₀) x₀ ∩ W4.edgesAt t u = {s q₀})
    (hP₀ : (CompatibleMember.self L h hm).HasPictureVia (Iso.refl M₀) A₀ P₀)
    (hD₀ : P₀.edgeData = D q₀)
    (hex : ∀ q, q ≠ q₀ → ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
      (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧
        N.tree.Inc N.edge.val x.val ∧ N.side f x ∩ W4.edgesAt t u = {s q} ∧
        N.HasPictureVia f A₀ P ∧ P.edgeData = D q) :
    ∃ (N : Fin n → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      (∀ q, (N q).datum.InPStar g M₀) ∧ (∀ q, CompatibleVia L (N q).labelling (f q)) ∧
      (∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
        (N q).tree.Inc (N q).edge.val x.val ∧ (N q).side (f q) x ∩ W4.edgesAt t u = {s q} ∧
        (N q).HasPictureVia (f q) A₀ P ∧ P.edgeData = D q) ∧
      ∃ q, Nonempty ((N q).datum.Iso M) := by
  classical
  let Pack : Fin n → Type 1 := fun q ↦ {p : (Σ N : CompatibleMember L M₀, M₀.Iso N.limit) //
    p.1.datum.InPStar g M₀ ∧ CompatibleVia L p.1.labelling p.2 ∧
      ∃ (x : V(p.1.tree)) (P : LocalPicture M₀ A₀ m), p.1.tree.Inc p.1.edge.val x.val ∧
        p.1.side p.2 x ∩ W4.edgesAt t u = {s q} ∧ p.1.HasPictureVia p.2 A₀ P ∧ P.edgeData = D q}
  let hself : Pack q₀ := ⟨⟨CompatibleMember.self L h hm, Iso.refl M₀⟩,
    InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩, CompatibleVia.refl L, x₀, P₀, hx₀, hs₀, hP₀,
    hD₀⟩
  have hne : ∀ q, q ≠ q₀ → Nonempty (Pack q) := fun q hq ↦ by
    obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6⟩ := hex q hq
    exact ⟨⟨⟨N, f⟩, h1, h2, x, P, h3, h4, h5, h6⟩⟩
  let G : ∀ q, Pack q := fun q ↦ if hq : q = q₀ then hq ▸ hself else (hne q hq).some
  refine ⟨fun q ↦ (G q).val.fst, fun q ↦ (G q).val.snd, fun q ↦ (G q).prop.1,
    fun q ↦ (G q).prop.2.1, fun q ↦ (G q).prop.2.2, q₀, ?_⟩
  have hG : G q₀ = hself := by simp [G]
  change Nonempty ((G q₀).val.fst.datum.Iso M)
  rw [hG]
  exact ⟨Iso.refl M⟩

end Family

section Self

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

/-- DV19, §6.7, Case {w3} assembled, with its slots: the vertex `A₀` above `w₀` with `r₀(A₀) = 1`
falls into one of the leaves `T2Eq`, `T2Gt`, `T3`, `Nd2`; the listed slots `(s q, D q)` (a side
`{s q}` and the `edgeData` of the picture above `A₀`) have members `N q`; `M` fills its own slot
(`picture_mem`, `CompatibleMember.self`), `members_exist` the others, and `balance` gives the sum.
Every member of `P*(M₀)` lies in a listed slot (`picture_mem` again). -/
theorem exists_members_slots (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3) (L : M.Labelling m m) :
    ∃ (A₀ : V(M₀.graph)) (r : ℕ) (N : Fin r → CompatibleMember L M₀)
      (f : ∀ q, M₀.Iso (N q).limit) (K : Fin r → ℕ) (s : Fin r → E(T.contract {t.val}))
      (D : Fin r → Multiset (ℕ × Fin m)),
      M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u ∧ M₀.toDTMorphism.r A₀ = 1 ∧
      ¬ M₀.graph.IsDanglingVertex A₀.val ∧ M₀.graph.ndDegree A₀.val ≤ 3 ∧ (∀ q, 0 < K q) ∧
      (∀ q, (N q).datum.InPStar g M₀) ∧ (∀ q, CompatibleVia L (N q).labelling (f q)) ∧
      (∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
        (N q).tree.Inc (N q).edge.val x.val ∧ (N q).side (f q) x ∩ W4.edgesAt t u = {s q} ∧
        (N q).HasPictureVia (f q) A₀ P ∧ P.edgeData = D q) ∧
      (∃ q, Nonempty ((N q).datum.Iso M)) ∧
      ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 ∧
      ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit) (x' : V(N'.tree))
        (P' : LocalPicture M₀ A₀ m), N'.datum.InPStar g M₀ → CompatibleVia L N'.labelling f' →
        N'.tree.Inc N'.edge.val x'.val → (N'.side f' x' ∩ W4.edgesAt t u).ncard = 1 →
        N'.HasPictureVia f' A₀ P' →
        ∃ q, N'.side f' x' ∩ W4.edgesAt t u = {s q} ∧ P'.edgeData = D q := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1 := by omega
  have hgM : 2 ≤ M.graph.genus := IsFD.two_le_genus hM
  obtain ⟨A₀, hA₀, hr, hnd23⟩ := exists_r_eq_one h huv hM hg hH' hw
  have hN₀ : (CompatibleMember.self L h hm).datum.InPStar g M₀ :=
    InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩
  have hf₀ : CompatibleVia L (CompatibleMember.self L h hm).labelling (Iso.refl M₀) :=
    CompatibleVia.refl L
  -- an end `x₀` of `t` with one edge at `w₀`
  obtain ⟨x₀, hx₀, hx1⟩ : ∃ x₀ : V(T), T.Inc t.val x₀.val ∧
      ((CompatibleMember.self L h hm).side (Iso.refl M₀) x₀ ∩ W4.edgesAt t u).ncard = 1 := by
    have hu := members_side h huv hM hg hw (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀) u
      huv.inc_left
    have hadd := ncard_side_add h huv hcmM hg hw (CompatibleMember.self L h hm) hcmM
      (Iso.refl M₀) (x := u) (y := v) huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with h1 | h2
    · exact ⟨u, huv.inc_left, h1⟩
    · exact ⟨v, huv.inc_right, by omega⟩
  have hnd : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega
  obtain ⟨P₀, hP₀⟩ := exists_hasPictureVia_of_r_le_one h huv hM hg A₀ hA₀ hr.le hnd (by omega)
    (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀)
  -- the labels `ℓ e` of the edges of `H(M)` through the edges of `G₀`
  set ℓ : E(M₀.graph) → Fin m := fun e₀ ↦
    if hx : ∃ hh : E(combinatorialType M.graph), h.edgeOver e₀.val ∈ hh.val then
      L.source hx.choose else L.tree t with hℓdef
  have hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ hh : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          hh.val ∧ L.source hh = ℓ e := by
    intro e he j hj
    have hx : ∃ hh : E(combinatorialType M.graph), h.edgeOver e.val ∈ hh.val := by
      have hd : ¬ M.graph.IsDanglingEdge (h.edgeOver e.val) :=
        fun hd ↦ he.2 ((h.isDanglingEdge_edgeOver_iff hg _).mp hd)
      have hmE : h.edgeOver e.val ∈ E(M.graph.deleteDangling) := by
        rw [edgeSet_deleteDangling]; exact ⟨M.mem_edgeSet_graph' _, hd⟩
      exact ⟨⟨_, chain_mem_edgeSet_combinatorialType M.connected_graph hgM hmE⟩,
        mem_chain_self hmE⟩
    have : h.edgeOver e.val = ⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ := by
      obtain ⟨⟨s', q⟩, hs'⟩ := e
      dsimp only at hj ⊢
      subst hj
      rfl
    refine ⟨hx.choose, this ▸ hx.choose_spec, ?_⟩
    simp only [hℓdef, hx, ↓reduceDIte]
  have hpos : ∀ e : E(M₀.graph), 0 < M₀.edgeIndex e := fun e ↦ M₀.edgeIndex_pos e
  rcases hnd23 with h2 | h3
  · -- Case {w3-r1-nd2}
    have hE2 : (M₀.graph.ndEdges A₀.val).ncard = 2 := by rw [← ndDegree_eq_ncard_ndEdges, h2]
    obtain ⟨a, b, hab, hEab⟩ := Set.ncard_eq_two.mp hE2
    have key : ∀ e e' : M₀.graph.ndEdges A₀.val, e ≠ e' →
        M₀.edgeIndex e.val ≤ M₀.edgeIndex e'.val →
        ∃ (A₀' : V(M₀.graph)) (r : ℕ) (N : Fin r → CompatibleMember L M₀)
          (f : ∀ q, M₀.Iso (N q).limit) (K : Fin r → ℕ) (s : Fin r → E(T.contract {t.val}))
          (D : Fin r → Multiset (ℕ × Fin m)),
          M₀.toDTMorphism.vertexMap A₀' = contractVertex {t.val} u ∧ M₀.toDTMorphism.r A₀' = 1 ∧
          ¬ M₀.graph.IsDanglingVertex A₀'.val ∧ M₀.graph.ndDegree A₀'.val ≤ 3 ∧ (∀ q, 0 < K q) ∧
          (∀ q, (N q).datum.InPStar g M₀) ∧ (∀ q, CompatibleVia L (N q).labelling (f q)) ∧
          (∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀' m),
            (N q).tree.Inc (N q).edge.val x.val ∧ (N q).side (f q) x ∩ W4.edgesAt t u = {s q} ∧
            (N q).HasPictureVia (f q) A₀' P ∧ P.edgeData = D q) ∧
          (∃ q, Nonempty ((N q).datum.Iso M)) ∧
          ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 ∧
          ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit) (x' : V(N'.tree))
            (P' : LocalPicture M₀ A₀' m), N'.datum.InPStar g M₀ →
            CompatibleVia L N'.labelling f' → N'.tree.Inc N'.edge.val x'.val →
            (N'.side f' x' ∩ W4.edgesAt t u).ncard = 1 → N'.HasPictureVia f' A₀' P' →
            ∃ q, N'.side f' x' ∩ W4.edgesAt t u = {s q} ∧ P'.edgeData = D q := by
      intro e e' hee hle
      let s : Fin 2 → E(T.contract {t.val}) := ![M₀.toDTMorphism.edgeMap e,
        M₀.toDTMorphism.edgeMap e']
      let D : Fin 2 → Multiset (ℕ × Fin m) := ![{(M₀.edgeIndex e.val + 1, ℓ e.val)},
        {(M₀.edgeIndex e.val, ℓ e.val)}]
      have hex : ∀ q : Fin 2, ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
          (x : V(N.tree)) (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧
            CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
            N.side f x ∩ W4.edgesAt t u = {s q} ∧ N.HasPictureVia f A₀ P ∧
            P.edgeData = D q := fun q ↦
        Nd2.members_exist h huv hM hg hH hw A₀ hA₀ hr h2 L ℓ hℓ e e' hee hle (s q) (D q)
          (by fin_cases q; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩])
      have hfin : ∃ q₀ : Fin 2,
          (CompatibleMember.self L h hm).side (Iso.refl M₀) x₀ ∩ W4.edgesAt t u = {s q₀} ∧
            P₀.edgeData = D q₀ := by
        rcases Nd2.picture_mem h huv hM hg hw A₀ hA₀ hr h2 ℓ hℓ e e' hee hle
            (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀) hf₀ x₀ hx₀ hx1 hP₀ with
          ⟨hs, hD⟩ | ⟨hs, hD⟩
        · exact ⟨0, hs, hD⟩
        · exact ⟨1, hs, hD⟩
      obtain ⟨q₀, hs, hD⟩ := hfin
      obtain ⟨N, f, hN, hf, hpic, hq⟩ := exists_members_family L h hm hM A₀ s D q₀ x₀ P₀ hx₀ hs
        hP₀ hD fun q _ ↦ hex q
      refine ⟨A₀, 2, N, f, fun _ ↦ 1, s, D, hA₀, hr, hnd, by omega, fun _ ↦ one_pos, hN, hf,
        hpic, hq, ?_, ?_⟩
      · have := Nd2.balance h huv hM hg hH hw A₀ hA₀ hr h2 ℓ hℓ e e' hee hle N hN f hf hpic
        simpa [Fin.sum_univ_two] using this
      · intro N' f' x' P' hN' hf' hx' hx1' hP'
        rcases Nd2.picture_mem h huv hM hg hw A₀ hA₀ hr h2 ℓ hℓ e e' hee hle N' hN' f' hf' x' hx'
            hx1' hP' with ⟨hs', hD'⟩ | ⟨hs', hD'⟩
        · exact ⟨0, hs', hD'⟩
        · exact ⟨1, hs', hD'⟩
    have ha : a ∈ M₀.graph.ndEdges A₀.val := by rw [hEab]; exact Set.mem_insert _ _
    have hb : b ∈ M₀.graph.ndEdges A₀.val := by rw [hEab]; exact Set.mem_insert_of_mem _ rfl
    rcases le_total (M₀.edgeIndex a) (M₀.edgeIndex b) with hle | hle
    · exact key ⟨a, ha⟩ ⟨b, hb⟩ (fun h' ↦ hab (congrArg Subtype.val h')) hle
    · exact key ⟨b, hb⟩ ⟨a, ha⟩ (fun h' ↦ hab (congrArg Subtype.val h').symm) hle
  · -- Case {w3-r1-nd3}
    obtain ⟨e₂, e₃, e₄, h23, h24, h34, hk2, hk3, ht34, hsum, hcase⟩ :=
      nd3_dichotomy h hM hg A₀ hr h3
    have he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₃ ≠ e₄ := ⟨h23, h24, h34⟩
    have p2 := hpos e₂.val
    have p3 := hpos e₃.val
    have p4 := hpos e₄.val
    rcases hcase with ⟨h2_3, h2_4⟩ | h23eq
    · have ht : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
          M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ ∧
          M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄ := ⟨h2_3, h2_4, ht34⟩
      have hmax : M₀.edgeIndex e₂.val ≤ M₀.edgeIndex e₄.val ∧
          M₀.edgeIndex e₃.val ≤ M₀.edgeIndex e₄.val := ⟨hk2, hk3⟩
      have hk4A : M₀.edgeIndex e₄.val ≤ M₀.vertexIndex A₀ := by
        have := M₀.toDTMorphism.sum_edgeIndex_le_vertexIndex
          (t := M₀.toDTMorphism.edgeMap e₄.val) (M₀.toDTMorphism.map_inc e₄.prop.1) {e₄.val}
          fun e he ↦ by rw [Finset.mem_singleton.mp he]; exact ⟨e₄.prop.1, rfl⟩
        rw [Finset.sum_singleton] at this
        exact this
      rcases (show M₀.vertexIndex A₀ = M₀.edgeIndex e₄.val ∨
          M₀.edgeIndex e₄.val < M₀.vertexIndex A₀ by omega) with hA | hA
      · -- Case {w3-r1-nd3-t2-(a=k4)}, Eq. (2)
        let s : Fin 4 → E(T.contract {t.val}) := ![M₀.toDTMorphism.edgeMap e₄,
          M₀.toDTMorphism.edgeMap e₄, M₀.toDTMorphism.edgeMap e₂, M₀.toDTMorphism.edgeMap e₃]
        let D : Fin 4 → Multiset (ℕ × Fin m) :=
          ![{(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)},
            {(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)}, {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
            {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)}]
        have hfin : ∃ q₀ : Fin 4,
            (CompatibleMember.self L h hm).side (Iso.refl M₀) x₀ ∩ W4.edgesAt t u = {s q₀} ∧
              P₀.edgeData = D q₀ := by
          rcases T2Eq.picture_mem h huv hM hg hw A₀ hA₀ hr h3 ℓ hℓ e₂ e₃ e₄ he ht hmax hA
              (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀) hf₀ x₀ hx₀ hx1 hP₀ with
            ⟨hs, hD⟩ | ⟨hs, hD⟩ | ⟨hs, hD⟩ | ⟨hs, hD⟩
          · exact ⟨0, hs, hD⟩
          · exact ⟨1, hs, hD⟩
          · exact ⟨2, hs, hD⟩
          · exact ⟨3, hs, hD⟩
        obtain ⟨q₀, hs, hD⟩ := hfin
        obtain ⟨N, f, hN, hf, hpic, hq⟩ := exists_members_family L h hm hM A₀ s D q₀ x₀ P₀ hx₀
          hs hP₀ hD fun q _ ↦ T2Eq.members_exist h huv hM hg hH hw A₀ hA₀ hr h3 L ℓ hℓ e₂ e₃
            e₄ he ht hmax hA (s q) (D q) (by
              fin_cases q
              exacts [.inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr (.inl ⟨rfl, rfl⟩)),
                .inr (.inr (.inr ⟨rfl, rfl⟩))])
        let K : Fin 4 → ℕ := ![1, M₀.edgeIndex e₄.val - 1, M₀.edgeIndex e₂.val + 1,
          M₀.edgeIndex e₃.val + 1]
        refine ⟨A₀, 4, N, f, K, s, D, hA₀, hr, hnd, by omega, fun q ↦ ?_, hN, hf, hpic, hq, ?_, ?_⟩
        · fin_cases q <;> simp [K]
          omega
        rotate_left
        · intro N' f' x' P' hN' hf' hx' hx1' hP'
          rcases T2Eq.picture_mem h huv hM hg hw A₀ hA₀ hr h3 ℓ hℓ e₂ e₃ e₄ he ht hmax hA N' hN' f'
              hf' x' hx' hx1' hP' with
            ⟨hs', hD'⟩ | ⟨hs', hD'⟩ | ⟨hs', hD'⟩ | ⟨hs', hD'⟩
          · exact ⟨0, hs', hD'⟩
          · exact ⟨1, hs', hD'⟩
          · exact ⟨2, hs', hD'⟩
          · exact ⟨3, hs', hD'⟩
        · have := T2Eq.balance h huv hM hg hH hw A₀ hA₀ hr h3 ℓ hℓ e₂ e₃ e₄ he ht N hN f hf hpic
          have hc : ((M₀.edgeIndex e₄.val - 1 : ℕ) : ℝ) = (M₀.edgeIndex e₄.val : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hK : ∀ q, ((K q : ℕ) : ℝ) = (![1, (M₀.edgeIndex e₄.val : ℝ) - 1,
              (M₀.edgeIndex e₂.val : ℝ) + 1, (M₀.edgeIndex e₃.val : ℝ) + 1] : Fin 4 → ℝ) q := by
            intro q
            fin_cases q <;> simp [K, hc]
          rw [Finset.sum_congr rfl fun q _ ↦ by rw [hK q]]
          exact this
      · -- Case {w3-r1-nd3-t2-(a>k4)}, Eq. (3)
        let s : Fin 6 → E(T.contract {t.val}) := ![M₀.toDTMorphism.edgeMap e₄,
          M₀.toDTMorphism.edgeMap e₄, M₀.toDTMorphism.edgeMap e₂, M₀.toDTMorphism.edgeMap e₂,
          M₀.toDTMorphism.edgeMap e₃, M₀.toDTMorphism.edgeMap e₃]
        let D : Fin 6 → Multiset (ℕ × Fin m) :=
          ![{(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)}, {(M₀.edgeIndex e₄.val + 1, ℓ e₄.val)},
            {(M₀.edgeIndex e₂.val - 1, ℓ e₂.val)}, {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
            {(M₀.edgeIndex e₃.val - 1, ℓ e₃.val)}, {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)}]
        have hfin : ∃ q₀ : Fin 6,
            (CompatibleMember.self L h hm).side (Iso.refl M₀) x₀ ∩ W4.edgesAt t u = {s q₀} ∧
              P₀.edgeData = D q₀ := by
          rcases T2Gt.picture_mem h huv hM hg hw A₀ hA₀ hr h3 ℓ hℓ e₂ e₃ e₄ he ht hmax hA
              (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀) hf₀ x₀ hx₀ hx1 hP₀ with
            ⟨hs, hD⟩ | ⟨hs, hD⟩ | ⟨hs, hD⟩ | ⟨hs, hD⟩ | ⟨hs, hD⟩ | ⟨hs, hD⟩
          · exact ⟨0, hs, hD⟩
          · exact ⟨1, hs, hD⟩
          · exact ⟨2, hs, hD⟩
          · exact ⟨3, hs, hD⟩
          · exact ⟨4, hs, hD⟩
          · exact ⟨5, hs, hD⟩
        obtain ⟨q₀, hs, hD⟩ := hfin
        obtain ⟨N, f, hN, hf, hpic, hq⟩ := exists_members_family L h hm hM A₀ s D q₀ x₀ P₀ hx₀
          hs hP₀ hD fun q _ ↦ T2Gt.members_exist h huv hM hg hH hw A₀ hA₀ hr h3 L ℓ hℓ e₂ e₃
            e₄ he ht hmax hA (s q) (D q) (by
              fin_cases q
              exacts [.inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr (.inl ⟨rfl, rfl⟩)),
                .inr (.inr (.inr (.inl ⟨rfl, rfl⟩))),
                .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))),
                .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))])
        let K : Fin 6 → ℕ := ![M₀.edgeIndex e₄.val - 1, M₀.edgeIndex e₄.val + 1,
          M₀.edgeIndex e₂.val - 1, M₀.edgeIndex e₂.val + 1, M₀.edgeIndex e₃.val - 1,
          M₀.edgeIndex e₃.val + 1]
        refine ⟨A₀, 6, N, f, K, s, D, hA₀, hr, hnd, by omega, fun q ↦ ?_, hN, hf, hpic, hq, ?_, ?_⟩
        · fin_cases q <;> simp [K] <;> omega
        rotate_left
        · intro N' f' x' P' hN' hf' hx' hx1' hP'
          rcases T2Gt.picture_mem h huv hM hg hw A₀ hA₀ hr h3 ℓ hℓ e₂ e₃ e₄ he ht hmax hA N' hN' f'
              hf' x' hx' hx1' hP' with
            ⟨hs', hD'⟩ | ⟨hs', hD'⟩ | ⟨hs', hD'⟩ | ⟨hs', hD'⟩ | ⟨hs', hD'⟩ | ⟨hs', hD'⟩
          · exact ⟨0, hs', hD'⟩
          · exact ⟨1, hs', hD'⟩
          · exact ⟨2, hs', hD'⟩
          · exact ⟨3, hs', hD'⟩
          · exact ⟨4, hs', hD'⟩
          · exact ⟨5, hs', hD'⟩
        · have := T2Gt.balance h huv hM hg hH hw A₀ hA₀ hr h3 ℓ hℓ e₂ e₃ e₄ he ht N hN f hf hpic
          have hc4 : ((M₀.edgeIndex e₄.val - 1 : ℕ) : ℝ) = (M₀.edgeIndex e₄.val : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hc2 : ((M₀.edgeIndex e₂.val - 1 : ℕ) : ℝ) = (M₀.edgeIndex e₂.val : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hc3 : ((M₀.edgeIndex e₃.val - 1 : ℕ) : ℝ) = (M₀.edgeIndex e₃.val : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hK : ∀ q, ((K q : ℕ) : ℝ) = (![(M₀.edgeIndex e₄.val : ℝ) - 1,
              (M₀.edgeIndex e₄.val : ℝ) + 1, (M₀.edgeIndex e₂.val : ℝ) - 1,
              (M₀.edgeIndex e₂.val : ℝ) + 1, (M₀.edgeIndex e₃.val : ℝ) - 1,
              (M₀.edgeIndex e₃.val : ℝ) + 1] : Fin 6 → ℝ) q := by
            intro q
            fin_cases q <;> simp [K, hc4, hc2, hc3]
          rw [Finset.sum_congr rfl fun q _ ↦ by rw [hK q]]
          exact this
    · -- Case {w3-r1-nd3-t3}, Eq. (4)
      have ht : M₀.toDTMorphism.edgeMap e₂ = M₀.toDTMorphism.edgeMap e₃ ∧
          M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄ := ⟨h23eq, ht34⟩
      let s : Fin 2 → E(T.contract {t.val}) := ![M₀.toDTMorphism.edgeMap e₃,
        M₀.toDTMorphism.edgeMap e₄]
      let D : Fin 2 → Multiset (ℕ × Fin m) := ![{(M₀.edgeIndex e₄.val, ℓ e₄.val)},
        {(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)}]
      have hfin : ∃ q₀ : Fin 2,
          (CompatibleMember.self L h hm).side (Iso.refl M₀) x₀ ∩ W4.edgesAt t u = {s q₀} ∧
            P₀.edgeData = D q₀ := by
        rcases T3.picture_mem h huv hM hg hw A₀ hA₀ hr h3 ℓ hℓ e₂ e₃ e₄ he ht
            (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀) hf₀ x₀ hx₀ hx1 hP₀ with
          ⟨hs, hD⟩ | ⟨hs, hD⟩
        · exact ⟨0, hs, hD⟩
        · exact ⟨1, hs, hD⟩
      obtain ⟨q₀, hs, hD⟩ := hfin
      obtain ⟨N, f, hN, hf, hpic, hq⟩ := exists_members_family L h hm hM A₀ s D q₀ x₀ P₀ hx₀ hs
        hP₀ hD fun q _ ↦ T3.members_exist h huv hM hg hH hw A₀ hA₀ hr h3 L ℓ hℓ e₂ e₃ e₄ he ht
          (s q) (D q) (by fin_cases q; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩])
      refine ⟨A₀, 2, N, f, fun _ ↦ 1, s, D, hA₀, hr, hnd, by omega, fun _ ↦ one_pos, hN, hf,
        hpic, hq, ?_, ?_⟩
      · have := T3.balance h huv hM hg hH hw A₀ hA₀ hr h3 ℓ hℓ e₂ e₃ e₄ he ht N hN f hf hpic
        simpa [Fin.sum_univ_two] using this
      · intro N' f' x' P' hN' hf' hx' hx1' hP'
        rcases T3.picture_mem h huv hM hg hw A₀ hA₀ hr h3 ℓ hℓ e₂ e₃ e₄ he ht N' hN' f' hf' x' hx'
            hx1' hP' with ⟨hs', hD'⟩ | ⟨hs', hD'⟩
        · exact ⟨0, hs', hD'⟩
        · exact ⟨1, hs', hD'⟩

/-- DV19, §6.7, Case {w3}: Lemma 83 in the form `balancing_self` when `val w₀ = 3`. -/
theorem exists_members_self (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3) (L : M.Labelling m m) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (K : Fin r → ℕ),
      (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧ (∃ q, Nonempty ((N q).datum.Iso M)) ∧
      ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 := by
  obtain ⟨-, r, N, -, K, -, -, -, -, -, -, hK, hN, -, -, hq, hsum, -⟩ :=
    exists_members_slots h huv hM hg hH hw L
  exact ⟨r, N, K, hK, hN, hq, hsum⟩

end Self

end W3

end GluingDatum

end DV19
