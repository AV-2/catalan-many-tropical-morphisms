/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.AuxR0
public import DV19.Constructions.W4Members

/-!
# Case {w4}: `val w₀ = 4`

DV19, §6.7, Case {w4} (L2951–3133). If `val w₀ = 4` then `ch w₀ = 0` (Eq. (C)), so every vertex
`A₀` above `w₀` has `r₀(A₀) = 0`, and the cases {aux-r0-nd2} and {aux-r0-nd3} settle everything.
The members of `P*(M₀)` are `M^(1)`, `M^(2)`, `M^(3)`, given by the three trees
`T_{2,3}`, `T_{2,4}`, `T_{2,5}`, the `2 + 2` splits of the four edges at `w₀`.

* (C) `members_complete`: each end of the contracted edge of a member gets two of the four
  edges at `w₀`; `members_unique` (two members with the same split are isomorphic) is in
  Constructions/MembersUnique, whose proof needs Constructions/W4Force.
* (E) `members_exist`: each `2 + 2` split comes from a member.
* {w4-r0-nd2} and {w4-r0-nd3}, Eqs. (w4-nd2) and (w4-nd3): over the three members, the
  contributions of a vertex `A₀` add up to `∑_{e ∈ Neigh_nd(A₀)} c(e) / |e|`.
* (B) `balance`, Eq. (1): `c^(1) + c^(2) + c^(3) = 0`, with `K = (1, 1, 1)`.

In each statement the split `{s₀, s_q} ∪ {the other two}` of member `q` is read through its
isomorphism `f_q` of limits (`DV19.GluingDatum.CompatibleMember.side`); `s₀` plays the paper's
edge `2`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

namespace W4

/-- The edges of `T₀` at `w₀ = [u]`. -/
def edgesAt (t : E(T)) (u : V(T)) : Set E(T.contract {t.val}) :=
  {s | (T.contract {t.val}).Inc s.val (contractVertex {t.val} u).val}

omit [Fintype E(T)] in
/-- DV19, §6.7, Case {w4}, the last step of Eq. (1) (L3128–3132):
`∑_{A₀} ∑_{j=2}^{5} σ₀(J_{A₀}, j) = 0`. Summed over the vertices `A₀` above `w₀` and their
non-dangling edges `e`, the terms `c(ℓ e)/|e|`, with `c` the row of `adj A_M` of `t` and `ℓ e`
the label of the edge of `H(M)` through `e`, give `∑_{s at w₀} σ(φ⁻¹(s), s)`, and each of these
vanishes by Lemma 84 (`s ≠ t`). -/
theorem sum_ndEdges_eq_zero (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e : E(M₀.graph), ¬ M₀.graph.IsDanglingEdge e.val →
      ∃ hh : E(combinatorialType M.graph), h.edgeOver e.val ∈ hh.val ∧ L.source hh = ℓ e) :
    ∑ᶠ (A₀ : V(M₀.graph)) (_ : A₀ ∈ {A₀ : V(M₀.graph) |
        M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u}),
      ∑ᶠ e ∈ M₀.graph.ndEdges A₀.val, L.matrix.adjugate (L.tree t) (ℓ e) / M₀.edgeIndex e =
      0 := by
  classical
  set c := L.matrix.adjugate (L.tree t)
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite E(T) := M.finite_edgeSet.to_subtype
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : (T.contract {t.val}).Loopless := M₀.isTree.loopless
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
  have h1 : ∀ A₀ : V(M₀.graph), ∑ᶠ e ∈ M₀.graph.ndEdges A₀.val, c (ℓ e) / M₀.edgeIndex e =
      ∑ᶠ e ∈ I A₀, F (ι e) := fun A₀ ↦ by
    refine finsum_congr fun e ↦ ?_
    rw [finsum_eq_if, finsum_eq_if]
    by_cases hd : M₀.graph.IsDanglingEdge e.val
    · have : e ∉ M₀.graph.ndEdges A₀.val := fun he ↦ he.2 hd
      simp only [this, ↓reduceIte, hB e hd]
      split_ifs <;> rfl
    · by_cases hi : M₀.graph.Inc e.val A₀.val
      · have : e ∈ M₀.graph.ndEdges A₀.val := ⟨hi, hd⟩
        simp only [this, show e ∈ I A₀ from hi, ↓reduceIte, hA e hd]
      · have : e ∉ M₀.graph.ndEdges A₀.val := fun he ↦ hi he.1
        simp only [this, show e ∉ I A₀ from hi, ↓reduceIte]
  rw [finsum_mem_congr rfl fun A₀ _ ↦ h1 A₀]
  -- step 2: an edge at a vertex above `w₀` has exactly one end above `w₀`, so the sum is over the
  -- edges above the edges `s` at `w₀`
  have hdisjW : W.PairwiseDisjoint I := by
    intro A₁ hA₁ A₂ hA₂ hne
    refine Set.disjoint_left.mpr fun e he1 he2 ↦ hne ?_
    obtain ⟨w, hw⟩ := he1
    rcases he2.eq_or_eq_of_isLink hw with h2 | h2
    · exact Subtype.ext h2.symm
    · exfalso
      have hl := M₀.toDTMorphism.map_isLink (e := e) (x := A₁) (y := ⟨w, hw.right_mem⟩) hw
      have hw₂ : M₀.toDTMorphism.vertexMap ⟨w, hw.right_mem⟩ = M₀.toDTMorphism.vertexMap A₂ :=
        congrArg _ (Subtype.ext h2.symm)
      have hA₁' : M₀.toDTMorphism.vertexMap A₁ = contractVertex {t.val} u := hA₁
      have hA₂' : M₀.toDTMorphism.vertexMap A₂ = contractVertex {t.val} u := hA₂
      rw [hA₁', hw₂, hA₂'] at hl
      exact hl.ne rfl
  have hdisjP : (edgesAt t u).PairwiseDisjoint P := fun s₁ _ s₂ _ hne ↦
    Set.disjoint_left.mpr fun e h1 h2 ↦
      hne ((show M₀.toDTMorphism.edgeMap e = s₁ from h1).symm.trans h2)
  have hU : ⋃ A₀ ∈ W, I A₀ = ⋃ s ∈ edgesAt t u, P s := by
    ext e
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨A₀, hA₀, he⟩
      refine ⟨M₀.toDTMorphism.edgeMap e, ?_, rfl⟩
      have := M₀.toDTMorphism.map_inc he
      have hA₀' : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u := hA₀
      rw [hA₀'] at this
      exact this
    · rintro ⟨s, hs, hes⟩
      have hes' : M₀.toDTMorphism.edgeMap e = s := hes
      obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet e.prop
      have hl := M₀.toDTMorphism.map_isLink (e := e) (x := ⟨a, hab.left_mem⟩)
        (y := ⟨b, hab.right_mem⟩) hab
      rw [hes'] at hl
      have hs' : (T.contract {t.val}).Inc s.val (contractVertex {t.val} u).val := hs
      rcases hs'.eq_or_eq_of_isLink hl with h' | h'
      · exact ⟨⟨a, hab.left_mem⟩, Subtype.ext h'.symm, hab.inc_left⟩
      · exact ⟨⟨b, hab.right_mem⟩, Subtype.ext h'.symm, hab.inc_right⟩
  rw [← finsum_mem_biUnion hdisjW (Set.toFinite _) fun _ _ ↦ Set.toFinite _, hU,
    finsum_mem_biUnion hdisjP (Set.toFinite _) fun _ _ ↦ Set.toFinite _]
  -- step 3: above each `s ≠ t` at `w₀` the sum is `σ(φ⁻¹(s), s) = 0` (Lemma 84)
  refine finsum_eq_zero_of_forall_eq_zero fun s ↦ ?_
  rw [finsum_eq_if]
  split_ifs with hs
  swap
  · rfl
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

omit [T.Loopless] [Fintype E(T)] in
/-- DV19, §6.7, Case {w4}. If `val w₀ = 4`, then in every member of `P*(M₀)` each end of the
contracted edge gets exactly two of the four edges at `w₀`, read through any isomorphism `f` of
limits: the member is change-minimal, so `|S|, |S'| ≤ 2`, and `|S| + |S'| = 4`. -/
theorem members_complete
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    {L : M.Labelling m m} (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (x : V(N.tree)) (hx : N.tree.Inc N.edge.val x.val) :
    (N.side f x ∩ edgesAt t u).ncard = 2 := by
  -- The member is change-minimal, so its tree has valencies at most 3. `f` sends `w₀` (valency 4)
  -- to the contracted vertex `[x] = [y]`, and each of `x`, `y` gets at most two of the four edges
  -- at `w₀`.
  classical
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  obtain ⟨y, hxy⟩ : ∃ y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨y, hy⟩ := hx
    exact ⟨⟨y, hy.right_mem⟩, hy⟩
  have hle3 : ∀ z : V(N.tree), N.tree.degree z.val ≤ 3 := fun z ↦ by
    have h1 := hN.1.2.2.1 z
    unfold DTMorphism.IsChangeMinimalAt at h1
    have h2 : 0 ≤ N.datum.toDTMorphism.change z :=
      finsum_nonneg fun A ↦ finsum_nonneg fun _ ↦ N.datum.toDTMorphism.r_nonneg A
    omega
  -- `f` sends `w₀` to the contracted vertex.
  have hfw : f.tree.vertexEquiv (contractVertex {t.val} u) = contractVertex {N.edge.val} x := by
    have hdeg : (N.tree.contract {N.edge.val}).degree
        (f.tree.vertexEquiv (contractVertex {t.val} u)).val = 4 := by
      rw [f.tree.degree_vertexEquiv]; exact hw
    obtain ⟨z, hz, hzw⟩ := (f.tree.vertexEquiv (contractVertex {t.val} u)).prop
    by_contra hne
    have hzx : z ≠ x.val := by
      rintro rfl
      exact hne (Subtype.ext hzw.symm)
    have hzy : z ≠ y.val := by
      rintro rfl
      exact hne (Subtype.ext (hzw.symm.trans (mk_eq_mk_of_isLink rfl hxy).symm))
    rw [← hzw, degree_contract_singleton_of_ne hxy hzx hzy] at hdeg
    have h3 : N.tree.degree z ≤ 3 := hle3 ⟨z, hz⟩
    omega
  -- Every edge at `w₀` goes to `x` or to `y`.
  have hside : ∀ s ∈ edgesAt t u, s ∈ N.side f x ∨ s ∈ N.side f y := by
    intro s hs
    have h1 : (N.tree.contract {N.edge.val}).Inc (f.tree.edgeEquiv s).val
        (contractVertex {N.edge.val} x).val := by
      rw [← hfw]; exact (f.tree.map_inc_iff s _).mpr hs
    obtain ⟨Y, hl⟩ := h1
    obtain ⟨⟨a, b, hab, ha, -⟩, -⟩ := contract_isLink.mp hl
    rcases (mk_eq_mk_iff_of_isLink hxy).mp ha with rfl | rfl
    · exact .inl hab.inc_left
    · exact .inr hab.inc_left
  -- Each end gets at most two of them: they are edges of the tree at that end, other than `t'`.
  have hle2 : ∀ z : V(N.tree), N.tree.Inc N.edge.val z.val →
      (N.side f z ∩ edgesAt t u).ncard ≤ 2 := by
    intro z hz
    have hmaps : Set.MapsTo (fun s ↦ (ofContractEdge (f.tree.edgeEquiv s)).val)
        (N.side f z ∩ edgesAt t u) (N.tree.incidenceSet z.val \ {N.edge.val}) := fun s hs ↦
      ⟨hs.1, (f.tree.edgeEquiv s).prop.2⟩
    have hinj : Set.InjOn (fun s ↦ (ofContractEdge (f.tree.edgeEquiv s)).val)
        (N.side f z ∩ edgesAt t u) := fun s _ s' _ hss' ↦
      f.tree.edgeEquiv.injective (Subtype.ext hss')
    have hle := Set.ncard_le_ncard_of_injOn _ hmaps hinj
      ((N.tree.finite_incidenceSet z.val).subset Set.sdiff_subset)
    rw [Set.ncard_sdiff_singleton_of_mem hz, ← incidenceCount_def,
      ← degree_eq_incidenceCount] at hle
    have := hle3 z
    omega
  -- There are four edges at `w₀`.
  have h4 : (edgesAt t u).ncard = 4 := by
    rw [← hw, degree_eq_incidenceCount, incidenceCount_def]
    have : Subtype.val '' edgesAt t u =
        (T.contract {t.val}).incidenceSet (contractVertex {t.val} u).val := by
      ext e
      exact ⟨fun ⟨e', he', hee'⟩ ↦ hee' ▸ he', fun he ↦ ⟨⟨e, he.edge_mem⟩, he, rfl⟩⟩
    rw [← this, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hunion : edgesAt t u ⊆ (N.side f x ∩ edgesAt t u) ∪ (N.side f y ∩ edgesAt t u) :=
    fun s hs ↦ (hside s hs).imp (⟨·, hs⟩) (⟨·, hs⟩)
  have hc := (Set.ncard_le_ncard hunion).trans (Set.ncard_union_le _ _)
  have hx2 := hle2 x hx
  have hy2 := hle2 y hxy.inc_right
  omega

/-- DV19, §6.7, Case {w4-r0-nd2}, Eq. (w4-nd2) (L2966–3044). Let `A₀` above `w₀` have
`nd(A₀) = 2`, and let `ℓ e` be the label of the edge of `H(M)` containing the edge of `G` that
`e ∈ Neigh_nd(A₀)` comes from. For the three members `N q`, `q = 1, 2, 3`, whose splits put `s₀`
and `s q` at one end, with pictures `P q` above `A₀`,
`∑_q contribution(P q) = ∑_{e ∈ Neigh_nd(A₀)} c(ℓ e) / |e|`. -/
theorem sum_contribution_nd2 (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hnd : M₀.graph.ndDegree A₀.val = 2) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (s₀ : E(T.contract {t.val})) (hs₀ : s₀ ∈ edgesAt t u) (s : Fin 3 → E(T.contract {t.val}))
    (hs : Function.Injective s) (hs' : ∀ q, s q ∈ edgesAt t u ∧ s q ≠ s₀)
    (N : Fin 3 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hside : ∀ q, ∃ x : V((N q).tree), (N q).tree.Inc (N q).edge.val x.val ∧
      (N q).side (f q) x ∩ edgesAt t u = {s₀, s q})
    (P : Fin 3 → LocalPicture M₀ A₀ m) (hP : ∀ q, (N q).HasPictureVia (f q) A₀ (P q))
    (c : Fin m → ℝ) :
    ∑ q, (P q).contribution c = ∑ᶠ e ∈ M₀.graph.ndEdges A₀.val, c (ℓ e) / M₀.edgeIndex e := by
  -- `ch w₀ = 0` (Eq. (C)), so `r₀(A₀) = 0`, and {aux-r0-nd2} applies to each member: its picture
  -- has no edge exactly when the two directions `a, b` of `Neigh_nd(A₀)` are on one side, which
  -- happens for exactly one of the three splits; otherwise it is one edge of size `|A₀|` and
  -- label `ℓ`.
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hC := h.change_add_degree huv hg hcmM
  rw [hw] at hC
  have hr : M₀.toDTMorphism.r A₀ = 0 := by
    have h1 := M₀.toDTMorphism.r_le_change A₀
    have h2 := M₀.toDTMorphism.r_nonneg A₀
    rw [hA₀] at h1
    push_cast at hC
    omega
  have aux := fun q ↦ IsLimit.aux_r0_nd2 h huv hM hg A₀ hA₀ hr hnd (N q) (hN q) (f q) (hf q) (hP q)
  -- the two non-dangling edges at `A₀`, of size `|A₀|`, with distinct directions at `w₀`
  obtain ⟨eα, eβ, hαβ, hE⟩ := Set.ncard_eq_two.mp (show (M₀.graph.ndEdges A₀.val).ncard = 2 by
    rw [← ndDegree_eq_ncard_ndEdges, hnd])
  have hαmem : eα ∈ M₀.graph.ndEdges A₀.val := hE ▸ Set.mem_insert _ _
  have hβmem : eβ ∈ M₀.graph.ndEdges A₀.val := hE ▸ Set.mem_insert_of_mem _ rfl
  have hinjA := IsLimit.injOn_ndEdges_of_r_eq_zero h hM hg hH A₀ hr
  set a := M₀.toDTMorphism.edgeMap eα
  set b := M₀.toDTMorphism.edgeMap eβ
  have hab : a ≠ b := fun h' ↦ hαβ (hinjA hαmem hβmem h')
  have hat : ∀ e ∈ M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap e ∈ edgesAt t u :=
    fun e he ↦ by
      have := M₀.toDTMorphism.map_inc he.1
      rw [hA₀] at this
      exact this
  have hsize : ∀ e ∈ M₀.graph.ndEdges A₀.val, M₀.edgeIndex e = M₀.vertexIndex A₀ :=
    M₀.toDTMorphism.edgeIndex_eq_vertexIndex_of_r_eq_zero hr hnd fun e _ hd ↦ hdngM₀.2 e hd
  -- the edges at `w₀` are `s₀` and the `s q`
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have h4 : (edgesAt t u).ncard = 4 := by
    rw [← hw, degree_eq_incidenceCount, incidenceCount_def]
    have : Subtype.val '' edgesAt t u =
        (T.contract {t.val}).incidenceSet (contractVertex {t.val} u).val := by
      ext e
      constructor
      · rintro ⟨e', he', rfl⟩
        exact he'
      · intro he
        exact ⟨⟨e, he.edge_mem⟩, he, rfl⟩
    rw [← this, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hcover : ∀ z ∈ edgesAt t u, z = s₀ ∨ ∃ q, z = s q := by
    have hsub : insert s₀ (Set.range s) ⊆ edgesAt t u := by
      rintro z (rfl | ⟨q, rfl⟩)
      · exact hs₀
      · exact (hs' q).1
    have hcard : (insert s₀ (Set.range s)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by rintro ⟨q, hq⟩; exact (hs' q).2 hq) (Set.toFinite _),
        Set.ncard_range_of_injective hs]
      simp
    have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    intro z hz
    rw [← heq] at hz
    rcases hz with rfl | ⟨q, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨q, rfl⟩
  -- (1) the picture of member `q` has no edge iff `a, b` are on one side of the split `{s₀, s q}`
  have hsame : ∀ q, (P q).length = 0 ↔ (a ∈ ({s₀, s q} : Set _) ↔ b ∈ ({s₀, s q} : Set _)) := by
    intro q
    obtain ⟨x, hx, hxs⟩ := hside q
    obtain ⟨y', hy'⟩ := hx
    set y : V((N q).tree) := ⟨y', hy'.right_mem⟩
    have hxy : (N q).tree.IsLink (N q).edge.val x.val y.val := hy'
    have hsideX : ∀ z ∈ edgesAt t u, z ∈ (N q).side (f q) x ↔ z ∈ ({s₀, s q} : Set _) :=
      fun z hz ↦ by rw [← hxs]; exact ⟨fun h' ↦ ⟨h', hz⟩, fun h' ↦ h'.1⟩
    have hsideY : ∀ z ∈ edgesAt t u, z ∈ (N q).side (f q) y ↔ z ∉ ({s₀, s q} : Set _) :=
      fun z hz ↦ by
        rw [(N q).mem_side_iff_not_mem_side h huv hg hcmM (hN q).1.2.2.1 (f q) hxy hz,
          hsideX z hz]
    rw [(aux q).2.1]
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
      by_cases ha : a ∈ ({s₀, s q} : Set _)
      · refine ⟨x, hxy.inc_left, fun e he ↦ ?_⟩
        rw [hE] at he
        rcases he with rfl | rfl
        · exact (hsideX _ (hat _ hαmem)).mpr ha
        · exact (hsideX _ (hat _ hβmem)).mpr (hiff.mp ha)
      · refine ⟨y, hxy.inc_right, fun e he ↦ ?_⟩
        rw [hE] at he
        rcases he with rfl | rfl
        · exact (hsideY _ (hat _ hαmem)).mpr ha
        · exact (hsideY _ (hat _ hβmem)).mpr (fun hb ↦ ha (hiff.mpr hb))
  -- (2) the contribution of member `q`
  have hlab : ∀ q (i : Fin (P q).length), (P q).edgeLabel i = ℓ eα ∧ (P q).edgeLabel i = ℓ eβ := by
    intro q i
    have key : ∀ e ∈ M₀.graph.ndEdges A₀.val, (P q).edgeLabel i = ℓ e := fun e he ↦ by
      obtain ⟨j, hj⟩ := Quotient.exists_rep e.val.2
      obtain ⟨h₁, hm₁, hl₁⟩ := (aux q).2.2.2.2 i e he j hj
      obtain ⟨h₂, hm₂, hl₂⟩ := hℓ e he j hj
      rw [← hl₁, ← hl₂,
        Subtype.ext ((val_eq_chain_of_mem hm₁).trans (val_eq_chain_of_mem hm₂).symm)]
    exact ⟨key eα hαmem, key eβ hβmem⟩
  have hcontrib : ∀ q, (P q).contribution c =
      if (a ∈ ({s₀, s q} : Set _) ↔ b ∈ ({s₀, s q} : Set _)) then 0
        else c (ℓ eα) / M₀.vertexIndex A₀ := by
    intro q
    split_ifs with hq
    · exact LocalPicture.contribution_of_length_eq_zero _ ((hsame q).mpr hq) c
    · have hl1 : (P q).length = 1 := by
        have := (aux q).1
        have := mt (hsame q).mp hq
        omega
      unfold LocalPicture.contribution
      have hi : ∀ i : Fin (P q).length, c ((P q).edgeLabel i) / ((P q).edgeSize i : ℝ) =
          c (ℓ eα) / M₀.vertexIndex A₀ := fun i ↦ by
        rw [(hlab q i).1, (aux q).2.2.2.1 i]
      rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, hl1, one_smul]
  -- (3) `ℓ eα = ℓ eβ`, and the right-hand side
  have hℓαβ : ℓ eα = ℓ eβ ∨ ∀ q, (a ∈ ({s₀, s q} : Set _) ↔ b ∈ ({s₀, s q} : Set _)) := by
    by_cases hall : ∀ q, (a ∈ ({s₀, s q} : Set _) ↔ b ∈ ({s₀, s q} : Set _))
    · exact .inr hall
    · obtain ⟨q, hq⟩ := not_forall.mp hall
      have hl1 : (P q).length ≠ 0 := fun h0 ↦ by
        rw [hsame q] at h0
        exact hq h0
      have i : Fin (P q).length := ⟨0, by omega⟩
      exact .inl ((hlab q i).1.symm.trans (hlab q i).2)
  rw [Finset.sum_congr rfl fun q _ ↦ hcontrib q, hE,
    finsum_mem_pair hαβ, hsize eα hαmem, hsize eβ hβmem, Fin.sum_univ_three]
  -- (4) exactly one split keeps `a, b` together
  have hns : ∀ q, s q ≠ s₀ := fun q ↦ (hs' q).2
  have hmemq : ∀ x q, s x ∈ ({s₀, s q} : Set _) ↔ x = q := fun x q ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hns, false_or, hs.eq_iff]
  have hmem₀ : ∀ q, s₀ ∈ ({s₀, s q} : Set _) := fun q ↦ Set.mem_insert _ _
  rcases hcover a (hat _ hαmem) with ha | ⟨qa, ha⟩ <;>
    rcases hcover b (hat _ hβmem) with hb | ⟨qb, hb⟩
  · exact absurd (ha.trans hb.symm) hab
  · have key : ∀ q, (s₀ ∈ ({s₀, s q} : Set _) ↔ s qb ∈ ({s₀, s q} : Set _)) ↔ q = qb :=
      fun q ↦ by rw [hmemq]; exact ⟨fun h' ↦ (h'.mp (hmem₀ q)).symm, fun h' ↦ ⟨fun _ ↦ h'.symm,
        fun _ ↦ hmem₀ q⟩⟩
    rcases hℓαβ with hℓ' | hall
    · simp only [ha, hb, key]
      rw [← hℓ']
      fin_cases qb <;> simp
    · have h0 := (key 0).mp (by simpa only [ha, hb] using hall 0)
      have h1 := (key 1).mp (by simpa only [ha, hb] using hall 1)
      exact absurd (h0.trans h1.symm) (by decide)
  · have key : ∀ q, (s qa ∈ ({s₀, s q} : Set _) ↔ s₀ ∈ ({s₀, s q} : Set _)) ↔ q = qa :=
      fun q ↦ by rw [hmemq]; exact ⟨fun h' ↦ (h'.mpr (hmem₀ q)).symm, fun h' ↦ ⟨fun _ ↦ hmem₀ q,
        fun _ ↦ h'.symm⟩⟩
    rcases hℓαβ with hℓ' | hall
    · simp only [ha, hb, key]
      rw [← hℓ']
      fin_cases qa <;> simp
    · have h0 := (key 0).mp (by simpa only [ha, hb] using hall 0)
      have h1 := (key 1).mp (by simpa only [ha, hb] using hall 1)
      exact absurd (h0.trans h1.symm) (by decide)
  · have hqab : qa ≠ qb := fun h' ↦ hab (by rw [ha, hb, h'])
    have key : ∀ q, (s qa ∈ ({s₀, s q} : Set _) ↔ s qb ∈ ({s₀, s q} : Set _)) ↔
        q ≠ qa ∧ q ≠ qb := fun q ↦ by
      rw [hmemq, hmemq]
      constructor
      · intro hiff
        refine ⟨fun hq ↦ hqab ?_, fun hq ↦ hqab ?_⟩
        · exact ((hiff.mp hq.symm).trans hq).symm
        · exact (hiff.mpr hq.symm).trans hq
      · rintro ⟨h1, h2⟩
        exact ⟨fun h' ↦ absurd h'.symm h1, fun h' ↦ absurd h'.symm h2⟩
    rcases hℓαβ with hℓ' | hall
    · simp only [ha, hb, key]
      rw [← hℓ']
      fin_cases qa <;> fin_cases qb <;> simp at hqab ⊢
    · exact absurd rfl ((key qa).mp (by simpa only [ha, hb] using hall qa)).1

/-- DV19, §6.7, Case {w4-r0-nd3}, Eq. (w4-nd3) (L3046–3126). As `sum_contribution_nd2`, for a
vertex `A₀` above `w₀` with `nd(A₀) = 3`. -/
theorem sum_contribution_nd3 (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hnd : M₀.graph.ndDegree A₀.val = 3) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (s₀ : E(T.contract {t.val})) (hs₀ : s₀ ∈ edgesAt t u) (s : Fin 3 → E(T.contract {t.val}))
    (hs : Function.Injective s) (hs' : ∀ q, s q ∈ edgesAt t u ∧ s q ≠ s₀)
    (N : Fin 3 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hside : ∀ q, ∃ x : V((N q).tree), (N q).tree.Inc (N q).edge.val x.val ∧
      (N q).side (f q) x ∩ edgesAt t u = {s₀, s q})
    (P : Fin 3 → LocalPicture M₀ A₀ m) (hP : ∀ q, (N q).HasPictureVia (f q) A₀ (P q))
    (c : Fin m → ℝ) :
    ∑ q, (P q).contribution c = ∑ᶠ e ∈ M₀.graph.ndEdges A₀.val, c (ℓ e) / M₀.edgeIndex e := by
  -- `ch w₀ = 0`, so `r₀(A₀) = 0`, and by {aux-r0-nd3} member `q` contributes `c(ℓ eα)/|eα|` for
  -- the edge `eα = eα q` alone on its side `S_q`. `S_q` is `{φ₀ eα}` and the edge at `w₀` that is
  -- not a direction of `Neigh_nd(A₀)`, so `q ↦ eα q` is injective, hence a bijection.
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hC := h.change_add_degree huv hg hcmM
  rw [hw] at hC
  have hr : M₀.toDTMorphism.r A₀ = 0 := by
    have h1 := M₀.toDTMorphism.r_le_change A₀
    have h2 := M₀.toDTMorphism.r_nonneg A₀
    rw [hA₀] at h1
    push_cast at hC
    omega
  have aux := fun q ↦ IsLimit.aux_r0_nd3 h huv hM hg A₀ hA₀ hr hnd (N q) (hN q) (f q) (hf q)
    (hP q)
  choose eα hside₁ hlen hatt₁ hatt₂ hesz hvsz₁ hvsz₂ hlab using aux
  have hinjA := IsLimit.injOn_ndEdges_of_r_eq_zero h hM hg hH A₀ hr
  set D := M₀.toDTMorphism.edgeMap '' M₀.graph.ndEdges A₀.val with hDdef
  have hat : ∀ e ∈ M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap e ∈ edgesAt t u :=
    fun e he ↦ by
      have := M₀.toDTMorphism.map_inc he.1
      rw [hA₀] at this
      exact this
  have hDsub : D ⊆ edgesAt t u := by rintro _ ⟨e, he, rfl⟩; exact hat e he
  have h3 : (M₀.graph.ndEdges A₀.val).ncard = 3 := by rw [← ndDegree_eq_ncard_ndEdges, hnd]
  have hD3 : D.ncard = 3 := by rw [hinjA.ncard_image, h3]
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have h4 : (edgesAt t u).ncard = 4 := by
    rw [← hw, degree_eq_incidenceCount, incidenceCount_def]
    have : Subtype.val '' edgesAt t u =
        (T.contract {t.val}).incidenceSet (contractVertex {t.val} u).val := by
      ext e
      constructor
      · rintro ⟨e', he', rfl⟩
        exact he'
      · intro he
        exact ⟨⟨e, he.edge_mem⟩, he, rfl⟩
    rw [← this, Set.ncard_image_of_injective _ Subtype.val_injective]
  -- a two-element subset of the edges at `w₀` meeting `D` in one element is determined by it
  have hdet : ∀ S ⊆ edgesAt t u, S.ncard = 2 → ∀ x, S ∩ D = {x} →
      S = insert x (edgesAt t u \ D) := by
    intro S hS hS2 x hx
    have hc1 : (edgesAt t u \ D).ncard = 1 := by
      rw [Set.ncard_sdiff hDsub (Set.toFinite _)]; omega
    have hsd : S \ D ⊆ edgesAt t u \ D := fun z hz ↦ ⟨hS hz.1, hz.2⟩
    have hsd1 : (S \ D).ncard = 1 := by
      have := Set.ncard_inter_add_ncard_sdiff_eq_ncard S D (Set.toFinite _)
      rw [hx, Set.ncard_singleton] at this
      omega
    have hsdeq := Set.eq_of_subset_of_ncard_le hsd (by omega) (Set.toFinite _)
    rw [← hsdeq]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_sdiff]
    constructor
    · intro hz
      by_cases hzD : z ∈ D
      · left
        have : z ∈ S ∩ D := ⟨hz, hzD⟩
        rw [hx] at this
        exact this
      · exact .inr ⟨hz, hzD⟩
    · rintro (rfl | ⟨hz, -⟩)
      · have : z ∈ S ∩ D := by rw [hx]; rfl
        exact this.1
      · exact hz
  -- the side of member `q` where `eα q` is alone is `{s₀, s q}` or its complement
  have hns : ∀ q, s q ≠ s₀ := fun q ↦ (hs' q).2
  have hS : ∀ q, ∃ S : Set E(T.contract {t.val}), (S = {s₀, s q} ∨ S = edgesAt t u \ {s₀, s q}) ∧
      S ∩ D = {M₀.toDTMorphism.edgeMap (eα q).val} := by
    intro q
    obtain ⟨z, hz, hzD⟩ := hside₁ q
    obtain ⟨x, hx, hxs⟩ := hside q
    obtain ⟨y', hy'⟩ := hx
    set y : V((N q).tree) := ⟨y', hy'.right_mem⟩
    have hxy : (N q).tree.IsLink (N q).edge.val x.val y.val := hy'
    rcases hz.eq_or_eq_of_isLink hxy with hzx | hzy
    · obtain rfl : z = x := Subtype.ext hzx
      refine ⟨_, .inl rfl, ?_⟩
      rw [← hxs, Set.inter_assoc, Set.inter_eq_right.mpr hDsub]
      exact hzD
    · obtain rfl : z = y := Subtype.ext hzy
      refine ⟨_, .inr rfl, ?_⟩
      rw [← hzD]
      ext w
      constructor
      · rintro ⟨⟨hw4, hw2⟩, hwD⟩
        refine ⟨?_, hwD⟩
        rw [(N q).mem_side_iff_not_mem_side h huv hg hcmM (hN q).1.2.2.1 (f q) hxy hw4]
        intro hwx
        exact hw2 (hxs ▸ ⟨hwx, hw4⟩)
      · rintro ⟨hwy, hwD⟩
        refine ⟨⟨hDsub hwD, fun hw2 ↦ ?_⟩, hwD⟩
        have hwx' : w ∈ (N q).side (f q) x ∩ edgesAt t u := hxs ▸ hw2
        have hwx : w ∈ (N q).side (f q) x := hwx'.1
        exact ((N q).mem_side_iff_not_mem_side h huv hg hcmM (hN q).1.2.2.1 (f q) hxy
          (hDsub hwD)).mp hwy hwx
  have hS2 : ∀ q (S : Set E(T.contract {t.val})), (S = {s₀, s q} ∨
      S = edgesAt t u \ {s₀, s q}) → S ⊆ edgesAt t u ∧ S.ncard = 2 := by
    intro q S hSq
    have hp : ({s₀, s q} : Set E(T.contract {t.val})) ⊆ edgesAt t u := by
      rintro z (rfl | rfl)
      · exact hs₀
      · exact (hs' q).1
    have hp2 : ({s₀, s q} : Set E(T.contract {t.val})).ncard = 2 :=
      Set.ncard_pair (hns q).symm
    rcases hSq with rfl | rfl
    · exact ⟨hp, hp2⟩
    · refine ⟨Set.sdiff_subset, ?_⟩
      rw [Set.ncard_sdiff hp (Set.toFinite _)]
      omega
  -- injectivity of `q ↦ eα q`
  have hinj : Function.Injective eα := by
    intro q q' hqq
    obtain ⟨S, hSq, hSD⟩ := hS q
    obtain ⟨S', hSq', hSD'⟩ := hS q'
    obtain ⟨hS4, hSc⟩ := hS2 q S hSq
    obtain ⟨hS4', hSc'⟩ := hS2 q' S' hSq'
    have hSS : S = S' := by
      rw [hdet S hS4 hSc _ hSD, hdet S' hS4' hSc' _ hSD', hqq]
    by_contra hne
    have hsne : s q ≠ s q' := fun h' ↦ hne (hs h')
    rcases hSq with hS1 | hS1 <;> rcases hSq' with hS1' | hS1' <;> rw [hS1, hS1'] at hSS
    · have : s q ∈ ({s₀, s q'} : Set _) := hSS ▸ Set.mem_insert_of_mem _ rfl
      rcases this with h'' | h''
      · exact hns q h''
      · exact hsne h''
    · have : s₀ ∈ edgesAt t u \ ({s₀, s q'} : Set _) := hSS ▸ Set.mem_insert _ _
      exact this.2 (Set.mem_insert _ _)
    · have : s₀ ∈ edgesAt t u \ ({s₀, s q} : Set _) := hSS.symm ▸ Set.mem_insert _ _
      exact this.2 (Set.mem_insert _ _)
    · have hm : s q' ∈ edgesAt t u \ ({s₀, s q} : Set _) :=
        ⟨(hs' q').1, by rintro (h'' | h''); exacts [hns q' h'', hsne h''.symm]⟩
      rw [hSS] at hm
      exact hm.2 (Set.mem_insert_of_mem _ rfl)
  have : Finite (M₀.graph.ndEdges A₀.val) := Set.toFinite _ |>.to_subtype
  have hbij : Function.Bijective eα := hinj.bijective_of_nat_card_le (by
    rw [Nat.card_coe_set_eq, h3]; simp)
  -- the contribution of member `q`
  have hcontrib : ∀ q, (P q).contribution c =
      c (ℓ (eα q).val) / M₀.edgeIndex (eα q).val := by
    intro q
    unfold LocalPicture.contribution
    have hi : ∀ i : Fin (P q).length, c ((P q).edgeLabel i) / ((P q).edgeSize i : ℝ) =
        c (ℓ (eα q).val) / M₀.edgeIndex (eα q).val := fun i ↦ by
      obtain ⟨j, hj⟩ := Quotient.exists_rep (eα q).val.val.2
      obtain ⟨h₁, hm₁, hl₁⟩ := hlab q i j hj
      obtain ⟨h₂, hm₂, hl₂⟩ := hℓ (eα q).val (eα q).prop j hj
      rw [hesz q i, ← hl₁, ← hl₂,
        Subtype.ext ((val_eq_chain_of_mem hm₁).trans (val_eq_chain_of_mem hm₂).symm)]
    rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hlen q, one_smul]
  rw [Finset.sum_congr rfl fun q _ ↦ hcontrib q, ← finsum_set_coe_eq_finsum_mem,
    ← finsum_comp eα hbij, finsum_eq_sum_of_fintype]

/-- DV19, §6.7, Case {w4}, Eq. (1), the balancing condition with `K = (1, 1, 1)`: for the three
members `N q` given by the three splits, `∑_q det A^(q) = 0`. -/
theorem balance (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    {L : M.Labelling m m} (s₀ : E(T.contract {t.val})) (hs₀ : s₀ ∈ edgesAt t u)
    (s : Fin 3 → E(T.contract {t.val})) (hs : Function.Injective s)
    (hs' : ∀ q, s q ∈ edgesAt t u ∧ s q ≠ s₀)
    (N : Fin 3 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hside : ∀ q, ∃ x : V((N q).tree), (N q).tree.Inc (N q).edge.val x.val ∧
      (N q).side (f q) x ∩ edgesAt t u = {s₀, s q}) :
    ∑ q, (N q).labelling.matrix.det = 0 := by
  -- The paper's Eq. (1): `det A^(q) = σ^(q)(J, 1) = ∑_{A₀} σ^(q)(J_{A₀}, 1)` (Lemma 84). Above
  -- each `A₀` over `w₀` the three members together give `∑_{j=2}^{5} σ₀(J_{A₀}, j)`
  -- ({w4-r0-nd2}, {w4-r0-nd3}); the other vertices give `0`, and the total vanishes.
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have := Fintype.ofFinite V(M₀.graph)
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hC := h.change_add_degree huv hg hcmM
  rw [hw] at hC
  have hch0 : M₀.toDTMorphism.change (contractVertex {t.val} u) = 0 := by
    push_cast at hC
    omega
  have hgM : 2 ≤ M.graph.genus := IsFD.two_le_genus hM
  set c := L.matrix.adjugate (L.tree t) with hc
  -- the labels `ℓ e₀` of the edges of `H(M)` through the edges of `G₀`
  set ℓ : E(M₀.graph) → Fin m := fun e₀ ↦
    if hx : ∃ hh : E(combinatorialType M.graph), h.edgeOver e₀.val ∈ hh.val then
      L.source hx.choose else L.tree t with hℓdef
  have hℓ' : ∀ e : E(M₀.graph), ¬ M₀.graph.IsDanglingEdge e.val →
      ∃ hh : E(combinatorialType M.graph), h.edgeOver e.val ∈ hh.val ∧ L.source hh = ℓ e := by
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
  have hℓA : ∀ A₀ : V(M₀.graph), ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ hh : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          hh.val ∧ L.source hh = ℓ e := by
    intro A₀ e he j hj
    obtain ⟨hh, hmem, hl⟩ := hℓ' e he.2
    refine ⟨hh, ?_, hl⟩
    have : h.edgeOver e.val = ⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ := by
      obtain ⟨⟨s', q⟩, hs'⟩ := e
      dsimp only at hj ⊢
      subst hj
      rfl
    rw [← this]
    exact hmem
  -- the member side: `det A^(q) = ∑_{A₀} σ^(q)(J_{f(A₀)}, 1)`
  have hgN : ∀ q, (N q).limit.graph.genus = (N q).datum.graph.genus :=
    fun q ↦ (N q).genus_limit hM hg (hN q) (f q)
  have hdet : ∀ q, (N q).labelling.matrix.det = ∑ᶠ A₀ : V(M₀.graph),
      (N q).labelling.sigma c ((N q).edgesAboveInto ((f q).toGraphIso.vertexEquiv A₀)) := by
    intro q
    rw [(N q).det_eq_sigma hg (hgN q), (N q).sigma_eq_finsum_edgesAboveInto]
    exact (finsum_comp_equiv (f q).toGraphIso.vertexEquiv).symm
  -- vertices not above `w₀`, or dangling, contribute `0`
  have hzero : ∀ q (A₀ : V(M₀.graph)), (M₀.graph.IsDanglingVertex A₀.val ∨
      M₀.toDTMorphism.vertexMap A₀ ≠ contractVertex {t.val} u) →
      (N q).labelling.sigma c ((N q).edgesAboveInto ((f q).toGraphIso.vertexEquiv A₀)) = 0 := by
    intro q A₀ hA
    obtain ⟨x, y, hxy⟩ : ∃ x y : V((N q).tree), (N q).tree.IsLink (N q).edge.val x.val y.val := by
      obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (N q).edge.prop
      exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
    have := (N q).sigma_edgesAboveInto_eq ((f q).toGraphIso.vertexEquiv A₀) (n := 0) Fin.elim0
      (fun i ↦ i.elim0) (fun z ↦ ?_)
      Fin.elim0 (fun i ↦ i.elim0) Fin.elim0 (fun i ↦ i.elim0) c
    · simpa using this
    · constructor
      · rintro ⟨i, -⟩
        exact i.elim0
      · rintro ⟨hz, hnd⟩
        exfalso
        obtain ⟨hA'nd, hA'map⟩ := (N q).of_mem_edgesAboveInto (hgN q) hz hnd hxy.inc_left
        rcases hA with hd | hne
        · exact hA'nd (((N q).isDanglingVertex_vertexEquiv_iff (f q) A₀).mpr hd)
        · apply hne
          rw [(N q).vertexMap_vertexEquiv, ← (N q).vertexEquiv_eq_contractVertex h huv hg hcmM
            (hN q).1.2.2.1 (f q) hxy] at hA'map
          exact (f q).tree.vertexEquiv.injective hA'map
  simp only [hdet]
  rw [Finset.sum_congr rfl fun q _ ↦ finsum_eq_sum_of_fintype _, Finset.sum_comm,
    ← finsum_eq_sum_of_fintype, ← sum_ndEdges_eq_zero (u := u) h hg ℓ hℓ']
  refine finsum_congr fun A₀ ↦ ?_
  rw [finsum_eq_if]
  by_cases hW : A₀ ∈ {A₀ : V(M₀.graph) | M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u}
  · have hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u := hW
    simp only [hW, ↓reduceIte]
    by_cases hd : M₀.graph.IsDanglingVertex A₀.val
    · -- a dangling `A₀`: no member edges and no non-dangling edges of `G₀`
      rw [Finset.sum_eq_zero fun q _ ↦ hzero q A₀ (.inl hd)]
      symm
      refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
      rw [finsum_eq_if]
      split_ifs with he
      · exfalso
        have hee : e.val ∈ E(M₀.graph.deleteDangling) := by
          rw [edgeSet_deleteDangling]; exact ⟨e.prop, he.2⟩
        exact not_isDanglingVertex_of_inc hee he.1 hd
      · rfl
    · -- Cases {w4-r0-nd2} and {w4-r0-nd3}: `r₀(A₀) = 0` since `ch w₀ = 0`
      have hr : M₀.toDTMorphism.r A₀ = 0 := by
        have h1 := M₀.toDTMorphism.r_le_change A₀
        have h2 := M₀.toDTMorphism.r_nonneg A₀
        rw [hA₀, hch0] at h1
        omega
      have hnd23 : M₀.graph.ndDegree A₀.val = 2 ∨ M₀.graph.ndDegree A₀.val = 3 := by
        have h1 := h.ndDegree_mem hM hg hH' A₀
        have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph A₀.prop hd
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
        omega
      have hP := fun q ↦ IsLimit.exists_hasPictureVia_of_r_eq_zero h huv hM hg A₀ hA₀ hr hd
        (by omega) (N q) (hN q) (f q)
      choose P hP using hP
      rw [Finset.sum_congr rfl fun q _ ↦ (hP q).sigma_eq c]
      rcases hnd23 with h2 | h3
      · exact sum_contribution_nd2 h huv hM hg hH' hw A₀ hA₀ h2 ℓ (hℓA A₀) s₀ hs₀ s hs hs' N hN f
          hf hside P hP c
      · exact sum_contribution_nd3 h huv hM hg hH' hw A₀ hA₀ h3 ℓ (hℓA A₀) s₀ hs₀ s hs hs' N hN f
          hf hside P hP c
  · simp only [hW, ↓reduceIte]
    exact Finset.sum_eq_zero fun q _ ↦ hzero q A₀ (.inr hW)

/-- DV19, §6.7, Case {w4}: the facts about a class `A₀ = [w₀, i]` above `w₀` that the {w4} member
needs (Constructions/W4Members). `r₀(A₀) = 0` since `ch w₀ = 0` (Eq. (C)); its directions lie
above distinct edges; `nd(A₀) ∈ {0, 2, 3}`; and with `nd(A₀) = 2` both directions have index
`|A₀|` (Lemma 54: `0 = 2|A₀| - k - k'`, `k, k' ≤ |A₀|`). -/
theorem class_facts (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4) (i : Fin d) :
    M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ = 0 ∧
      Set.InjOn M₀.toDTMorphism.edgeMap (M₀.graph.ndEdges
        (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))) ∧
      M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) ≠ 1 ∧
      M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) ≤ 3 ∧
      (M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 2 →
        ∀ e ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)),
          M₀.edgeIndex e =
            M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
              M₀.mem_vertexSet_graph _⟩) := by
  classical
  have hC := h.change_add_degree huv hg hM.isChangeMinimal
  rw [hw] at hC
  have hch0 : M₀.toDTMorphism.change (contractVertex {t.val} u) = 0 := by
    push_cast at hC
    omega
  set A₀ : V(M₀.graph) := ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
    M₀.mem_vertexSet_graph _⟩ with hA₀def
  have hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u := rfl
  have hr : M₀.toDTMorphism.r A₀ = 0 := by
    have h1 := M₀.toDTMorphism.r_le_change A₀
    have h2 := M₀.toDTMorphism.r_nonneg A₀
    rw [hA₀, hch0] at h1
    omega
  have hnd : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) ∈ ({0, 2, 3} : Set ℕ) :=
    h.ndDegree_mem hM hg hH A₀
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnd
  refine ⟨hr, h.injOn_ndEdges_of_r_eq_zero hM hg hH A₀ hr, by omega, by omega, fun h2 e he ↦ ?_⟩
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  obtain ⟨x, y, hxy, hxy'⟩ := Set.ncard_eq_two.mp
    (show (M₀.graph.ndEdges A₀.val).ncard = 2 by rw [← ndDegree_eq_ncard_ndEdges]; exact h2)
  have hreq := DTMorphism.r_eq_of_ndEdges_eq_pair M₀.toDTMorphism hdngM₀ hxy hxy'
  rw [hr] at hreq
  have hxm : x ∈ M₀.graph.ndEdges A₀.val := by rw [hxy']; exact Set.mem_insert _ _
  have hym : y ∈ M₀.graph.ndEdges A₀.val := by rw [hxy']; exact Set.mem_insert_of_mem _ rfl
  have hkx := M₀.toDTMorphism.edgeIndex_le_vertexIndex (A := A₀) hxm.1
  have hky := M₀.toDTMorphism.edgeIndex_le_vertexIndex (A := A₀) hym.1
  have hcx : (M₀.toDTMorphism.edgeIndex x : ℤ) = M₀.edgeIndex x := rfl
  have hcy : (M₀.toDTMorphism.edgeIndex y : ℤ) = M₀.edgeIndex y := rfl
  have hcA : (M₀.toDTMorphism.vertexIndex A₀ : ℤ) = M₀.vertexIndex A₀ := rfl
  have hkx' : M₀.edgeIndex x ≤ M₀.vertexIndex A₀ := hkx
  have hky' : M₀.edgeIndex y ≤ M₀.vertexIndex A₀ := hky
  rw [hxy'] at he
  rcases he with rfl | rfl <;> omega


section Members

/-! The E row builds the member with `CompatibleMember.regrow`, whose base tree lives on `Option`
of the vertex and edge types of `T`: it is stated for `α β : Type`, like `CompatibleMember`
itself. -/

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

/-- DV19, §6.7, Case {w4} (E, L2955 and Figures 26–27). Every `2 + 2` split of the edges at `w₀`
comes from a member of `P*(M₀)` with a labelling compatible with `L`. -/
theorem members_exist (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (L : M.Labelling m m) (S : Set E(T.contract {t.val})) (hS : S ⊆ edgesAt t u)
    (hS2 : S.ncard = 2) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ edgesAt t u = S := by
  classical
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hF := class_facts h huv hM hg hH' hw
  have hr0 : ∀ i : Fin d,
      M₀.toDTMorphism.r ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ = 0 :=
    fun i ↦ (hF i).1
  have hinj := fun i ↦ (hF i).2.1
  have hnd1 := fun i ↦ (hF i).2.2.1
  have hnd3 := fun i ↦ (hF i).2.2.2.1
  have hidx2 := fun i ↦ (hF i).2.2.2.2
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have hdang := w4DanglingEdge_of_danglingNoGlue (w := w) hdngM₀
  -- the four edges at `w₀`: `S = {a, b}`, the others `{p, q}`
  have hinc : (T.contract {t.val}).incidenceSet w = Subtype.val '' edgesAt t u := by
    ext e
    exact ⟨fun he ↦ ⟨⟨e, he.edge_mem⟩, he, rfl⟩, by rintro ⟨s, hs, rfl⟩; exact hs⟩
  have hE4 : (edgesAt t u).ncard = 4 := by
    rw [← hw, degree_eq_incidenceCount, incidenceCount_def, hinc,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  obtain ⟨a, b, hab, hSab⟩ := Set.ncard_eq_two.mp hS2
  obtain ⟨p, q, hpq, hCpq⟩ := Set.ncard_eq_two.mp (show (edgesAt t u \ S).ncard = 2 by
    rw [Set.ncard_sdiff hS (Set.toFinite _), hS2, hE4])
  have haS : a ∈ S := by rw [hSab]; exact Set.mem_insert _ _
  have hbS : b ∈ S := by rw [hSab]; exact Set.mem_insert_of_mem _ rfl
  have hpC : p ∈ edgesAt t u \ S := by rw [hCpq]; exact Set.mem_insert _ _
  have hqC : q ∈ edgesAt t u \ S := by rw [hCpq]; exact Set.mem_insert_of_mem _ rfl
  have ha : (T.contract {t.val}).Inc a.val w := hS haS
  have hb : (T.contract {t.val}).Inc b.val w := hS hbS
  have hp : (T.contract {t.val}).Inc p.val w := hpC.1
  have hq : (T.contract {t.val}).Inc q.val w := hqC.1
  have hap : a ≠ p := fun h' ↦ hpC.2 (h' ▸ haS)
  have haq : a ≠ q := fun h' ↦ hqC.2 (h' ▸ haS)
  have hbp : b ≠ p := fun h' ↦ hpC.2 (h' ▸ hbS)
  have hbq : b ≠ q := fun h' ↦ hqC.2 (h' ▸ hbS)
  have hinc4 : ∀ s : E(T.contract {t.val}), (T.contract {t.val}).Inc s.val w →
      s = a ∨ s = b ∨ s = p ∨ s = q := fun s hs ↦ by
    by_cases hsS : s ∈ S
    · rw [hSab] at hsS
      rcases hsS with rfl | rfl
      exacts [.inl rfl, .inr (.inl rfl)]
    · have : s ∈ edgesAt t u \ S := ⟨hs, hsS⟩
      rw [hCpq] at this
      rcases this with rfl | rfl
      exacts [.inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]
  set Sr : Set β := Subtype.val '' S with hSrdef
  have hmemSr : ∀ s : E(T.contract {t.val}), s.val ∈ Sr ↔ s ∈ S := fun s ↦
    Subtype.val_injective.mem_set_image
  have hSr : ∀ s : E(T.contract {t.val}), (T.contract {t.val}).Inc s.val w →
      (s.val ∈ Sr ↔ s = a ∨ s = b) := fun s _ ↦ by
    rw [hmemSr, hSab]; rfl
  have hSc : ∀ s : E(T.contract {t.val}), (T.contract {t.val}).Inc s.val w →
      (s.val ∈ Srᶜ ↔ s = p ∨ s = q) := fun s hs ↦ by
    rw [Set.mem_compl_iff, hmemSr]
    constructor
    · intro hsS
      have : s ∈ edgesAt t u \ S := ⟨hs, hsS⟩
      rwa [hCpq] at this
    · intro hpq'
      have : s ∈ edgesAt t u \ S := by rw [hCpq]; exact hpq'
      exact this.2
  -- `hK3`: the classes of the four edges inside `[w₀, i]` number `2|A| + 2`
  have hset : {s : E(T.contract {t.val}) | (T.contract {t.val}).Inc s.val w} = {a, b, p, q} :=
    Set.ext fun s ↦ ⟨fun hs ↦ by
      rcases hinc4 s hs with rfl | rfl | rfl | rfl
      exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))],
      fun hs ↦ by
      rcases hs with rfl | rfl | rfl | rfl
      exacts [ha, hb, hp, hq]⟩
  have hK3 : ∀ i : Fin d,
      (Quotient.mk (M₀.edgeRel a) '' {j | M₀.vertexRel ⟨w, hwV⟩ i j}).ncard +
      (Quotient.mk (M₀.edgeRel b) '' {j | M₀.vertexRel ⟨w, hwV⟩ i j}).ncard +
      (Quotient.mk (M₀.edgeRel p) '' {j | M₀.vertexRel ⟨w, hwV⟩ i j}).ncard +
      (Quotient.mk (M₀.edgeRel q) '' {j | M₀.vertexRel ⟨w, hwV⟩ i j}).ncard =
      2 * {j | M₀.vertexRel ⟨w, hwV⟩ i j}.ncard + 2 := fun i ↦ by
    have h4 := sum_ncard_classes_eq_of_r_eq_zero (hw := hwV) hw i (hr0 i)
    have hsum : (∑ᶠ (s : E(T.contract {t.val})) (_ : (T.contract {t.val}).Inc s.val w),
        (Quotient.mk (M₀.edgeRel s) '' {j | M₀.vertexRel ⟨w, hwV⟩ i j}).ncard) =
        ∑ᶠ s ∈ ({a, b, p, q} : Set E(T.contract {t.val})),
          (Quotient.mk (M₀.edgeRel s) '' {j | M₀.vertexRel ⟨w, hwV⟩ i j}).ncard := by
      rw [← hset]; rfl
    rw [hsum, finsum_mem_insert _ (by rintro (h' | h' | h'); exacts [hab h', hap h', haq h'])
      (Set.toFinite _), finsum_mem_insert _ (by rintro (h' | h'); exacts [hbp h', hbq h'])
      (Set.toFinite _), finsum_mem_pair hpq] at h4
    omega
  -- the new tree: `val u = val v = 3`
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hdegu : ((T.contract {t.val}).regrow w Sr).degree (some w) = 3 := by
    rw [degree_regrow_some_self hwV, hinc, Set.inter_eq_left.mpr (Set.image_mono hS),
      Set.ncard_image_of_injective _ Subtype.val_injective, hS2]
  have hdegv : ((T.contract {t.val}).regrow w Sr).degree none = 3 := by
    rw [degree_regrow_none hwV, hinc, ← Set.image_sdiff Subtype.val_injective,
      Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_sdiff hS (Set.toFinite _),
      hS2, hE4]
  have hnd3' : ∀ i : Fin d, (M₀.graph.ndEdges
      (⟨⟨w, hwV⟩, Quotient.mk _ i⟩ : Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))).ncard
      ≤ 3 := fun i ↦ by rw [← ndDegree_eq_ncard_ndEdges]; exact hnd3 i
  have hidx2' : ∀ i : Fin d, (M₀.graph.ndEdges
      (⟨⟨w, hwV⟩, Quotient.mk _ i⟩ : Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))).ncard
      = 2 → _ := fun i h2 ↦ hidx2 i (by rw [ndDegree_eq_ncard_ndEdges]; exact h2)
  have hcover := w4_hcover hdngM₀ hr0 Sr
  have hequ := w4_rh_u hdang hab hpq hap haq hbp hbq hinc4 hSr hSc ha hb hp hq hinj hnd3' hidx2'
    hK3 hdegu
  have hequv := w4_rh_v hdang hab hpq hap haq hbp hbq hinc4 hSr hSc ha hb hp hq hinj hnd3'
    hidx2' hK3 hdegv
  set R := w4RegrowSetoids hwV Sr hcover (fun i ↦ (hequ i).ge) (fun i ↦ (hequv i).ge) with hR
  have : Fintype E((T.contract {t.val}).regrow w Sr) :=
    @Fintype.ofFinite _ (finite_edgeSet_regrow (S := Sr) M₀ hwV).to_subtype
  have hgen' : (regrowDatum R).graph.genus = M₀.graph.genus :=
    genus_regrowDatum R (w4_card_quotient hdngM₀ Sr hr0)
  have hgen : (regrowDatum R).graph.genus = g := hgen'.trans (hg.trans hPM.2.1)
  have hcm : (regrowDatum R).toDTMorphism.IsChangeMinimal :=
    isChangeMinimal_regrowDatum R
      (fun y hy ↦ IsLimit.isChangeMinimalAt_of_ne h huv hM.isChangeMinimal
        fun h' ↦ hy (congrArg Subtype.val h'))
      (w4_isChangeMinimalAt_u Sr hcover _ _ hequ hdegu)
      (w4_isChangeMinimalAt_v Sr hcover _ _ hequv hdegv)
  have newE := fun i ↦ w4_newEdge hdang hab hpq hap haq hbp hbq hSr hSc ha hb hp hq hinj hnd1
    hnd3 hidx2 R (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) hgen' i
  have hdng : (regrowDatum R).toDTMorphism.DanglingNoGlue := by
    refine danglingNoGlue_regrowDatum_of_two_le R hdngM₀ hgen' (fun i h2 ↦ ?_) (fun i h2 ↦ ?_)
      (fun i h2 ↦ ?_)
    · obtain ⟨s, hs, hsS, j, hij, hnd⟩ := w4_exists_dir_of_two_le hdang hab hSr ha hb i (hinj i) h2
      exact not_isDanglingVertex_regrow_some_self R hgen' hij hs hsS hnd
    · obtain ⟨s, hs, hsS, j, hij, hnd⟩ := w4_exists_dir_of_two_le hdang hpq hSc hp hq i (hinj i) h2
      exact not_isDanglingVertex_regrow_none R hgen' hij hs hsS hnd
    · rcases newE i with ⟨hnd, -⟩ | ⟨hs, -⟩
      · exact hnd
      · exfalso
        have := Set.ncard_le_ncard (show {j | R.rt i j} ⊆ {i} from fun k hk ↦ hs k hk)
          (Set.toFinite _)
        rw [Set.ncard_singleton] at this
        omega
  have hnr := DTMorphism.IsChangeMinimal.noReturn _ (regrowDatum R).connected_graph hcm hdng
  have hnoc := forall_exists_not_mem_edgesAbove_regrow R fun i hnd ↦
    (newE i).elim (·.2) fun h' ↦ absurd h'.2 hnd
  have hHD : (Nat.card E(combinatorialType (regrowDatum R).graph) : ℤ) = 3 * g - 3 := by
    rw [card_edgeSet_combinatorialType_regrowDatum_eq R hgen' hnoc, hH]
    have h2 := hPM.2.2.2.2.2.2
    rw [hHm] at h2
    exact h2
  have hP := isPossiblyFullDim_regrowDatum hM h R hgen hcm hdng hnr hHD
  obtain ⟨hN, hf⟩ := CompatibleMember.regrow_spec L hM h hg hH R hP
  refine ⟨CompatibleMember.regrow L hM h hg hH R hP, isoRegrowLimit hwV,
    ⟨some w, some_mem_vertexSet_regrow.mpr hwV⟩, hN, hf,
    (regrow_isLink_none_some_none hwV).inc_left, ?_⟩
  ext s
  rw [Set.mem_inter_iff, side_regrow_some L hM h hg hH R hP s, hmemSr]
  exact ⟨fun h' ↦ h'.1.2, fun h' ↦ ⟨⟨hS h', h'⟩, hS h'⟩⟩

end Members

end W4

end GluingDatum

end DV19
