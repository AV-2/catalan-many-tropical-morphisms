/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W2
public import DV19.Constructions.W2Force

/-!
# Case {w2} assembled

DV19, §6.7, Case {w2} (L3576–4237): Lemma 83, in the form `balancing_self` that Lemma 78 uses,
when `val w₀ = 2`. Since `ch w₀ = 2`, either one vertex `A₀` above `w₀` has `r₀ = 2`, or two
vertices `A₀ ≠ B₀` have `r₀ = 1`. In each leaf of the case tree `M` fills its own slot
(`picture_mem` and `CompatibleMember.self`), `members_exist` the other slots, and the leaf's
`balance` gives the weighted sum of determinants.

In Case {w2-r1} the second member is chosen by its picture at `A₀`; its picture at `B₀` then
differs from that of `M` too, since the vertices with `r = 1` above `A₀` and `B₀` lie over
different ends of the contracted edge (L4230; `W2.R1.vertexMap_ne`, `W2.R1.edgeData_ne`).

For the full Lemma 83 (Constructions/MembersComplete) each branch also shows that the slots
cover `P*(M₀)`, in the form `W2.members_unique` takes: every member has, at an end of its
contracted edge, the side at `w₀` of a listed member, and its pictures above the vertices with
`r₀ ≥ 1`. The leaf's C row (`picture_mem`) puts each member into a slot, and `exists_side_eq`
picks the end; in Case {w2-r2} `A₀` is the only vertex with `r₀ ≥ 1` (`R2.r_eq_zero_of_ne`,
`R2.cover_of_slots`), and in Case {w2-r1} the picture at `B₀` follows the one at `A₀`.

## Main results

* `DV19.GluingDatum.W2.exists_members_family`: the members for a list of slots, `M` in its own.
* `DV19.GluingDatum.W2.exists_r_cases`: one vertex with `r₀ = 2` or two with `r₀ = 1`.
* `DV19.GluingDatum.W2.R2.cover_of_slots`: in Case {w2-r2}, slots that hold every picture cover
  `P*(M₀)`.
* `DV19.GluingDatum.W2.R2.nd3_members_self`, `.R2.nd2_members_self`, `.R1.members_self`: the
  three branches, with the slots.
* `DV19.GluingDatum.W2.exists_members_slots`: Case {w2} of `balancing_self`, with the slots;
  `DV19.GluingDatum.W2.exists_members_self` without them.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

section Family

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u : V(T)} {m : ℕ}

/-- The members for a list of slots `(τ q, Sig q)` of §6.7, Case {w2} (the number of edges at `w₀`
on the side of an end, `0` for `T_∅` and `1` for `T₂`, and a condition on the picture above `A₀`:
its `edgeData`, and what tells positions with equal data apart): `M` itself in its own slot `q₀`,
and a member given by `hex` in each other slot. As `W3.exists_members_family`, with the side
counted. -/
theorem W2.exists_members_family (L : M.Labelling m m) (h : M₀.IsLimit M)
    (hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1) (hM : M.IsFD g) (A₀ : V(M₀.graph))
    {n : ℕ} (τ : Fin n → ℕ) (Sig : Fin n → LocalPicture M₀ A₀ m → Prop) (q₀ : Fin n)
    (x₀ : V(T)) (P₀ : LocalPicture M₀ A₀ m) (hx₀ : T.Inc t.val x₀.val)
    (hs₀ : ((CompatibleMember.self L h hm).side (Iso.refl M₀) x₀ ∩ W4.edgesAt t u).ncard = τ q₀)
    (hP₀ : (CompatibleMember.self L h hm).HasPictureVia (Iso.refl M₀) A₀ P₀)
    (hD₀ : Sig q₀ P₀)
    (hex : ∀ q, q ≠ q₀ → ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
      (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧
        N.tree.Inc N.edge.val x.val ∧ (N.side f x ∩ W4.edgesAt t u).ncard = τ q ∧
        N.HasPictureVia f A₀ P ∧ Sig q P) :
    ∃ (N : Fin n → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      (∀ q, (N q).datum.InPStar g M₀) ∧ (∀ q, CompatibleVia L (N q).labelling (f q)) ∧
      (∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
        (N q).tree.Inc (N q).edge.val x.val ∧ ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = τ q ∧
        (N q).HasPictureVia (f q) A₀ P ∧ Sig q P) ∧
      ∃ q, Nonempty ((N q).datum.Iso M) := by
  classical
  let Pack : Fin n → Type 1 := fun q ↦ {p : (Σ N : CompatibleMember L M₀, M₀.Iso N.limit) //
    p.1.datum.InPStar g M₀ ∧ CompatibleVia L p.1.labelling p.2 ∧
      ∃ (x : V(p.1.tree)) (P : LocalPicture M₀ A₀ m), p.1.tree.Inc p.1.edge.val x.val ∧
        (p.1.side p.2 x ∩ W4.edgesAt t u).ncard = τ q ∧ p.1.HasPictureVia p.2 A₀ P ∧
          Sig q P}
  let hself : Pack q₀ := ⟨⟨CompatibleMember.self L h hm, Iso.refl M₀⟩,
    InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩, CompatibleVia.refl L, x₀, P₀, hx₀, hs₀, hP₀,
      hD₀⟩
  have hne : ∀ q, q ≠ q₀ → Nonempty (Pack q) := by
    intro q hq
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

section General

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

namespace W2

/-- DV19, §6.7, Case {w2} (L3576): `ch w₀ = 2`, so above `w₀` there is one vertex with
`r₀ = 2` (Case {w2-r2}) or two with `r₀ = 1` (Case {w2-r1}). -/
theorem exists_r_cases (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) :
    (∃ A₀ : V(M₀.graph), M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u ∧
      M₀.toDTMorphism.r A₀ = 2) ∨
    ∃ A₀ B₀ : V(M₀.graph), M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u ∧
      M₀.toDTMorphism.vertexMap B₀ = contractVertex {t.val} u ∧ A₀ ≠ B₀ ∧
      M₀.toDTMorphism.r A₀ = 1 ∧ M₀.toDTMorphism.r B₀ = 1 := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have := Fintype.ofFinite V(M₀.graph)
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hC := h.change_add_degree huv hg hcmM
  rw [hw] at hC
  have hch2 : M₀.toDTMorphism.change (contractVertex {t.val} u) = 2 := by
    push_cast at hC
    omega
  set S := Finset.univ.filter fun A : V(M₀.graph) ↦
    M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u with hS
  have hsum : ∑ A ∈ S, M₀.toDTMorphism.r A = 2 := by
    rw [← hch2]
    unfold DTMorphism.change
    rw [finsum_eq_sum_of_fintype, Finset.sum_filter]
    exact Finset.sum_congr rfl fun A _ ↦ finsum_eq_if.symm
  have hmemS : ∀ A, A ∈ S ↔ M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u := fun A ↦ by
    rw [hS, Finset.mem_filter]
    exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨Finset.mem_univ _, h'⟩⟩
  have hle : ∀ A ∈ S, M₀.toDTMorphism.r A ≤ 2 := fun A hA ↦ by
    have := M₀.toDTMorphism.r_le_change A
    rwa [(hmemS A).mp hA, hch2] at this
  by_cases h2 : ∃ A ∈ S, M₀.toDTMorphism.r A = 2
  · obtain ⟨A, hA, hr⟩ := h2
    exact .inl ⟨A, (hmemS A).mp hA, hr⟩
  push Not at h2
  obtain ⟨A, hA, hrA⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := S)
    (f := M₀.toDTMorphism.r) (by rw [hsum]; norm_num)
  have hA1 : M₀.toDTMorphism.r A = 1 := by
    have := hle A hA
    have := h2 A hA
    have := M₀.toDTMorphism.r_nonneg A
    omega
  have hrest : ∑ B ∈ S.erase A, M₀.toDTMorphism.r B = 1 := by
    have := Finset.add_sum_erase S M₀.toDTMorphism.r hA
    rw [hsum, hA1] at this
    linarith
  obtain ⟨B, hB, hrB⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := S.erase A)
    (f := M₀.toDTMorphism.r) (by rw [hrest]; norm_num)
  have hBA := Finset.ne_of_mem_erase hB
  have hBS := Finset.mem_of_mem_erase hB
  have hB1 : M₀.toDTMorphism.r B = 1 := by
    have h1 := Finset.single_le_sum (fun C _ ↦ M₀.toDTMorphism.r_nonneg C) hB
    have := M₀.toDTMorphism.r_nonneg B
    rw [hrest] at h1
    omega
  exact .inr ⟨A, B, (hmemS A).mp hA, (hmemS B).mp hBS, Ne.symm hBA, hA1, hB1⟩

omit [Fintype E(T)] in
/-- DV19, §6.7, Case {w2-r2}: `ch w₀ = 2 = r₀(A₀)`, so every other vertex above `w₀` has
`r₀ = 0`. -/
theorem R2.r_eq_zero_of_ne (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.toDTMorphism.IsChangeMinimal) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {A₀ A₁ : V(M₀.graph)} (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2)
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

omit [(T.contract {t.val}).Loopless] in
/-- The labels `ℓ e` of the edges of `H(M)` through the non-dangling edges of `G₀`. -/
theorem exists_labels (h : M₀.IsLimit M) (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (L : M.Labelling m m) :
    ∃ ℓ : E(M₀.graph) → Fin m, ∀ C₀ : V(M₀.graph), ∀ e ∈ M₀.graph.ndEdges C₀.val, ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ hh : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          hh.val ∧ L.source hh = ℓ e := by
  classical
  have hgM : 2 ≤ M.graph.genus := IsFD.two_le_genus hM
  refine ⟨fun e₀ ↦ if hx : ∃ hh : E(combinatorialType M.graph), h.edgeOver e₀.val ∈ hh.val then
      L.source hx.choose else L.tree t, fun C₀ e he j hj ↦ ?_⟩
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
  simp only [hx, ↓reduceDIte]

end W2

end General

section Self

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

namespace W2

omit [Fintype E(T)] in
/-- DV19, §6.7, Case {w2}: the two ends of the contracted edge of a member share the two edges at
`w₀`, so if a side `S₁` of another member has at most one edge, one end has side `S₁` exactly
when the counts agree on being one. -/
theorem exists_side_eq (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (hcm : M.toDTMorphism.IsChangeMinimal)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {L : M.Labelling m m} {N₁ : CompatibleMember L M₀} {f₁ : M₀.Iso N₁.limit}
    {x₁ : V(N₁.tree)} (h1 : (N₁.side f₁ x₁ ∩ W4.edgesAt t u).ncard ≤ 1)
    (N₂ : CompatibleMember L M₀) (hN₂ : N₂.datum.toDTMorphism.IsChangeMinimal)
    (f₂ : M₀.Iso N₂.limit) (x₂ : V(N₂.tree)) (hx₂ : N₂.tree.Inc N₂.edge.val x₂.val)
    (hc : (N₁.side f₁ x₁ ∩ W4.edgesAt t u).ncard = 1 ↔
      (N₂.side f₂ x₂ ∩ W4.edgesAt t u).ncard = 1) :
    ∃ x : V(N₂.tree), N₂.tree.Inc N₂.edge.val x.val ∧
      N₂.side f₂ x ∩ W4.edgesAt t u = N₁.side f₁ x₁ ∩ W4.edgesAt t u := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  set E := W4.edgesAt t u
  have hE2 : E.ncard = 2 := W3.ncard_edgesAt.trans hw
  obtain ⟨y, hxy⟩ := hx₂
  set y' : V(N₂.tree) := ⟨y, hxy.right_mem⟩
  have hpart : ∀ s ∈ E, s ∈ N₂.side f₂ y' ↔ s ∉ N₂.side f₂ x₂ := fun s hs ↦
    N₂.mem_side_iff_not_mem_side h huv hg hcm hN₂ f₂ (x := x₂) (y := y') hxy hs
  have hcomp : N₂.side f₂ y' ∩ E = E \ (N₂.side f₂ x₂ ∩ E) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_sdiff, not_and]
    exact ⟨fun ⟨hs, hsE⟩ ↦ ⟨hsE, fun hx _ ↦ (hpart s hsE).mp hs hx⟩,
      fun ⟨hsE, hn⟩ ↦ ⟨(hpart s hsE).mpr fun hx ↦ hn hx hsE, hsE⟩⟩
  have hsub₁ : N₁.side f₁ x₁ ∩ E ⊆ E := Set.inter_subset_right
  have hsub₂ : N₂.side f₂ x₂ ∩ E ⊆ E := Set.inter_subset_right
  by_cases h1' : (N₁.side f₁ x₁ ∩ E).ncard = 1
  · -- one edge each: the sides are `{c}` and `{c'}`
    obtain ⟨c, hc₁⟩ := Set.ncard_eq_one.mp h1'
    obtain ⟨c', hc₂⟩ := Set.ncard_eq_one.mp (hc.mp h1')
    by_cases hcc : c' = c
    · exact ⟨x₂, ⟨y, hxy⟩, by rw [hc₁, hc₂, hcc]⟩
    · refine ⟨y', ⟨x₂.val, hxy.symm⟩, ?_⟩
      have hcE : c ∈ E := hsub₁ (hc₁ ▸ Set.mem_singleton c)
      have hc'E : c' ∈ E := hsub₂ (hc₂ ▸ Set.mem_singleton c')
      have hEcc : E = {c, c'} := (Set.eq_of_subset_of_ncard_le
        (by rintro _ (rfl | rfl); exacts [hcE, hc'E]) (by rw [hE2, Set.ncard_pair (Ne.symm hcc)])
        (Set.toFinite _)).symm
      rw [hcomp, hc₂, hc₁, hEcc]
      ext s
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h | h, hn⟩
        · exact h
        · exact absurd h hn
      · rintro rfl
        exact ⟨.inl rfl, fun h ↦ hcc h.symm⟩
  · -- no edge: the side is empty, and one end of `N₂` has no edge
    have h0 : N₁.side f₁ x₁ ∩ E = ∅ := Set.ncard_eq_zero (Set.toFinite _) |>.mp (by omega)
    have h2' : (N₂.side f₂ x₂ ∩ E).ncard ≠ 1 := fun h' ↦ h1' (hc.mpr h')
    have hle : (N₂.side f₂ x₂ ∩ E).ncard ≤ 2 := hE2 ▸ Set.ncard_le_ncard hsub₂ (Set.toFinite _)
    rcases (show (N₂.side f₂ x₂ ∩ E).ncard = 0 ∨ (N₂.side f₂ x₂ ∩ E).ncard = 2 by omega) with
      h0' | h2
    · exact ⟨x₂, ⟨y, hxy⟩, by rw [h0, Set.ncard_eq_zero (Set.toFinite _) |>.mp h0']⟩
    · refine ⟨y', ⟨x₂.val, hxy.symm⟩, ?_⟩
      have hfull : N₂.side f₂ x₂ ∩ E = E :=
        Set.eq_of_subset_of_ncard_le hsub₂ (by rw [hE2, h2]) (Set.toFinite _)
      rw [hcomp, hfull, Set.sdiff_self, h0]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Two pictures at a vertex whose non-dangling edges are among `e₁`, `e₂`, `e₃` have the same
attach partition and the same edges at each direction once they agree on these three. -/
theorem attach_inv_of_three {A₀ : V(M₀.graph)} {P P' : LocalPicture M₀ A₀ m}
    {e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val} (hall : ∀ ε, ε = e₁ ∨ ε = e₂ ∨ ε = e₃)
    (h12 : P.attach e₁ = P.attach e₂ ↔ P'.attach e₁ = P'.attach e₂)
    (h13 : P.attach e₁ = P.attach e₃ ↔ P'.attach e₁ = P'.attach e₃)
    (h23 : P.attach e₂ = P.attach e₃ ↔ P'.attach e₂ = P'.attach e₃)
    (E₁ : P.edgesAt (P.attach e₁) = P'.edgesAt (P'.attach e₁))
    (E₂ : P.edgesAt (P.attach e₂) = P'.edgesAt (P'.attach e₂))
    (E₃ : P.edgesAt (P.attach e₃) = P'.edgesAt (P'.attach e₃)) :
    (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
      ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε) := by
  refine ⟨fun ε ε' ↦ ?_, fun ε ↦ ?_⟩
  · rcases hall ε with rfl | rfl | rfl <;> rcases hall ε' with rfl | rfl | rfl <;>
      first
        | exact iff_of_true rfl rfl
        | exact h12 | exact h13 | exact h23
        | exact eq_comm.trans (h12.trans eq_comm) | exact eq_comm.trans (h13.trans eq_comm)
        | exact eq_comm.trans (h23.trans eq_comm)
  · rcases hall ε with rfl | rfl | rfl
    exacts [E₁, E₂, E₃]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- At a vertex with `nd = 3`, three distinct non-dangling edges are all of them. -/
theorem eq_or_eq_or_eq_of_ndDegree_three {A₀ : V(M₀.graph)} (hnd : M₀.graph.ndDegree A₀.val = 3)
    {e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val} (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃)
    (ε : M₀.graph.ndEdges A₀.val) : ε = e₁ ∨ ε = e₂ ∨ ε = e₃ := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hsub : ({e₁.val, e₂.val, e₃.val} : Set E(M₀.graph)) ⊆ M₀.graph.ndEdges A₀.val := by
    rintro _ (rfl | rfl | rfl)
    exacts [e₁.prop, e₂.prop, e₃.prop]
  have hne : ∀ {a b : M₀.graph.ndEdges A₀.val}, a ≠ b → a.val ≠ b.val := fun h' h'' ↦
    h' (Subtype.ext h'')
  have heq := Set.eq_of_subset_of_ncard_le hsub (by
    rw [← ndDegree_eq_ncard_ndEdges, hnd,
      Set.ncard_eq_three.mpr ⟨_, _, _, hne he.1, hne he.2.1, hne he.2.2, rfl⟩])
    (Set.toFinite _)
  have : ε.val ∈ ({e₁.val, e₂.val, e₃.val} : Set E(M₀.graph)) := by rw [heq]; exact ε.prop
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h' | h' | h'
  · exact .inl (Subtype.ext h')
  · exact .inr (.inl (Subtype.ext h'))
  · exact .inr (.inr (Subtype.ext h'))

/-- DV19, §6.7, Case {w2-r2-nd3}: the position of a picture at the vertex `A₀` (`r₀ = 2`,
`nd = 3`), from `R2.nd3_struct`: Base I with `e₁` (`a = 0`) or `e₂` (`a = 1`) at the leaf of
size `1`, II.1 (`a = 2`), or II.2 with the leaf at `e₂` (`a = 3`) or at `e₁` (`a = 4`) in case
(r0-nd2); with the attach partition, the edges at each direction and the edge data. -/
theorem R2.nd3_profile (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    ∃ a : Fin 5,
      (a = 0 → (N.side f x ∩ W4.edgesAt t u).ncard ≠ 1 ∧ M₀.edgeIndex e₁.val = 1 ∧
        M₀.edgeIndex e₂.val = M₀.edgeIndex e₃.val ∧ P.attach e₁ ≠ P.attach e₂ ∧
        P.attach e₁ ≠ P.attach e₃ ∧ P.attach e₂ = P.attach e₃ ∧
        (∀ ε, P.edgesAt (P.attach ε) = {(1, ℓ e₁.val)}) ∧
        P.edgeData = {(1, ℓ e₁.val), (1, ℓ e₁.val)}) ∧
      (a = 1 → (N.side f x ∩ W4.edgesAt t u).ncard ≠ 1 ∧ M₀.edgeIndex e₂.val = 1 ∧
        M₀.edgeIndex e₁.val = M₀.edgeIndex e₃.val ∧ P.attach e₁ ≠ P.attach e₂ ∧
        P.attach e₁ = P.attach e₃ ∧ P.attach e₂ ≠ P.attach e₃ ∧
        (∀ ε, P.edgesAt (P.attach ε) = {(1, ℓ e₂.val)}) ∧
        P.edgeData = {(1, ℓ e₂.val), (1, ℓ e₂.val)}) ∧
      (a = 2 → (N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
        P.attach e₁ = P.attach e₂ ∧ P.attach e₁ ≠ P.attach e₃ ∧ P.attach e₂ ≠ P.attach e₃ ∧
        (∀ ε, P.edgesAt (P.attach ε) =
          {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}) ∧
        P.edgeData = {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}) ∧
      (a = 3 → (N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
        P.attach e₁ ≠ P.attach e₂ ∧ P.attach e₁ ≠ P.attach e₃ ∧ P.attach e₂ ≠ P.attach e₃ ∧
        ∃ s, 0 < s ∧ s + M₀.edgeIndex e₂.val = M₀.edgeIndex e₃.val ∧
          P.edgesAt (P.attach e₁) = {(s, ℓ e₁.val)} ∧
          P.edgesAt (P.attach e₂) = {(M₀.edgeIndex e₂.val, ℓ e₂.val)} ∧
          P.edgesAt (P.attach e₃) = {(s, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)} ∧
          P.edgeData = {(s, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)}) ∧
      (a = 4 → (N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
        P.attach e₁ ≠ P.attach e₂ ∧ P.attach e₁ ≠ P.attach e₃ ∧ P.attach e₂ ≠ P.attach e₃ ∧
        ∃ s, 0 < s ∧ M₀.edgeIndex e₁.val + s = M₀.edgeIndex e₃.val ∧
          P.edgesAt (P.attach e₁) = {(M₀.edgeIndex e₁.val, ℓ e₁.val)} ∧
          P.edgesAt (P.attach e₂) = {(s, ℓ e₂.val)} ∧
          P.edgesAt (P.attach e₃) = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (s, ℓ e₂.val)} ∧
          P.edgeData = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (s, ℓ e₂.val)}) := by
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hE2 : (W4.edgesAt t u).ncard = 2 := W3.ncard_edgesAt.trans hw
  obtain ⟨y, B, e₀, gl, -, -, -, -, -, -, -, -, halt⟩ :=
    R2.nd3_struct h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N hN f hf x hx hP
  rcases halt with ⟨ε, ε', km, hεε', -, -, hside, -, -, hε3, hε'3, -, -, -, -, -, -, hkε, hkε', hE,
      hD⟩ | ⟨hc, -, h12, h13, -, -, -, -, hE, hD⟩ |
    ⟨hc, -, -, h12, h13, h23, -, -, -, s, i₁, i₂, hs, hsk, -, -, -, -, -, -, -, hE1, hE2', hE3,
      hD⟩ |
    ⟨hc, -, -, h12, h13, h23, -, -, -, s, i₁, i₂, hs, hsk, -, -, -, -, -, -, -, hE1, hE2', hE3,
      hD⟩
  · have hc : (N.side f x ∩ W4.edgesAt t u).ncard ≠ 1 := by
      rcases hside with ⟨h0, -⟩ | ⟨h0, -⟩
      · rw [h0, Set.ncard_empty]; omega
      · rw [h0, hE2]; omega
    rcases hεε' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨0, fun _ ↦ ⟨hc, hkε, hkε', fun h' ↦ hε3 (h'.trans hε'3), hε3, hε'3, hE, hD⟩,
        fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
        fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide)⟩
    · refine ⟨1, fun h' ↦ absurd h' (by decide), fun _ ↦ ⟨hc, hkε, hkε',
        fun h' ↦ hε3 (h'.symm.trans hε'3), hε'3, hε3, hE, hD⟩,
        fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
        fun h' ↦ absurd h' (by decide)⟩
  · refine ⟨2, fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
      fun _ ↦ ⟨hc, h12, h13, fun h' ↦ h13 (h12.trans h'), hE, hD⟩,
      fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide)⟩
  · refine ⟨3, fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
      fun h' ↦ absurd h' (by decide), fun _ ↦ ⟨hc, h12, h13, h23, s, hs, hsk, hE1, hE2', hE3, hD⟩,
      fun h' ↦ absurd h' (by decide)⟩
  · refine ⟨4, fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
      fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
      fun _ ↦ ⟨hc, h12, h13, h23, s, hs, hsk, hE1, hE2', hE3, hD⟩⟩

/-- DV19, §6.7, Case {w2-r2-nd3} (for the U row): two pictures at `A₀` of members with the same
number of edges at `w₀` on the chosen side and the same edge data are in the same position, and
then have the same attach partition and edges at each direction, as soon as they agree on the
facts that separate the positions with equal data: which of `e₁`, `e₂` lies at the leaf of
size `1` (Base I), and which leaf is full (II.2). -/
theorem R2.nd3_inv (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hcard : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val ∨
      M₀.edgeIndex e₃.val = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val + 1)
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') (x : V(N.tree)) (hx : N.tree.Inc N.edge.val x.val)
    (x' : V(N'.tree)) (hx' : N'.tree.Inc N'.edge.val x'.val) {P P' : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) (hP' : N'.HasPictureVia f' A₀ P')
    (hc : (N.side f x ∩ W4.edgesAt t u).ncard = 1 ↔ (N'.side f' x' ∩ W4.edgesAt t u).ncard = 1)
    (hD : P.edgeData = P'.edgeData)
    (hD1 : (N.side f x ∩ W4.edgesAt t u).ncard ≠ 1 →
      (P.attach e₁ ≠ P.attach e₃ ∧ P'.attach e₁ ≠ P'.attach e₃) ∨
        (P.attach e₂ ≠ P.attach e₃ ∧ P'.attach e₂ ≠ P'.attach e₃))
    (hD2 : (N.side f x ∩ W4.edgesAt t u).ncard = 1 →
      (P.edgesAt (P.attach e₂) = {(M₀.edgeIndex e₂.val, ℓ e₂.val)} ∧
          P'.edgesAt (P'.attach e₂) = {(M₀.edgeIndex e₂.val, ℓ e₂.val)}) ∨
        (P.edgesAt (P.attach e₁) = {(M₀.edgeIndex e₁.val, ℓ e₁.val)} ∧
          P'.edgesAt (P'.attach e₁) = {(M₀.edgeIndex e₁.val, ℓ e₁.val)}) ∨
        Multiset.card P.edgeData = 1) :
    (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
      ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε) := by
  have hall := eq_or_eq_or_eq_of_ndDegree_three hnd he
  have hcd := congrArg Multiset.card hD
  obtain ⟨a, ha0, ha1, ha2, ha3, ha4⟩ :=
    R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N hN f hf x hx hP
  obtain ⟨b, hb0, hb1, hb2, hb3, hb4⟩ :=
    R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N' hN' f' hf' x' hx' hP'
  -- a singleton multiset of pairs determines its pair
  have hsing : ∀ {p q : ℕ × Fin m}, ({p} : Multiset (ℕ × Fin m)) = {q} → p.1 = q.1 :=
    fun h' ↦ congrArg Prod.fst (Multiset.singleton_inj.mp h')
  fin_cases a <;> fin_cases b
  -- the same position
  · obtain ⟨-, -, -, a12, a13, a23, aE, -⟩ := ha0 rfl
    obtain ⟨-, -, -, b12, b13, b23, bE, -⟩ := hb0 rfl
    exact attach_inv_of_three hall (iff_of_false a12 b12) (iff_of_false a13 b13)
      (iff_of_true a23 b23) (by rw [aE, bE]) (by rw [aE, bE]) (by rw [aE, bE])
  · exfalso
    obtain ⟨c, -, -, -, a13, a23, -, -⟩ := ha0 rfl
    obtain ⟨-, -, -, -, b13, b23, -, -⟩ := hb1 rfl
    rcases hD1 c with ⟨-, h'⟩ | ⟨h', -⟩
    exacts [h' b13, h' a23]
  · exact absurd (hc.mpr (hb2 rfl).1) (ha0 rfl).1
  · exact absurd (hc.mpr (hb3 rfl).1) (ha0 rfl).1
  · exact absurd (hc.mpr (hb4 rfl).1) (ha0 rfl).1
  · exfalso
    obtain ⟨c, -, -, -, a13, a23, -, -⟩ := ha1 rfl
    obtain ⟨-, -, -, -, b13, b23, -, -⟩ := hb0 rfl
    rcases hD1 c with ⟨h', -⟩ | ⟨-, h'⟩
    exacts [h' a13, h' b23]
  · obtain ⟨-, -, -, a12, a13, a23, aE, -⟩ := ha1 rfl
    obtain ⟨-, -, -, b12, b13, b23, bE, -⟩ := hb1 rfl
    exact attach_inv_of_three hall (iff_of_false a12 b12) (iff_of_true a13 b13)
      (iff_of_false a23 b23) (by rw [aE, bE]) (by rw [aE, bE]) (by rw [aE, bE])
  · exact absurd (hc.mpr (hb2 rfl).1) (ha1 rfl).1
  · exact absurd (hc.mpr (hb3 rfl).1) (ha1 rfl).1
  · exact absurd (hc.mpr (hb4 rfl).1) (ha1 rfl).1
  · exact absurd (hc.mp (ha2 rfl).1) (hb0 rfl).1
  · exact absurd (hc.mp (ha2 rfl).1) (hb1 rfl).1
  · obtain ⟨-, a12, a13, a23, aE, -⟩ := ha2 rfl
    obtain ⟨-, b12, b13, b23, bE, -⟩ := hb2 rfl
    exact attach_inv_of_three hall (iff_of_true a12 b12) (iff_of_false a13 b13)
      (iff_of_false a23 b23) (by rw [aE, bE]) (by rw [aE, bE]) (by rw [aE, bE])
  · exfalso
    obtain ⟨-, -, -, -, -, aD⟩ := ha2 rfl
    obtain ⟨-, -, -, -, s, -, -, -, -, -, bD⟩ := hb3 rfl
    rw [aD, bD] at hcd
    simp at hcd
  · exfalso
    obtain ⟨-, -, -, -, -, aD⟩ := ha2 rfl
    obtain ⟨-, -, -, -, s, -, -, -, -, -, bD⟩ := hb4 rfl
    rw [aD, bD] at hcd
    simp at hcd
  · exact absurd (hc.mp (ha3 rfl).1) (hb0 rfl).1
  · exact absurd (hc.mp (ha3 rfl).1) (hb1 rfl).1
  · exfalso
    obtain ⟨-, -, -, -, s, -, -, -, -, -, aD⟩ := ha3 rfl
    obtain ⟨-, -, -, -, -, bD⟩ := hb2 rfl
    rw [aD, bD] at hcd
    simp at hcd
  · obtain ⟨-, a12, a13, a23, s, -, hs, aE1, aE2, aE3, -⟩ := ha3 rfl
    obtain ⟨-, b12, b13, b23, s', -, hs', bE1, bE2, bE3, -⟩ := hb3 rfl
    obtain rfl : s = s' := Nat.add_right_cancel (hs.trans hs'.symm)
    exact attach_inv_of_three hall (iff_of_false a12 b12) (iff_of_false a13 b13)
      (iff_of_false a23 b23) (by rw [aE1, bE1]) (by rw [aE2, bE2]) (by rw [aE3, bE3])
  · exfalso
    obtain ⟨c, -, -, -, s, -, hs, aE1, -, -, aD⟩ := ha3 rfl
    obtain ⟨-, -, -, -, s', -, hs', -, bE2, -, -⟩ := hb4 rfl
    rcases hD2 c with ⟨-, h'⟩ | ⟨h', -⟩ | h'
    · have := hsing (bE2.symm.trans h')
      simp only at this
      clear ha0 ha1 ha2 ha3 ha4 hb0 hb1 hb2 hb3 hb4
      omega
    · have := hsing (aE1.symm.trans h')
      simp only at this
      clear ha0 ha1 ha2 ha3 ha4 hb0 hb1 hb2 hb3 hb4
      omega
    · rw [aD] at h'
      simp at h'
  · exact absurd (hc.mp (ha4 rfl).1) (hb0 rfl).1
  · exact absurd (hc.mp (ha4 rfl).1) (hb1 rfl).1
  · exfalso
    obtain ⟨-, -, -, -, s, -, -, -, -, -, aD⟩ := ha4 rfl
    obtain ⟨-, -, -, -, -, bD⟩ := hb2 rfl
    rw [aD, bD] at hcd
    simp at hcd
  · exfalso
    obtain ⟨c, -, -, -, s, -, hs, -, aE2, -, aD⟩ := ha4 rfl
    obtain ⟨-, -, -, -, s', -, hs', bE1, -, -, -⟩ := hb3 rfl
    rcases hD2 c with ⟨h', -⟩ | ⟨-, h'⟩ | h'
    · have := hsing (aE2.symm.trans h')
      simp only at this
      clear ha0 ha1 ha2 ha3 ha4 hb0 hb1 hb2 hb3 hb4
      omega
    · have := hsing (bE1.symm.trans h')
      simp only at this
      clear ha0 ha1 ha2 ha3 ha4 hb0 hb1 hb2 hb3 hb4
      omega
    · rw [aD] at h'
      simp at h'
  · obtain ⟨-, a12, a13, a23, s, -, hs, aE1, aE2, aE3, -⟩ := ha4 rfl
    obtain ⟨-, b12, b13, b23, s', -, hs', bE1, bE2, bE3, -⟩ := hb4 rfl
    obtain rfl : s = s' := Nat.add_left_cancel (hs.trans hs'.symm)
    exact attach_inv_of_three hall (iff_of_false a12 b12) (iff_of_false a13 b13)
      (iff_of_false a23 b23) (by rw [aE1, bE1]) (by rw [aE2, bE2]) (by rw [aE3, bE3])

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- At a vertex with `nd = 2`, two distinct non-dangling edges are all of them. -/
theorem eq_or_eq_of_ndDegree_two {A₀ : V(M₀.graph)} (hnd : M₀.graph.ndDegree A₀.val = 2)
    {e₂ e₃ : M₀.graph.ndEdges A₀.val} (he : e₂ ≠ e₃) (ε : M₀.graph.ndEdges A₀.val) :
    ε = e₂ ∨ ε = e₃ := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hsub : ({e₂.val, e₃.val} : Set E(M₀.graph)) ⊆ M₀.graph.ndEdges A₀.val := by
    rintro _ (rfl | rfl)
    exacts [e₂.prop, e₃.prop]
  have heq := Set.eq_of_subset_of_ncard_le hsub (by
    rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_pair fun h' ↦ he (Subtype.ext h')])
    (Set.toFinite _)
  have : ε.val ∈ ({e₂.val, e₃.val} : Set E(M₀.graph)) := by rw [heq]; exact ε.prop
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h' | h'
  · exact .inl (Subtype.ext h')
  · exact .inr (Subtype.ext h')

/-- DV19, §6.7, Case {w2-r2-nd2-P} (for the U row): any two pictures at `A₀` have the same attach
partition and edges at each direction (one position, `R2.Nd2P.struct`). -/
theorem R2.nd2P_inv (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 2)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ : M₀.graph.ndEdges A₀.val)
    (hφ : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hk : M₀.edgeIndex e₃.val = M₀.edgeIndex e₂.val + 2)
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') (x : V(N.tree)) (hx : N.tree.Inc N.edge.val x.val)
    (x' : V(N'.tree)) (hx' : N'.tree.Inc N'.edge.val x'.val) {P P' : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) (hP' : N'.HasPictureVia f' A₀ P') :
    (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
      ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε) := by
  have hne : e₂ ≠ e₃ := fun h' ↦ hφ (by rw [h'])
  have hall : ∀ ε, ε = e₂ ∨ ε = e₂ ∨ ε = e₃ := fun ε ↦
    (eq_or_eq_of_ndDegree_two hnd hne ε).elim .inl fun h' ↦ .inr (.inr h')
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, a23, -, -, -, -, aE, -⟩ :=
    R2.Nd2P.struct h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ hφ hk N hN f hf x hx hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, b23, -, -, -, -, bE, -⟩ :=
    R2.Nd2P.struct h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ hφ hk N' hN' f' hf' x' hx' hP'
  exact attach_inv_of_three hall (iff_of_true rfl rfl) (iff_of_false a23 b23)
    (iff_of_false a23 b23) (by rw [aE, bE]) (by rw [aE, bE]) (by rw [aE, bE])

/-- DV19, §6.7, Case {w2-r1-nd2} (for the U row): two pictures at a vertex with `r₀ = 1`,
`nd = 2` with the same edge data are in the same position (`R1.Nd2.struct`), so they have the same
attach partition and edges at each direction. -/
theorem R1.nd2_inv (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 2)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ : M₀.graph.ndEdges A₀.val)
    (hφ : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hk : M₀.edgeIndex e₃.val = M₀.edgeIndex e₂.val + 1)
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') (x : V(N.tree)) (hx : N.tree.Inc N.edge.val x.val)
    (x' : V(N'.tree)) (hx' : N'.tree.Inc N'.edge.val x'.val) {P P' : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) (hP' : N'.HasPictureVia f' A₀ P')
    (hD : P.edgeData = P'.edgeData) :
    (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
      ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε) := by
  have hne : e₂ ≠ e₃ := fun h' ↦ hφ (by rw [h'])
  have hall : ∀ ε, ε = e₂ ∨ ε = e₂ ∨ ε = e₃ := fun ε ↦
    (eq_or_eq_of_ndDegree_two hnd hne ε).elim .inl fun h' ↦ .inr (.inr h')
  obtain ⟨y, B, e₀, gl, -, -, -, -, -, -, -, -, -, -, -, a23, -, ha⟩ :=
    R1.Nd2.struct h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ hφ hk N hN f hf x hx hP
  obtain ⟨y', B', e₀', gl', -, -, -, -, -, -, -, -, -, -, -, b23, -, hb⟩ :=
    R1.Nd2.struct h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ hφ hk N' hN' f' hf' x' hx' hP'
  have key : ∀ (X : Multiset (ℕ × Fin m)), (∀ ε, P.edgesAt (P.attach ε) = X) →
      (∀ ε, P'.edgesAt (P'.attach ε) = X) →
      (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
        ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε) := fun X aE bE ↦
    attach_inv_of_three hall (iff_of_true rfl rfl) (iff_of_false a23 b23)
      (iff_of_false a23 b23) (by rw [aE, bE]) (by rw [aE, bE]) (by rw [aE, bE])
  rcases ha with ⟨-, -, -, -, -, aE, aD⟩ | ⟨-, -, -, -, -, aE, aD⟩ <;>
    rcases hb with ⟨-, -, -, -, -, bE, bD⟩ | ⟨-, -, -, -, -, bE, bD⟩
  · exact key _ aE bE
  · exfalso
    rw [aD, bD] at hD
    have := congrArg Prod.fst (Multiset.singleton_inj.mp hD)
    simp at this
  · exfalso
    rw [aD, bD] at hD
    have := congrArg Prod.fst (Multiset.singleton_inj.mp hD)
    simp at this
  · exact key _ aE bE

/-- DV19, §6.7, Case {w2-r1-nd3} (for the U row): two pictures at a vertex with `r₀ = 1`,
`nd = 3` with the same edge data are in the same position (`R1.Nd3.struct`), so they have the same
attach partition and edges at each direction. -/
theorem R1.nd3_inv (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val)
    (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') (x : V(N.tree)) (hx : N.tree.Inc N.edge.val x.val)
    (x' : V(N'.tree)) (hx' : N'.tree.Inc N'.edge.val x'.val) {P P' : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) (hP' : N'.HasPictureVia f' A₀ P')
    (hD : P.edgeData = P'.edgeData) :
    (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
      ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε) := by
  have hall := eq_or_eq_or_eq_of_ndDegree_three hnd he
  have hcd := congrArg Multiset.card hD
  obtain ⟨y, B, e₀, gl, -, -, -, -, -, -, -, -, -, -, ha⟩ :=
    R1.Nd3.struct h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N hN f hf x hx hP
  obtain ⟨y', B', e₀', gl', -, -, -, -, -, -, -, -, -, -, hb⟩ :=
    R1.Nd3.struct h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N' hN' f' hf' x' hx' hP'
  rcases ha with ⟨-, a12, a13, -, -, -, -, -, aE, aD⟩ |
      ⟨-, -, a12, a13, a23, -, -, -, -, -, -, -, -, ⟨-, -, -, -, -, -, -, aE1, aE2⟩, aE3, aD⟩ <;>
    rcases hb with ⟨-, b12, b13, -, -, -, -, -, bE, bD⟩ |
      ⟨-, -, b12, b13, b23, -, -, -, -, -, -, -, -, ⟨-, -, -, -, -, -, -, bE1, bE2⟩, bE3, bD⟩
  · exact attach_inv_of_three hall (iff_of_true a12 b12) (iff_of_false a13 b13)
      (iff_of_false (fun h' ↦ a13 (a12.trans h')) fun h' ↦ b13 (b12.trans h'))
      (by rw [aE, bE]) (by rw [aE, bE]) (by rw [aE, bE])
  · exfalso
    rw [aD, bD] at hcd
    simp at hcd
  · exfalso
    rw [aD, bD] at hcd
    simp at hcd
  · exact attach_inv_of_three hall (iff_of_false a12 b12) (iff_of_false a13 b13)
      (iff_of_false a23 b23) (by rw [aE1, bE1]) (by rw [aE2, bE2]) (by rw [aE3, bE3])

/-- DV19, §6.7, Case {w2-r2}, the slots cover `P*(M₀)`: if every member, at an end `x'` with a
picture `P'` above the `r₀ = 2` vertex `A₀`, falls into a listed slot `(τ q, Sig q)` (one edge at
`x'` exactly when `τ q = 1`, and the pictures of the member there, under `Sig q`, have the edge
data, the attach partition and the edges at each direction of `P'`), then each member has the
side and such a picture of the member `N q` listed there, at a suitable end (`exists_side_eq`):
`A₀` is the only vertex above `w₀` with `r₀ ≥ 1`. -/
theorem R2.cover_of_slots (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) {L : M.Labelling m m}
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val)
    (hnd₃ : M₀.graph.ndDegree A₀.val ≤ 3) {n : ℕ} (τ : Fin n → ℕ) (hτ : ∀ q, τ q ≤ 1)
    (Sig : Fin n → LocalPicture M₀ A₀ m → Prop) (N : Fin n → CompatibleMember L M₀)
    (f : ∀ q, M₀.Iso (N q).limit)
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧ ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = τ q ∧
      (N q).HasPictureVia (f q) A₀ P ∧ Sig q P)
    (hcov : ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit) (x' : V(N'.tree))
      (P' : LocalPicture M₀ A₀ m), N'.datum.InPStar g M₀ → CompatibleVia L N'.labelling f' →
      N'.tree.Inc N'.edge.val x'.val → N'.HasPictureVia f' A₀ P' →
      ∃ q, ((N'.side f' x' ∩ W4.edgesAt t u).ncard = 1 ↔ τ q = 1) ∧
        ∀ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m), (N q).tree.Inc (N q).edge.val x.val →
          ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = τ q → (N q).HasPictureVia (f q) A₀ P →
          Sig q P → P.edgeData = P'.edgeData ∧
            (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
            ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε)) :
    ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit), N'.datum.InPStar g M₀ →
      CompatibleVia L N'.labelling f' → ∃ (q : Fin n) (x : V((N q).tree)) (x' : V(N'.tree)),
        (N q).tree.Inc (N q).edge.val x.val ∧ N'.tree.Inc N'.edge.val x'.val ∧
        (N q).side (f q) x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u ∧
        ∀ (B : V(M₀.graph)), M₀.toDTMorphism.vertexMap B = contractVertex {t.val} u →
          1 ≤ M₀.toDTMorphism.r B → ∃ (P P' : LocalPicture M₀ B m),
            (N q).HasPictureVia (f q) B P ∧ N'.HasPictureVia f' B P' ∧
            P.edgeData = P'.edgeData ∧
            (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
            ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε) := by
  intro N' f' hN' hf'
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  obtain ⟨x', y', hxy'⟩ := exists_isLink_of_mem_edgeSet N'.edge.prop
  obtain ⟨P', hP'⟩ := exists_hasPictureVia_of_r_le_two h huv hM hg A₀ hA₀ hr.le hnd hnd₃ N' hN' f'
  obtain ⟨q, hcq, hinv⟩ := hcov N' f' ⟨x', hxy'.left_mem⟩ P' hN' hf' hxy'.inc_left hP'
  obtain ⟨x, P, hx, hτx, hP, hS⟩ := hpic q
  obtain ⟨z, hz, hside⟩ := exists_side_eq h huv hg hcmM hw (N₁ := N q) (f₁ := f q) (x₁ := x)
    (hτx ▸ hτ q) N' hN'.1.2.2.1 f' ⟨x', hxy'.left_mem⟩ hxy'.inc_left (by rw [hτx]; exact hcq.symm)
  refine ⟨q, x, z, hx, hz, hside.symm, fun B hB hrB ↦ ?_⟩
  have hBA : B = A₀ := by
    by_contra hne
    have := R2.r_eq_zero_of_ne h huv hcmM hg hw hA₀ hr hB hne
    omega
  subst hBA
  exact ⟨P, P', hP, hP', hinv x P hx hτx hP hS⟩

/-- DV19, §6.7, Case {w2-r2-nd3} assembled (L3600–4021): Lemma 83 (in the form `balancing_self`)
when the vertex `A₀` above `w₀` has `r₀ = 2` and `nd = 3`. By the cardinality (`R2.nd3_cardinality`)
it is one of the leaves `M-11`, `M-1k` (with `e₁`, `e₂` in either order), `M-kk`, `P`; `M` fills
its own slot (`picture_mem`, `CompatibleMember.self`), `members_exist` the others, and `balance`
gives the sum; `picture_mem` puts every member into a slot (`R2.cover_of_slots`). -/
theorem R2.nd3_members_self (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (L : M.Labelling m m)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit)
      (K : Fin r → ℕ), (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧
      (∀ q, CompatibleVia L (N q).labelling (f q)) ∧ (∃ q, Nonempty ((N q).datum.Iso M)) ∧
      ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 ∧
      ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit), N'.datum.InPStar g M₀ →
        CompatibleVia L N'.labelling f' → ∃ (q : Fin r) (x : V((N q).tree)) (x' : V(N'.tree)),
          (N q).tree.Inc (N q).edge.val x.val ∧ N'.tree.Inc N'.edge.val x'.val ∧
          (N q).side (f q) x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u ∧
          ∀ (B : V(M₀.graph)), M₀.toDTMorphism.vertexMap B = contractVertex {t.val} u →
            1 ≤ M₀.toDTMorphism.r B → ∃ (P P' : LocalPicture M₀ B m),
              (N q).HasPictureVia (f q) B P ∧ N'.HasPictureVia f' B P' ∧
              P.edgeData = P'.edgeData ∧
              (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
              ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε) := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1 := by omega
  have hgM : 2 ≤ M.graph.genus := IsFD.two_le_genus hM
  have hN₀ : (CompatibleMember.self L h hm).datum.InPStar g M₀ :=
    InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩
  have hf₀ : CompatibleVia L (CompatibleMember.self L h hm).labelling (Iso.refl M₀) :=
    CompatibleVia.refl L
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val :=
    not_isDanglingVertex_of_r_ne_zero h huv hM hg hA₀ (by omega)
  obtain ⟨P₀, hP₀⟩ := exists_hasPictureVia_of_r_le_two h huv hM hg A₀ hA₀ hr.le hndA (by omega)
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
  -- on `T_∅` the end of `t` with no edge at `w₀`
  have hE2 : (W4.edgesAt t u).ncard = 2 := W3.ncard_edgesAt.trans hw
  have hadd := ncard_side_add_two h huv hcmM hg hw (CompatibleMember.self L h hm) hcmM
    (Iso.refl M₀) (x := u) (y := v) huv
  have hT0 : ((CompatibleMember.self L h hm).side (Iso.refl M₀) u ∩ W4.edgesAt t u = ∅ ∨
      (CompatibleMember.self L h hm).side (Iso.refl M₀) u ∩ W4.edgesAt t u = W4.edgesAt t u) →
      ∃ x₀ : V(T), T.Inc t.val x₀.val ∧
        ((CompatibleMember.self L h hm).side (Iso.refl M₀) x₀ ∩ W4.edgesAt t u).ncard = 0 := by
    rintro (h0 | hE)
    · exact ⟨u, huv.inc_left, by rw [h0, Set.ncard_empty]⟩
    · refine ⟨v, huv.inc_right, ?_⟩
      rw [hE, hE2] at hadd
      omega
  obtain ⟨e₁, e₂, e₃, he, hφ, hcard⟩ := R2.nd3_cardinality h hM hg hw A₀ hA₀ hr hnd
  have hpos : ∀ e : E(M₀.graph), 0 < M₀.edgeIndex e := fun e ↦ M₀.edgeIndex_pos e
  -- on `T_∅`: a side with one edge exactly when not `∅` or all
  have hT0' : ((CompatibleMember.self L h hm).side (Iso.refl M₀) u ∩ W4.edgesAt t u).ncard ≠ 1 →
      ∃ x₀ : V(T), T.Inc t.val x₀.val ∧
        ((CompatibleMember.self L h hm).side (Iso.refl M₀) x₀ ∩ W4.edgesAt t u).ncard = 0 := by
    intro h1
    have hle : ((CompatibleMember.self L h hm).side (Iso.refl M₀) u ∩ W4.edgesAt t u).ncard ≤ 2 :=
      hE2 ▸ Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
    apply hT0
    by_cases h0 : ((CompatibleMember.self L h hm).side (Iso.refl M₀) u ∩ W4.edgesAt t u).ncard = 0
    · exact .inl ((Set.ncard_eq_zero (Set.toFinite _)).mp h0)
    · exact .inr (Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by rw [hE2]; omega)
        (Set.toFinite _))
  -- Case {w2-r2-nd3-M-1k}, for either order of `e₁`, `e₂`
  have key1k : ∀ a b : M₀.graph.ndEdges A₀.val, (a ≠ b ∧ a ≠ e₃ ∧ b ≠ e₃) →
      (M₀.toDTMorphism.edgeMap a = M₀.toDTMorphism.edgeMap b ∧
        M₀.toDTMorphism.edgeMap b ≠ M₀.toDTMorphism.edgeMap e₃) →
      M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex a.val + M₀.edgeIndex b.val →
      (M₀.edgeIndex a.val = 1 ∧ 2 ≤ M₀.edgeIndex b.val) →
      ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit)
        (K : Fin r → ℕ), (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧
        (∀ q, CompatibleVia L (N q).labelling (f q)) ∧ (∃ q, Nonempty ((N q).datum.Iso M)) ∧
        ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 ∧
        ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit), N'.datum.InPStar g M₀ →
          CompatibleVia L N'.labelling f' → ∃ (q : Fin r) (x : V((N q).tree)) (x' : V(N'.tree)),
            (N q).tree.Inc (N q).edge.val x.val ∧ N'.tree.Inc N'.edge.val x'.val ∧
            (N q).side (f q) x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u ∧
            ∀ (B : V(M₀.graph)), M₀.toDTMorphism.vertexMap B = contractVertex {t.val} u →
              1 ≤ M₀.toDTMorphism.r B → ∃ (P P' : LocalPicture M₀ B m),
                (N q).HasPictureVia (f q) B P ∧ N'.HasPictureVia f' B P' ∧
                P.edgeData = P'.edgeData ∧
                (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
                ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε) := by
    intro a b hab hφab hM' hk
    let τ : Fin 3 → ℕ := ![0, 1, 1]
    let D : Fin 3 → Multiset (ℕ × Fin m) := ![{(1, ℓ a.val), (1, ℓ a.val)},
      {(1, ℓ a.val), (M₀.edgeIndex b.val - 1, ℓ b.val)}, {(M₀.edgeIndex b.val + 1, ℓ e₃.val)}]
    let Dc : Fin 3 → LocalPicture M₀ A₀ m → Prop := ![fun P ↦ P.attach a ≠ P.attach e₃,
      fun P ↦ P.edgesAt (P.attach a) = {(M₀.edgeIndex a.val, ℓ a.val)}, fun _ ↦ True]
    have hD1 : ∀ s : ℕ, M₀.edgeIndex a.val + s = M₀.edgeIndex e₃.val →
        ({(M₀.edgeIndex a.val, ℓ a.val), (s, ℓ b.val)} : Multiset (ℕ × Fin m)) = D 1 := by
      intro s hs
      change _ = {(1, ℓ a.val), (M₀.edgeIndex b.val - 1, ℓ b.val)}
      rw [hk.1, show s = M₀.edgeIndex b.val - 1 by omega]
    have hD2 : ({(M₀.edgeIndex a.val + M₀.edgeIndex b.val, ℓ e₃.val)} : Multiset (ℕ × Fin m)) =
        D 2 := by
      change _ = {(M₀.edgeIndex b.val + 1, ℓ e₃.val)}
      rw [hk.1, add_comm]
    -- the slot of `M`, by the position of its picture
    have hfin : ∃ (q₀ : Fin 3) (x₀ : V(T)), T.Inc t.val x₀.val ∧
        ((CompatibleMember.self L h hm).side (Iso.refl M₀) x₀ ∩ W4.edgesAt t u).ncard = τ q₀ ∧
          P₀.edgeData = D q₀ ∧ Dc q₀ P₀ := by
      obtain ⟨c, ha0, ha1, ha2, ha3, ha4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
        a b e₃ hab hφab _ hN₀ _ hf₀ u huv.inc_left hP₀
      fin_cases c
      · obtain ⟨hc, -, -, -, a13, -, -, aD⟩ := ha0 rfl
        obtain ⟨x₀, hx₀, h0⟩ := hT0' hc
        exact ⟨0, x₀, hx₀, h0, aD, a13⟩
      · exfalso
        obtain ⟨-, hkb, -⟩ := ha1 rfl
        clear ha0 ha2 ha3 ha4
        omega
      · obtain ⟨hc, -, -, -, -, aD⟩ := ha2 rfl
        exact ⟨2, u, huv.inc_left, hc, aD.trans hD2, trivial⟩
      · exfalso
        obtain ⟨-, -, -, -, s, hs, hsk, -⟩ := ha3 rfl
        clear ha0 ha1 ha2 ha4
        omega
      · obtain ⟨hc, -, -, -, s, -, hsk, aE1, -, -, aD⟩ := ha4 rfl
        exact ⟨1, u, huv.inc_left, hc, aD.trans (hD1 s hsk), aE1⟩
    obtain ⟨q₀, x₀, hx₀, hs, hD, hdc⟩ := hfin
    have hex : ∀ q, q ≠ q₀ → ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
        (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧
          N.tree.Inc N.edge.val x.val ∧ (N.side f x ∩ W4.edgesAt t u).ncard = τ q ∧
          N.HasPictureVia f A₀ P ∧ (P.edgeData = D q ∧ Dc q P) := by
      intro q _
      fin_cases q
      · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ := R2.M.exists_member_sel h huv
          hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ a b e₃ hab hφab hM' 0 0 _ (.inl ⟨rfl, rfl, hk.1, rfl⟩)
        exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h7 rfl⟩
      · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -, -, -, h10⟩ := R2.M.exists_member_sel h huv
          hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ a b e₃ hab hφab hM' 4 1 _
          (.inr (.inr (.inr (.inr ⟨rfl, rfl, hk.2, rfl⟩))))
        exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6.trans (hD1 _ (by omega)), h10 rfl⟩
      · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.M.exists_member_sel h huv hM hg hH hw
          A₀ hA₀ hr hnd L ℓ hℓ a b e₃ hab hφab hM' 2 1 _ (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
        exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6.trans hD2, trivial⟩
    obtain ⟨N, f, hN, hf, hpic, hq⟩ := W2.exists_members_family L h hm hM A₀ τ
      (fun q P ↦ P.edgeData = D q ∧ Dc q P) q₀ x₀ P₀ hx₀ hs hP₀ ⟨hD, hdc⟩ hex
    have hpicD : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
        (N q).tree.Inc (N q).edge.val x.val ∧ ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = τ q ∧
        (N q).HasPictureVia (f q) A₀ P ∧ P.edgeData = D q := fun q ↦ by
      obtain ⟨x, P, h1, h2, h3, h4⟩ := hpic q
      exact ⟨x, P, h1, h2, h3, h4.1⟩
    let K : Fin 3 → ℕ := ![1, 2 * (M₀.edgeIndex b.val - 1), 2 * (M₀.edgeIndex b.val + 1)]
    have hinv := fun (q : CompatibleMember L M₀) ↦ R2.nd3_inv h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
      a b e₃ hab hφab (.inl hM') q
    refine ⟨3, N, f, K, fun q ↦ ?_, hN, hf, hq, ?_,
      R2.cover_of_slots h huv hM hg hw A₀ hA₀ hr hndA hnd.le τ
      (fun q ↦ by fin_cases q <;> simp [τ]) _ N f hpic fun N' f' x' P' hN' hf' hx' hP' ↦ ?_⟩
    · fin_cases q <;> simp [K]
      omega
    · have := R2.M1k.balance h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ a b e₃ hab hM' hk N hN f hf
        hpicD
      have hc : ((M₀.edgeIndex b.val - 1 : ℕ) : ℝ) = (M₀.edgeIndex b.val : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hK : ∀ q, ((K q : ℕ) : ℝ) = (![1, 2 * ((M₀.edgeIndex b.val : ℝ) - 1),
          2 * ((M₀.edgeIndex b.val : ℝ) + 1)] : Fin 3 → ℝ) q := by
        intro q
        fin_cases q <;> simp [K, hc]
      rw [Finset.sum_congr rfl fun q _ ↦ by rw [hK q]]
      exact this
    · -- the slot of a member `N'`, by the position of its picture
      obtain ⟨c, hb0, hb1, hb2, hb3, hb4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
        a b e₃ hab hφab N' hN' f' hf' x' hx' hP'
      fin_cases c
      · obtain ⟨hc, -, -, -, b13, -, -, bD⟩ := hb0 rfl
        refine ⟨0, iff_of_false hc (by simp [τ]), fun x P hx hτx hP hS ↦
          ⟨hS.1.trans bD.symm, hinv (N 0) N' (hN 0) hN' (f 0) (hf 0) f' hf' x hx x'
            hx' hP hP' ?_ (hS.1.trans bD.symm)
            (fun _ ↦ .inl ⟨hS.2, b13⟩) fun h1 ↦ ?_⟩⟩
        · rw [hτx]; exact iff_of_false (by simp [τ]) hc
        · rw [hτx] at h1; simp [τ] at h1
      · exfalso
        obtain ⟨-, hkb, -⟩ := hb1 rfl
        clear hb0 hb2 hb3 hb4
        omega
      · obtain ⟨hc, -, -, -, -, bD⟩ := hb2 rfl
        refine ⟨2, iff_of_true hc (by simp [τ]), fun x P hx hτx hP hS ↦
          ⟨hS.1.trans (bD.trans hD2).symm, hinv (N 2) N' (hN 2) hN' (f 2) (hf 2) f' hf' x hx x'
            hx' hP hP' ?_
            (hS.1.trans (bD.trans hD2).symm) (fun h1 ↦ ?_) fun _ ↦ .inr (.inr ?_)⟩⟩
        · rw [hτx]; exact iff_of_true (by simp [τ]) hc
        · rw [hτx] at h1; simp [τ] at h1
        · rw [hS.1]; simp [D]
      · exfalso
        obtain ⟨-, -, -, -, s, hs, hsk, -⟩ := hb3 rfl
        clear hb0 hb1 hb2 hb4
        omega
      · obtain ⟨hc, -, -, -, s, -, hsk, bE1, -, -, bD⟩ := hb4 rfl
        refine ⟨1, iff_of_true hc (by simp [τ]), fun x P hx hτx hP hS ↦
          ⟨hS.1.trans (bD.trans (hD1 s hsk)).symm, hinv (N 1) N' (hN 1) hN' (f 1) (hf 1) f' hf' x hx
            x'
            hx' hP hP' ?_
            (hS.1.trans (bD.trans (hD1 s hsk)).symm) (fun h1 ↦ ?_)
            fun _ ↦ .inr (.inl ⟨hS.2, bE1⟩)⟩⟩
        · rw [hτx]; exact iff_of_true (by simp [τ]) hc
        · rw [hτx] at h1; simp [τ] at h1
  rcases hcard with ⟨hM1, hM2⟩ | ⟨hP1, hP2⟩
  · -- Cardinality M: `k₃ + 1 = k₁ + k₂`
    have hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val := by omega
    have p1 := hpos e₁.val
    have p2 := hpos e₂.val
    have hinv := fun (q : CompatibleMember L M₀) ↦ R2.nd3_inv h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hφ (.inl hM') q
    rcases (show M₀.edgeIndex e₁.val = 1 ∨ 2 ≤ M₀.edgeIndex e₁.val by omega) with h1 | h1 <;>
      rcases (show M₀.edgeIndex e₂.val = 1 ∨ 2 ≤ M₀.edgeIndex e₂.val by omega) with h2 | h2
    · -- Case {w2-r2-nd3-M-11}
      have hk : M₀.edgeIndex e₁.val = 1 ∧ M₀.edgeIndex e₂.val = 1 := ⟨h1, h2⟩
      let τ : Fin 3 → ℕ := ![0, 0, 1]
      let D : Fin 3 → Multiset (ℕ × Fin m) := ![{(1, ℓ e₁.val), (1, ℓ e₁.val)},
        {(1, ℓ e₂.val), (1, ℓ e₂.val)}, {(2, ℓ e₃.val)}]
      let Dc : Fin 3 → LocalPicture M₀ A₀ m → Prop := ![fun P ↦ P.attach e₁ ≠ P.attach e₃,
        fun P ↦ P.attach e₂ ≠ P.attach e₃, fun _ ↦ True]
      have hD2 : ({(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)} :
          Multiset (ℕ × Fin m)) = D 2 := by
        change _ = {(2, ℓ e₃.val)}
        rw [hk.1, hk.2]
      have hfin : ∃ (q₀ : Fin 3) (x₀ : V(T)), T.Inc t.val x₀.val ∧
          ((CompatibleMember.self L h hm).side (Iso.refl M₀) x₀ ∩ W4.edgesAt t u).ncard = τ q₀ ∧
            P₀.edgeData = D q₀ ∧ Dc q₀ P₀ := by
        obtain ⟨c, ha0, ha1, ha2, ha3, ha4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
          e₁ e₂ e₃ he hφ _ hN₀ _ hf₀ u huv.inc_left hP₀
        fin_cases c
        · obtain ⟨hc, -, -, -, a13, -, -, aD⟩ := ha0 rfl
          obtain ⟨x₀, hx₀, h0⟩ := hT0' hc
          exact ⟨0, x₀, hx₀, h0, aD, a13⟩
        · obtain ⟨hc, -, -, -, -, a23, -, aD⟩ := ha1 rfl
          obtain ⟨x₀, hx₀, h0⟩ := hT0' hc
          exact ⟨1, x₀, hx₀, h0, aD, a23⟩
        · obtain ⟨hc, -, -, -, -, aD⟩ := ha2 rfl
          exact ⟨2, u, huv.inc_left, hc, aD.trans hD2, trivial⟩
        · exfalso
          obtain ⟨-, -, -, -, s, hs, hsk, -⟩ := ha3 rfl
          clear ha0 ha1 ha2 ha4
          omega
        · exfalso
          obtain ⟨-, -, -, -, s, hs, hsk, -⟩ := ha4 rfl
          clear ha0 ha1 ha2 ha3
          omega
      obtain ⟨q₀, x₀, hx₀, hs, hD, hdc⟩ := hfin
      have hex : ∀ q, q ≠ q₀ → ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
          (x : V(N.tree)) (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧
            CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
            (N.side f x ∩ W4.edgesAt t u).ncard = τ q ∧ N.HasPictureVia f A₀ P ∧
            (P.edgeData = D q ∧ Dc q P) := by
        intro q _
        fin_cases q
        · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ := R2.M.exists_member_sel h
            huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 0 0 _
            (.inl ⟨rfl, rfl, hk.1, rfl⟩)
          exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h7 rfl⟩
        · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -, h8, -, -⟩ := R2.M.exists_member_sel h
            huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 1 0 _
            (.inr (.inl ⟨rfl, rfl, hk.2, rfl⟩))
          exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h8 rfl⟩
        · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.M.exists_member_sel h huv hM hg
            hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 2 1 _
            (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
          exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6.trans hD2, trivial⟩
      obtain ⟨N, f, hN, hf, hpic, hq⟩ := W2.exists_members_family L h hm hM A₀ τ
        (fun q P ↦ P.edgeData = D q ∧ Dc q P) q₀ x₀ P₀ hx₀ hs hP₀ ⟨hD, hdc⟩ hex
      have hpicD : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
          (N q).tree.Inc (N q).edge.val x.val ∧
          ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = τ q ∧
          (N q).HasPictureVia (f q) A₀ P ∧ P.edgeData = D q := fun q ↦ by
        obtain ⟨x, P, h1, h2, h3, h4⟩ := hpic q
        exact ⟨x, P, h1, h2, h3, h4.1⟩
      refine ⟨3, N, f, ![1, 1, 4], fun q ↦ by fin_cases q <;> simp, hN, hf, hq, ?_,
        R2.cover_of_slots h huv hM hg hw A₀ hA₀ hr hndA hnd.le τ
        (fun q ↦ by fin_cases q <;> simp [τ]) _ N f hpic fun N' f' x' P' hN' hf' hx' hP' ↦ ?_⟩
      · have := R2.M11.balance h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hM' hk N hN f hf
          hpicD
        simpa [Fin.sum_univ_three] using this
      · obtain ⟨c, hb0, hb1, hb2, hb3, hb4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
          e₁ e₂ e₃ he hφ N' hN' f' hf' x' hx' hP'
        fin_cases c
        · obtain ⟨hc, -, -, -, b13, -, -, bD⟩ := hb0 rfl
          refine ⟨0, iff_of_false hc (by simp [τ]), fun x P hx hτx hP hS ↦
            ⟨hS.1.trans bD.symm, hinv (N 0) N' (hN 0) hN' (f 0) (hf 0) f' hf' x hx x' hx' hP hP' ?_
              (hS.1.trans bD.symm) (fun _ ↦ .inl ⟨hS.2, b13⟩) fun h1 ↦ ?_⟩⟩
          · rw [hτx]; exact iff_of_false (by simp [τ]) hc
          · rw [hτx] at h1; simp [τ] at h1
        · obtain ⟨hc, -, -, -, -, b23, -, bD⟩ := hb1 rfl
          refine ⟨1, iff_of_false hc (by simp [τ]), fun x P hx hτx hP hS ↦
            ⟨hS.1.trans bD.symm, hinv (N 1) N' (hN 1) hN' (f 1) (hf 1) f' hf' x hx x' hx' hP hP' ?_
              (hS.1.trans bD.symm) (fun _ ↦ .inr ⟨hS.2, b23⟩) fun h1 ↦ ?_⟩⟩
          · rw [hτx]; exact iff_of_false (by simp [τ]) hc
          · rw [hτx] at h1; simp [τ] at h1
        · obtain ⟨hc, -, -, -, -, bD⟩ := hb2 rfl
          refine ⟨2, iff_of_true hc (by simp [τ]), fun x P hx hτx hP hS ↦
            ⟨hS.1.trans (bD.trans hD2).symm, hinv (N 2) N' (hN 2) hN' (f 2) (hf 2) f' hf' x hx x'
              hx' hP hP' ?_ (hS.1.trans (bD.trans hD2).symm) (fun h1 ↦ ?_)
              fun _ ↦ .inr (.inr ?_)⟩⟩
          · rw [hτx]; exact iff_of_true (by simp [τ]) hc
          · rw [hτx] at h1; simp [τ] at h1
          · rw [hS.1]; simp [D]
        · exfalso
          obtain ⟨-, -, -, -, s, hs, hsk, -⟩ := hb3 rfl
          clear hb0 hb1 hb2 hb4
          omega
        · exfalso
          obtain ⟨-, -, -, -, s, hs, hsk, -⟩ := hb4 rfl
          clear hb0 hb1 hb2 hb3
          omega
    · -- Case {w2-r2-nd3-M-1k}
      exact key1k e₁ e₂ he hφ hM' ⟨h1, h2⟩
    · -- Case {w2-r2-nd3-M-1k} with `e₁`, `e₂` exchanged
      exact key1k e₂ e₁ ⟨Ne.symm he.1, he.2.2, he.2.1⟩
        ⟨hφ.1.symm, fun h' ↦ hφ.2 (hφ.1.symm.trans h')⟩ (by omega) ⟨h2, h1⟩
    · -- Case {w2-r2-nd3-M-kk}
      have hk : 2 ≤ M₀.edgeIndex e₁.val ∧ 2 ≤ M₀.edgeIndex e₂.val := ⟨h1, h2⟩
      let τ : Fin 3 → ℕ := ![1, 1, 1]
      let D : Fin 3 → Multiset (ℕ × Fin m) :=
        ![{(M₀.edgeIndex e₁.val - 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)},
          {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)},
          {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}]
      let Dc : Fin 3 → LocalPicture M₀ A₀ m → Prop :=
        ![fun P ↦ P.edgesAt (P.attach e₂) = {(M₀.edgeIndex e₂.val, ℓ e₂.val)},
          fun P ↦ P.edgesAt (P.attach e₁) = {(M₀.edgeIndex e₁.val, ℓ e₁.val)}, fun _ ↦ True]
      have hD0 : ∀ s : ℕ, s + M₀.edgeIndex e₂.val = M₀.edgeIndex e₃.val →
          ({(s, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)} : Multiset (ℕ × Fin m)) = D 0 := by
        intro s hs
        change _ = {(M₀.edgeIndex e₁.val - 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)}
        rw [show s = M₀.edgeIndex e₁.val - 1 by omega]
      have hD1 : ∀ s : ℕ, M₀.edgeIndex e₁.val + s = M₀.edgeIndex e₃.val →
          ({(M₀.edgeIndex e₁.val, ℓ e₁.val), (s, ℓ e₂.val)} : Multiset (ℕ × Fin m)) = D 1 := by
        intro s hs
        change _ = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)}
        rw [show s = M₀.edgeIndex e₂.val - 1 by omega]
      have hfin : ∃ q₀ : Fin 3,
          ((CompatibleMember.self L h hm).side (Iso.refl M₀) u ∩ W4.edgesAt t u).ncard = τ q₀ ∧
            P₀.edgeData = D q₀ ∧ Dc q₀ P₀ := by
        obtain ⟨c, ha0, ha1, ha2, ha3, ha4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
          e₁ e₂ e₃ he hφ _ hN₀ _ hf₀ u huv.inc_left hP₀
        fin_cases c
        · exfalso
          obtain ⟨-, hk1, -⟩ := ha0 rfl
          clear ha1 ha2 ha3 ha4
          omega
        · exfalso
          obtain ⟨-, hk2, -⟩ := ha1 rfl
          clear ha0 ha2 ha3 ha4
          omega
        · obtain ⟨hc, -, -, -, -, aD⟩ := ha2 rfl
          exact ⟨2, hc, aD, trivial⟩
        · obtain ⟨hc, -, -, -, s, -, hsk, -, aE2, -, aD⟩ := ha3 rfl
          exact ⟨0, hc, aD.trans (hD0 s hsk), aE2⟩
        · obtain ⟨hc, -, -, -, s, -, hsk, aE1, -, -, aD⟩ := ha4 rfl
          exact ⟨1, hc, aD.trans (hD1 s hsk), aE1⟩
      obtain ⟨q₀, hs, hD, hdc⟩ := hfin
      have hex : ∀ q, q ≠ q₀ → ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
          (x : V(N.tree)) (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧
            CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
            (N.side f x ∩ W4.edgesAt t u).ncard = τ q ∧ N.HasPictureVia f A₀ P ∧
            (P.edgeData = D q ∧ Dc q P) := by
        intro q _
        fin_cases q
        · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -, -, h9, -⟩ := R2.M.exists_member_sel h
            huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 3 1 _
            (.inr (.inr (.inr (.inl ⟨rfl, rfl, hk.1, rfl⟩))))
          exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h9 rfl⟩
        · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -, -, -, h10⟩ := R2.M.exists_member_sel h
            huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 4 1 _
            (.inr (.inr (.inr (.inr ⟨rfl, rfl, hk.2, rfl⟩))))
          exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h10 rfl⟩
        · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.M.exists_member_sel h huv hM hg
            hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 2 1 _
            (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
          exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, trivial⟩
      obtain ⟨N, f, hN, hf, hpic, hq⟩ := W2.exists_members_family L h hm hM A₀ τ
        (fun q P ↦ P.edgeData = D q ∧ Dc q P) q₀ u P₀ huv.inc_left hs hP₀ ⟨hD, hdc⟩ hex
      have hpicD : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
          (N q).tree.Inc (N q).edge.val x.val ∧
          ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = τ q ∧
          (N q).HasPictureVia (f q) A₀ P ∧ P.edgeData = D q := fun q ↦ by
        obtain ⟨x, P, h1, h2, h3, h4⟩ := hpic q
        exact ⟨x, P, h1, h2, h3, h4.1⟩
      let K : Fin 3 → ℕ := ![M₀.edgeIndex e₁.val - 1, M₀.edgeIndex e₂.val - 1,
        M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val]
      refine ⟨3, N, f, K, fun q ↦ ?_, hN, hf, hq, ?_,
        R2.cover_of_slots h huv hM hg hw A₀ hA₀ hr hndA hnd.le τ
        (fun q ↦ by fin_cases q <;> simp [τ]) _ N f hpic fun N' f' x' P' hN' hf' hx' hP' ↦ ?_⟩
      · fin_cases q <;> simp [K] <;> omega
      · have := R2.Mkk.balance h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hM' hk N hN f hf
          hpicD
        have hc1 : ((M₀.edgeIndex e₁.val - 1 : ℕ) : ℝ) = (M₀.edgeIndex e₁.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hc2 : ((M₀.edgeIndex e₂.val - 1 : ℕ) : ℝ) = (M₀.edgeIndex e₂.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hK : ∀ q, ((K q : ℕ) : ℝ) = (![(M₀.edgeIndex e₁.val : ℝ) - 1,
            (M₀.edgeIndex e₂.val : ℝ) - 1, (M₀.edgeIndex e₁.val : ℝ) + M₀.edgeIndex e₂.val] :
              Fin 3 → ℝ) q := by
          intro q
          fin_cases q <;> simp [K, hc1, hc2]
        rw [Finset.sum_congr rfl fun q _ ↦ by rw [hK q]]
        exact this
      · obtain ⟨c, hb0, hb1, hb2, hb3, hb4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
          e₁ e₂ e₃ he hφ N' hN' f' hf' x' hx' hP'
        fin_cases c
        · exfalso
          obtain ⟨-, hk1, -⟩ := hb0 rfl
          clear hb1 hb2 hb3 hb4
          omega
        · exfalso
          obtain ⟨-, hk2, -⟩ := hb1 rfl
          clear hb0 hb2 hb3 hb4
          omega
        · obtain ⟨hc, -, -, -, -, bD⟩ := hb2 rfl
          refine ⟨2, iff_of_true hc (by simp [τ]), fun x P hx hτx hP hS ↦
            ⟨hS.1.trans bD.symm, hinv (N 2) N' (hN 2) hN' (f 2) (hf 2) f' hf' x hx x' hx' hP hP' ?_
              (hS.1.trans bD.symm) (fun h1 ↦ ?_) fun _ ↦ .inr (.inr ?_)⟩⟩
          · rw [hτx]; exact iff_of_true (by simp [τ]) hc
          · rw [hτx] at h1; simp [τ] at h1
          · rw [hS.1]; simp [D]
        · obtain ⟨hc, -, -, -, s, -, hsk, -, bE2, -, bD⟩ := hb3 rfl
          refine ⟨0, iff_of_true hc (by simp [τ]), fun x P hx hτx hP hS ↦
            ⟨hS.1.trans (bD.trans (hD0 s hsk)).symm, hinv (N 0) N' (hN 0) hN' (f 0) (hf 0) f' hf'
              x hx x' hx' hP hP' ?_ (hS.1.trans (bD.trans (hD0 s hsk)).symm) (fun h1 ↦ ?_)
              fun _ ↦ .inl ⟨hS.2, bE2⟩⟩⟩
          · rw [hτx]; exact iff_of_true (by simp [τ]) hc
          · rw [hτx] at h1; simp [τ] at h1
        · obtain ⟨hc, -, -, -, s, -, hsk, bE1, -, -, bD⟩ := hb4 rfl
          refine ⟨1, iff_of_true hc (by simp [τ]), fun x P hx hτx hP hS ↦
            ⟨hS.1.trans (bD.trans (hD1 s hsk)).symm, hinv (N 1) N' (hN 1) hN' (f 1) (hf 1) f' hf'
              x hx x' hx' hP hP' ?_ (hS.1.trans (bD.trans (hD1 s hsk)).symm) (fun h1 ↦ ?_)
              fun _ ↦ .inr (.inl ⟨hS.2, bE1⟩)⟩⟩
          · rw [hτx]; exact iff_of_true (by simp [τ]) hc
          · rw [hτx] at h1; simp [τ] at h1
  · -- Case {w2-r2-nd3-P}: `k₃ = k₁ + k₂ + 1`
    have hP' : M₀.edgeIndex e₃.val = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val + 1 := by omega
    have hinv := fun (q : CompatibleMember L M₀) ↦ R2.nd3_inv h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hφ (.inr hP') q
    let τ : Fin 3 → ℕ := ![1, 1, 1]
    let D : Fin 3 → Multiset (ℕ × Fin m) :=
      ![{(M₀.edgeIndex e₁.val + 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)},
        {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}]
    let Dc : Fin 3 → LocalPicture M₀ A₀ m → Prop :=
      ![fun P ↦ P.edgesAt (P.attach e₂) = {(M₀.edgeIndex e₂.val, ℓ e₂.val)},
        fun P ↦ P.edgesAt (P.attach e₁) = {(M₀.edgeIndex e₁.val, ℓ e₁.val)}, fun _ ↦ True]
    have hD0 : ∀ s : ℕ, s + M₀.edgeIndex e₂.val = M₀.edgeIndex e₃.val →
        ({(s, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)} : Multiset (ℕ × Fin m)) = D 0 := by
      intro s hs
      change _ = {(M₀.edgeIndex e₁.val + 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)}
      rw [show s = M₀.edgeIndex e₁.val + 1 by omega]
    have hD1 : ∀ s : ℕ, M₀.edgeIndex e₁.val + s = M₀.edgeIndex e₃.val →
        ({(M₀.edgeIndex e₁.val, ℓ e₁.val), (s, ℓ e₂.val)} : Multiset (ℕ × Fin m)) = D 1 := by
      intro s hs
      change _ = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val + 1, ℓ e₂.val)}
      rw [show s = M₀.edgeIndex e₂.val + 1 by omega]
    have hfin : ∃ q₀ : Fin 3,
        ((CompatibleMember.self L h hm).side (Iso.refl M₀) u ∩ W4.edgesAt t u).ncard = τ q₀ ∧
          P₀.edgeData = D q₀ ∧ Dc q₀ P₀ := by
      obtain ⟨c, ha0, ha1, ha2, ha3, ha4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
        e₁ e₂ e₃ he hφ _ hN₀ _ hf₀ u huv.inc_left hP₀
      fin_cases c
      · exfalso
        obtain ⟨-, -, hk23, -⟩ := ha0 rfl
        clear ha1 ha2 ha3 ha4
        have := hpos e₁.val
        omega
      · exfalso
        obtain ⟨-, -, hk13, -⟩ := ha1 rfl
        clear ha0 ha2 ha3 ha4
        have := hpos e₂.val
        omega
      · obtain ⟨hc, -, -, -, -, aD⟩ := ha2 rfl
        exact ⟨2, hc, aD, trivial⟩
      · obtain ⟨hc, -, -, -, s, -, hsk, -, aE2, -, aD⟩ := ha3 rfl
        exact ⟨0, hc, aD.trans (hD0 s hsk), aE2⟩
      · obtain ⟨hc, -, -, -, s, -, hsk, aE1, -, -, aD⟩ := ha4 rfl
        exact ⟨1, hc, aD.trans (hD1 s hsk), aE1⟩
    obtain ⟨q₀, hs, hD, hdc⟩ := hfin
    have hex : ∀ q, q ≠ q₀ → ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
        (x : V(N.tree)) (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧
          CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
          (N.side f x ∩ W4.edgesAt t u).ncard = τ q ∧ N.HasPictureVia f A₀ P ∧
          (P.edgeData = D q ∧ Dc q P) := by
      intro q _
      fin_cases q
      · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h7, -⟩ := R2.P.exists_member_sel h huv hM
          hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hP' 0 1 _ (.inl ⟨rfl, rfl, rfl⟩)
        exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h7 rfl⟩
      · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -, h8⟩ := R2.P.exists_member_sel h huv hM
          hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hP' 1 1 _ (.inr (.inl ⟨rfl, rfl, rfl⟩))
        exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h8 rfl⟩
      · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.P.exists_member_sel h huv hM hg hH
          hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hP' 2 1 _ (.inr (.inr ⟨rfl, rfl, rfl⟩))
        exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, trivial⟩
    obtain ⟨N, f, hN, hf, hpic, hq⟩ := W2.exists_members_family L h hm hM A₀ τ
      (fun q P ↦ P.edgeData = D q ∧ Dc q P) q₀ u P₀ huv.inc_left hs hP₀ ⟨hD, hdc⟩ hex
    have hpicD : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
        (N q).tree.Inc (N q).edge.val x.val ∧ ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = τ q ∧
        (N q).HasPictureVia (f q) A₀ P ∧ P.edgeData = D q := fun q ↦ by
      obtain ⟨x, P, h1, h2, h3, h4⟩ := hpic q
      exact ⟨x, P, h1, h2, h3, h4.1⟩
    let K : Fin 3 → ℕ := ![M₀.edgeIndex e₁.val + 1, M₀.edgeIndex e₂.val + 1,
      M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val]
    have p1 := hpos e₁.val
    refine ⟨3, N, f, K, fun q ↦ ?_, hN, hf, hq, ?_,
      R2.cover_of_slots h huv hM hg hw A₀ hA₀ hr hndA hnd.le τ
      (fun q ↦ by fin_cases q <;> simp [τ]) _ N f hpic fun N' f' x' P' hN' hf' hx' hPic ↦ ?_⟩
    · fin_cases q <;> simp [K]
      omega
    · have := R2.P.balance h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hP' N hN f hf hpicD
      have hK : ∀ q, ((K q : ℕ) : ℝ) = (![(M₀.edgeIndex e₁.val : ℝ) + 1,
          (M₀.edgeIndex e₂.val : ℝ) + 1, (M₀.edgeIndex e₁.val : ℝ) + M₀.edgeIndex e₂.val] :
            Fin 3 → ℝ) q := by
        intro q
        fin_cases q <;> simp [K]
      rw [Finset.sum_congr rfl fun q _ ↦ by rw [hK q]]
      exact this
    · obtain ⟨c, hb0, hb1, hb2, hb3, hb4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
        e₁ e₂ e₃ he hφ N' hN' f' hf' x' hx' hPic
      fin_cases c
      · exfalso
        obtain ⟨-, -, hk23, -⟩ := hb0 rfl
        clear hb1 hb2 hb3 hb4
        omega
      · exfalso
        obtain ⟨-, -, hk13, -⟩ := hb1 rfl
        clear hb0 hb2 hb3 hb4
        have := hpos e₂.val
        omega
      · obtain ⟨hc, -, -, -, -, bD⟩ := hb2 rfl
        refine ⟨2, iff_of_true hc (by simp [τ]), fun x P hx hτx hP hS ↦
          ⟨hS.1.trans bD.symm, hinv (N 2) N' (hN 2) hN' (f 2) (hf 2) f' hf' x hx x' hx' hP hPic ?_
            (hS.1.trans bD.symm) (fun h1 ↦ ?_) fun _ ↦ .inr (.inr ?_)⟩⟩
        · rw [hτx]; exact iff_of_true (by simp [τ]) hc
        · rw [hτx] at h1; simp [τ] at h1
        · rw [hS.1]; simp [D]
      · obtain ⟨hc, -, -, -, s, -, hsk, -, bE2, -, bD⟩ := hb3 rfl
        refine ⟨0, iff_of_true hc (by simp [τ]), fun x P hx hτx hP hS ↦
          ⟨hS.1.trans (bD.trans (hD0 s hsk)).symm, hinv (N 0) N' (hN 0) hN' (f 0) (hf 0) f' hf'
            x hx x' hx' hP hPic ?_ (hS.1.trans (bD.trans (hD0 s hsk)).symm) (fun h1 ↦ ?_)
            fun _ ↦ .inl ⟨hS.2, bE2⟩⟩⟩
        · rw [hτx]; exact iff_of_true (by simp [τ]) hc
        · rw [hτx] at h1; simp [τ] at h1
      · obtain ⟨hc, -, -, -, s, -, hsk, bE1, -, -, bD⟩ := hb4 rfl
        refine ⟨1, iff_of_true hc (by simp [τ]), fun x P hx hτx hP hS ↦
          ⟨hS.1.trans (bD.trans (hD1 s hsk)).symm, hinv (N 1) N' (hN 1) hN' (f 1) (hf 1) f' hf'
            x hx x' hx' hP hPic ?_ (hS.1.trans (bD.trans (hD1 s hsk)).symm) (fun h1 ↦ ?_)
            fun _ ↦ .inr (.inl ⟨hS.2, bE1⟩)⟩⟩
        · rw [hτx]; exact iff_of_true (by simp [τ]) hc
        · rw [hτx] at h1; simp [τ] at h1

/-- DV19, §6.7, Case {w2-r1} (L4087–4230): at a vertex `C₀` above `w₀` with `r₀(C₀) = 1`, the
picture of a member is one of two (`X ≠ Y`), and it is `X` exactly when the vertex `C̃` above
`C₀` with `r = 1` lies over the end that gets a fixed edge `ε` at `w₀` (`R1.Nd2.picture_pos`,
`R1.Nd3.picture_pos`). -/
theorem R1.exists_position (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (C₀ : V(M₀.graph)) (hC₀ : M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r C₀ = 1) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges C₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) :
    ∃ (ε : E(T.contract {t.val})) (X Y : Multiset (ℕ × Fin m)), ε ∈ W4.edgesAt t u ∧ X ≠ Y ∧
      ∀ (N : CompatibleMember L M₀), N.datum.InPStar g M₀ → ∀ f : M₀.Iso N.limit,
        CompatibleVia L N.labelling f → ∀ P : LocalPicture M₀ C₀ m, N.HasPictureVia f C₀ P →
          (P.edgeData = X ∨ P.edgeData = Y) ∧
          ∃ B : V(N.datum.graph), N.limit.ContractsTo N.datum B (f.toGraphIso.vertexEquiv C₀) ∧
            N.datum.toDTMorphism.r B = 1 ∧
            N.tree.Inc N.edge.val (N.datum.toDTMorphism.vertexMap B).val ∧
            (P.edgeData = X ↔ ε ∈ N.side f (N.datum.toDTMorphism.vertexMap B)) := by
  have hat : ∀ e : M₀.graph.ndEdges C₀.val, M₀.toDTMorphism.edgeMap e ∈ W4.edgesAt t u := by
    intro e
    have := M₀.toDTMorphism.map_inc e.prop.1
    rw [hC₀] at this
    exact this
  have hend : ∀ N : CompatibleMember L M₀, ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val := by
    intro N
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, hab.inc_left⟩
  rcases R1.exists_edges h huv hM hg hH hw C₀ hC₀ hr with
    ⟨hnd, e₁, e₂, e₃, he, hφ⟩ | ⟨hnd, e₂, e₃, hφ, hk⟩
  · refine ⟨M₀.toDTMorphism.edgeMap e₁, {(M₀.edgeIndex e₃.val, ℓ e₃.val)},
      {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)}, hat e₁, fun h' ↦ ?_,
      fun N hN f hf P hP ↦ ?_⟩
    · have := congrArg Multiset.card h'
      simp at this
    · obtain ⟨x, hx⟩ := hend N
      exact (R1.Nd3.picture_pos h huv hM hg hw C₀ hC₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N hN f hf x hx
        hP).2
  · refine ⟨M₀.toDTMorphism.edgeMap e₂, {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
      {(M₀.edgeIndex e₂.val, ℓ e₂.val)}, hat e₂, by simp, fun N hN f hf P hP ↦ ?_⟩
    obtain ⟨x, hx⟩ := hend N
    exact (R1.Nd2.picture_pos h huv hM hg hw C₀ hC₀ hr hnd ℓ hℓ e₂ e₃ hφ hk N hN f hf x hx hP).2

/-- DV19, §6.7, Case {w2-r1} (L4230: "`φ^(q)(Ã) ≠ φ^(q)(B̃)` because `ch u = ch v = 1`"). Two
vertices with `r = 1` above the two vertices `A₀ ≠ B₀` of `G₀` lie over different ends of the
contracted edge: both ends get one edge at `w₀`, so the change there is at most `1`. -/
theorem R1.vertexMap_ne (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {A₀ B₀ : V(M₀.graph)} (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hAB : A₀ ≠ B₀) (hr : M₀.toDTMorphism.r A₀ = 1) {L : M.Labelling m m}
    (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) {A B : V(N.datum.graph)}
    (hA : N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀))
    (hB : N.limit.ContractsTo N.datum B (f.toGraphIso.vertexEquiv B₀))
    (hrA : N.datum.toDTMorphism.r A = 1) (hrB : N.datum.toDTMorphism.r B = 1)
    (hz : N.tree.Inc N.edge.val (N.datum.toDTMorphism.vertexMap A).val) :
    N.datum.toDTMorphism.vertexMap A ≠ N.datum.toDTMorphism.vertexMap B := by
  intro hAB'
  have hne : A ≠ B := by
    rintro rfl
    have h1 := (N.isLimit.contractsTo_iff_below_eq A _).mp hA
    have h2 := (N.isLimit.contractsTo_iff_below_eq A _).mp hB
    exact hAB (f.toGraphIso.vertexEquiv.injective (Subtype.ext (h1.symm.trans h2)))
  have hch := W2.r_add_r_le_change N.datum hne hAB'
  have hcm := hN.1.2.2.1 (N.datum.toDTMorphism.vertexMap A)
  unfold DTMorphism.IsChangeMinimalAt at hcm
  have h1 := R1.ncard_side_eq_one h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ N hN f hf _ hz hP
  have hdeg := one_add_ncard_side_le_degree (u := u) N f _ hz
  rw [hrA, hrB] at hch
  change N.datum.toDTMorphism.change _ + (N.tree.degree _ : ℤ) = 3 at hcm
  omega

/-- DV19, §6.7, Case {w2-r1} (L4230: "`φ^(q)(Ã)` determines the gluing datum"). Two members
whose pictures at `A₀` differ have different pictures at `B₀`: in each member `Ã` and `B̃` lie
over different ends (`R1.vertexMap_ne`), and the end of `Ã` fixes both pictures
(`R1.exists_position`). -/
theorem R1.edgeData_ne (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {A₀ B₀ : V(M₀.graph)} (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hB₀ : M₀.toDTMorphism.vertexMap B₀ = contractVertex {t.val} u) (hAB : A₀ ≠ B₀)
    (hrA : M₀.toDTMorphism.r A₀ = 1) (hrB : M₀.toDTMorphism.r B₀ = 1) {L : M.Labelling m m}
    (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ C₀ : V(M₀.graph), ∀ e ∈ M₀.graph.ndEdges C₀.val, ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (f' : M₀.Iso N'.limit) (hf : CompatibleVia L N.labelling f)
    (hf' : CompatibleVia L N'.labelling f') {P P' : LocalPicture M₀ A₀ m}
    {Q Q' : LocalPicture M₀ B₀ m} (hP : N.HasPictureVia f A₀ P) (hP' : N'.HasPictureVia f' A₀ P')
    (hQ : N.HasPictureVia f B₀ Q) (hQ' : N'.HasPictureVia f' B₀ Q')
    (hne : P.edgeData ≠ P'.edgeData) : Q.edgeData ≠ Q'.edgeData := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  obtain ⟨εA, XA, YA, hεA, hXYA, hposA⟩ :=
    R1.exists_position h huv hM hg hH hw A₀ hA₀ hrA ℓ (hℓ A₀)
  obtain ⟨εB, XB, YB, hεB, hXYB, hposB⟩ :=
    R1.exists_position h huv hM hg hH hw B₀ hB₀ hrB ℓ (hℓ B₀)
  -- in each member: `Q = X_B ↔ (P = X_A ↔ ε_A ≠ ε_B)`
  have rel : ∀ (N : CompatibleMember L M₀), N.datum.InPStar g M₀ → ∀ f : M₀.Iso N.limit,
      CompatibleVia L N.labelling f → ∀ (P : LocalPicture M₀ A₀ m) (Q : LocalPicture M₀ B₀ m),
      N.HasPictureVia f A₀ P → N.HasPictureVia f B₀ Q →
        (Q.edgeData = XB ↔ (P.edgeData = XA ↔ εA ≠ εB)) := by
    intro N hN f hf P Q hP hQ
    have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
    obtain ⟨-, BA, hBA, hrBA, hzA, hiffA⟩ := hposA N hN f hf P hP
    obtain ⟨-, BB, hBB, hrBB, hzB, hiffB⟩ := hposB N hN f hf Q hQ
    have hne' := R1.vertexMap_ne h huv hM hg hH hw hA₀ hAB hrA ℓ (hℓ A₀) N hN f hf hP hBA hBB
      hrBA hrBB hzA
    obtain ⟨y, hy⟩ := hzA
    have hzBy : (N.datum.toDTMorphism.vertexMap BB).val = y :=
      (hzB.eq_or_eq_of_isLink hy).resolve_left fun h' ↦ hne' (Subtype.ext h'.symm)
    have hxy : N.tree.IsLink N.edge.val (N.datum.toDTMorphism.vertexMap BA).val
        (N.datum.toDTMorphism.vertexMap BB).val := by rw [hzBy]; exact hy
    have h1 := R1.ncard_side_eq_one h huv hM hg hH hw A₀ hA₀ hrA ℓ (hℓ A₀) N hN f hf _
      hxy.inc_left hP
    obtain ⟨s₀, hs₀⟩ := Set.ncard_eq_one.mp h1
    have hmem : ∀ s ∈ W4.edgesAt t u,
        (s ∈ N.side f (N.datum.toDTMorphism.vertexMap BA) ↔ s = s₀) := fun s hs ↦ by
      rw [← Set.mem_singleton_iff, ← hs₀]
      exact ⟨fun h' ↦ ⟨h', hs⟩, fun h' ↦ h'.1⟩
    have hs₀E : s₀ ∈ W4.edgesAt t u := by
      have : s₀ ∈ N.side f (N.datum.toDTMorphism.vertexMap BA) ∩ W4.edgesAt t u := by
        rw [hs₀]; exact Set.mem_singleton s₀
      exact this.2
    rw [hiffB, hiffA, N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy hεB, hmem εA hεA,
      hmem εB hεB]
    by_cases hAB' : εA = εB
    · subst hAB'
      exact ⟨fun h1 ↦ ⟨fun h2 ↦ absurd h2 h1, fun h2 ↦ absurd rfl h2⟩,
        fun h1 h2 ↦ absurd rfl (h1.mp h2)⟩
    · rcases (inc_iff_of_degree_two hw hεA hεB hAB' s₀).mp hs₀E with h0 | h0
      · rw [← h0] at hAB' ⊢
        exact ⟨fun _ ↦ ⟨fun _ ↦ hAB', fun _ ↦ rfl⟩, fun _ h' ↦ hAB' h'.symm⟩
      · rw [← h0] at hAB' ⊢
        exact ⟨fun h' ↦ absurd rfl h', fun h' ↦ absurd (h'.mpr hAB') hAB'⟩
  have rN := rel N hN f hf P Q hP hQ
  have rN' := rel N' hN' f' hf' P' Q' hP' hQ'
  obtain ⟨hPA, -⟩ := hposA N hN f hf P hP
  obtain ⟨hP'A, -⟩ := hposA N' hN' f' hf' P' hP'
  have hPP : P.edgeData = XA ↔ ¬ P'.edgeData = XA := by
    rcases hPA with h1 | h1 <;> rcases hP'A with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]
      exact ⟨fun _ h' ↦ hXYA h'.symm, fun _ ↦ rfl⟩
    · rw [h1, h2]
      exact ⟨fun h' ↦ absurd h' (Ne.symm hXYA), fun h' ↦ absurd rfl h'⟩
    · exact absurd (h1.trans h2.symm) hne
  intro hQQ
  rw [hQQ] at rN
  tauto

/-- DV19, §6.7, Case {w2-r1} assembled (L4087–4237): Lemma 83 (in the form `balancing_self`)
when two vertices `A₀ ≠ B₀` above `w₀` have `r₀ = 1`. A second member has the other picture at
`A₀` (`members_exist`), hence the other picture at `B₀` (`R1.edgeData_ne`), and Eq. (10)
(`R1.balance`) gives `det A_M + det A^(2) = 0`. Every member has the picture at `A₀` of one of the
two, and then its picture at `B₀` too (`R1.edgeData_ne` with `A₀`, `B₀` exchanged). -/
theorem R1.members_self (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (L : M.Labelling m m)
    {A₀ B₀ : V(M₀.graph)} (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hB₀ : M₀.toDTMorphism.vertexMap B₀ = contractVertex {t.val} u) (hAB : A₀ ≠ B₀)
    (hrA : M₀.toDTMorphism.r A₀ = 1) (hrB : M₀.toDTMorphism.r B₀ = 1) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit)
      (K : Fin r → ℕ), (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧
      (∀ q, CompatibleVia L (N q).labelling (f q)) ∧ (∃ q, Nonempty ((N q).datum.Iso M)) ∧
      ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 ∧
      ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit), N'.datum.InPStar g M₀ →
        CompatibleVia L N'.labelling f' → ∃ (q : Fin r) (x : V((N q).tree)) (x' : V(N'.tree)),
          (N q).tree.Inc (N q).edge.val x.val ∧ N'.tree.Inc N'.edge.val x'.val ∧
          (N q).side (f q) x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u ∧
          ∀ (B : V(M₀.graph)), M₀.toDTMorphism.vertexMap B = contractVertex {t.val} u →
            1 ≤ M₀.toDTMorphism.r B → ∃ (P P' : LocalPicture M₀ B m),
              (N q).HasPictureVia (f q) B P ∧ N'.HasPictureVia f' B P' ∧
              P.edgeData = P'.edgeData ∧
              (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
              ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε) := by
  classical
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1 := by omega
  have hN₀ : (CompatibleMember.self L h hm).datum.InPStar g M₀ :=
    InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩
  have hf₀ : CompatibleVia L (CompatibleMember.self L h hm).labelling (Iso.refl M₀) :=
    CompatibleVia.refl L
  obtain ⟨ℓ, hℓ⟩ := exists_labels h hM hg L
  have hnd3 : ∀ C₀ : V(M₀.graph), M₀.graph.ndDegree C₀.val ≤ 3 := fun C₀ ↦ by
    have h1 := h.ndDegree_mem hM hg hH' C₀
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    omega
  have hndA := not_isDanglingVertex_of_r_ne_zero h huv hM hg hA₀ (by omega)
  have hndB := not_isDanglingVertex_of_r_ne_zero h huv hM hg hB₀ (by omega)
  obtain ⟨P₀, hP₀⟩ := exists_hasPictureVia_of_r_le_two h huv hM hg A₀ hA₀ (by omega) hndA
    (hnd3 A₀) (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀)
  -- a member with the other picture at `A₀`
  obtain ⟨D', hD'ne, hex'⟩ : ∃ D' : Multiset (ℕ × Fin m), D' ≠ P₀.edgeData ∧
      ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
        (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧
          N.tree.Inc N.edge.val x.val ∧ (N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
          N.HasPictureVia f A₀ P ∧ P.edgeData = D' := by
    rcases R1.exists_edges h huv hM hg hH' hw A₀ hA₀ hrA with
      ⟨hnd, e₁, e₂, e₃, he, hφ⟩ | ⟨hnd, e₂, e₃, hφ, hk⟩
    · have hXY : ({(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)} :
          Multiset (ℕ × Fin m)) ≠ {(M₀.edgeIndex e₃.val, ℓ e₃.val)} := fun h' ↦ by
        have := congrArg Multiset.card h'
        simp at this
      rcases R1.Nd3.picture_cases h huv hM hg hw A₀ hA₀ hrA hnd ℓ (hℓ A₀) e₁ e₂ e₃ he hφ
          (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀) hf₀ u huv.inc_left hP₀ with
        ⟨-, hD⟩ | ⟨-, hD⟩
      · exact ⟨_, by rw [hD]; exact hXY, R1.Nd3.members_exist h huv hM hg hH hw A₀ hA₀ hrA hnd
          L ℓ (hℓ A₀) e₁ e₂ e₃ he hφ 1 _ (.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨_, by rw [hD]; exact hXY.symm, R1.Nd3.members_exist h huv hM hg hH hw A₀ hA₀ hrA
          hnd L ℓ (hℓ A₀) e₁ e₂ e₃ he hφ 1 _ (.inl ⟨rfl, rfl⟩)⟩
    · have hXY : ({(M₀.edgeIndex e₂.val, ℓ e₂.val)} : Multiset (ℕ × Fin m)) ≠
          {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)} := by simp
      rcases R1.Nd2.picture_cases h huv hM hg hw A₀ hA₀ hrA hnd ℓ (hℓ A₀) e₂ e₃ hφ hk
          (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀) hf₀ u huv.inc_left hP₀ with
        ⟨-, hD⟩ | ⟨-, hD⟩
      · exact ⟨_, by rw [hD]; exact hXY, R1.Nd2.members_exist h huv hM hg hH hw A₀ hA₀ hrA hnd
          L ℓ (hℓ A₀) e₂ e₃ hφ hk 1 _ (.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨_, by rw [hD]; exact hXY.symm, R1.Nd2.members_exist h huv hM hg hH hw A₀ hA₀ hrA
          hnd L ℓ (hℓ A₀) e₂ e₃ hφ hk 1 _ (.inl ⟨rfl, rfl⟩)⟩
  have hu1 := R1.ncard_side_eq_one h huv hM hg hH' hw A₀ hA₀ hrA ℓ (hℓ A₀)
    (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀) hf₀ u huv.inc_left hP₀
  obtain ⟨N, f, hN, hf, hpic, hq⟩ := W2.exists_members_family L h hm hM A₀ (fun _ ↦ 1)
    (fun q P ↦ P.edgeData = ![P₀.edgeData, D'] q) 0 u P₀ huv.inc_left hu1 hP₀ rfl fun q hq ↦ by
      fin_cases q
      · exact absurd rfl hq
      · exact hex'
  choose x P hx hn hP hD using hpic
  have hQex := fun q ↦ exists_hasPictureVia_of_r_le_two h huv hM hg B₀ hB₀ (by omega) hndB
    (hnd3 B₀) (N q) (hN q) (f q)
  choose Q hQ using hQex
  have hPne : (P 0).edgeData ≠ (P 1).edgeData := by
    rw [hD 0, hD 1]
    simpa using hD'ne.symm
  have hQne := R1.edgeData_ne h huv hM hg hH' hw hA₀ hB₀ hAB hrA hrB ℓ hℓ (N 0) (N 1) (hN 0)
    (hN 1) (f 0) (f 1) (hf 0) (hf 1) (hP 0) (hP 1) (hQ 0) (hQ 1) hPne
  refine ⟨2, N, f, fun _ ↦ 1, fun _ ↦ one_pos, hN, hf, hq, ?_, fun N' f' hN' hf' ↦ ?_⟩
  · have := R1.balance h huv hM hg hH hw A₀ B₀ hA₀ hB₀ hAB hrA hrB N hN f hf P hP Q hQ hPne hQne
    simpa using this
  -- the slot of a member `N'`: its picture at `A₀` is one of two, as are those of `N 0`, `N 1`
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  obtain ⟨x', y', hxy'⟩ := exists_isLink_of_mem_edgeSet N'.edge.prop
  obtain ⟨P', hP'⟩ := exists_hasPictureVia_of_r_le_two h huv hM hg A₀ hA₀ (by omega) hndA
    (hnd3 A₀) N' hN' f'
  obtain ⟨εA, XA, YA, -, -, hposA⟩ := R1.exists_position h huv hM hg hH' hw A₀ hA₀ hrA ℓ (hℓ A₀)
  obtain ⟨q, hqP⟩ : ∃ q, (P q).edgeData = P'.edgeData := by
    obtain ⟨h0, -⟩ := hposA _ (hN 0) _ (hf 0) _ (hP 0)
    obtain ⟨h1, -⟩ := hposA _ (hN 1) _ (hf 1) _ (hP 1)
    obtain ⟨h2, -⟩ := hposA N' hN' f' hf' P' hP'
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hPne
    · rcases h2 with h2 | h2
      · exact ⟨0, h0.trans h2.symm⟩
      · exact ⟨1, h1.trans h2.symm⟩
    · rcases h2 with h2 | h2
      · exact ⟨1, h1.trans h2.symm⟩
      · exact ⟨0, h0.trans h2.symm⟩
    · exact absurd (h0.trans h1.symm) hPne
  -- both ends of every member get one edge at `w₀`, so `N'` has an end with the side of `N q`
  have h1' := R1.ncard_side_eq_one h huv hM hg hH' hw A₀ hA₀ hrA ℓ (hℓ A₀) N' hN' f' hf'
    ⟨x', hxy'.left_mem⟩ hxy'.inc_left hP'
  obtain ⟨z, hz, hside⟩ := exists_side_eq h huv hg hcmM hw (N₁ := N q) (f₁ := f q)
    (x₁ := x q) (hn q).le N' hN'.1.2.2.1 f' ⟨x', hxy'.left_mem⟩ hxy'.inc_left
    (iff_of_true (hn q) h1')
  -- at a vertex with `r₀ = 1`, equal edge data give one position (`R1.nd3_inv`, `R1.nd2_inv`)
  have hinvR1 : ∀ (C₀ : V(M₀.graph)), M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u →
      M₀.toDTMorphism.r C₀ = 1 → ∀ (Q Q' : LocalPicture M₀ C₀ m),
      (N q).HasPictureVia (f q) C₀ Q → N'.HasPictureVia f' C₀ Q' → Q.edgeData = Q'.edgeData →
      (∀ ε ε', Q.attach ε = Q.attach ε' ↔ Q'.attach ε = Q'.attach ε') ∧
        ∀ ε, Q.edgesAt (Q.attach ε) = Q'.edgesAt (Q'.attach ε) := by
    intro C₀ hC₀ hrC Q Q' hQ hQ' hQQ
    rcases R1.exists_edges h huv hM hg hH' hw C₀ hC₀ hrC with
      ⟨hnd, e₁, e₂, e₃, he, hφ⟩ | ⟨hnd, e₂, e₃, hφ, hk⟩
    · exact R1.nd3_inv h huv hM hg hw C₀ hC₀ hrC hnd ℓ (hℓ C₀) e₁ e₂ e₃ he hφ (N q) N' (hN q)
        hN' (f q) (hf q) f' hf' (x q) (hx q) z hz hQ hQ' hQQ
    · exact R1.nd2_inv h huv hM hg hw C₀ hC₀ hrC hnd ℓ (hℓ C₀) e₂ e₃ hφ hk (N q) N' (hN q) hN'
        (f q) (hf q) f' hf' (x q) (hx q) z hz hQ hQ' hQQ
  refine ⟨q, x q, z, hx q, hz, hside.symm, fun B hB hrB1 ↦ ?_⟩
  by_cases hBA : B = A₀
  · -- at `A₀`, the pictures were matched
    subst hBA
    exact ⟨P q, P', hP q, hP', hqP, hinvR1 _ hB hrA _ _ (hP q) hP' hqP⟩
  by_cases hBB : B = B₀
  · -- at `B₀`, different pictures would give different pictures at `A₀` (`R1.edgeData_ne`)
    subst hBB
    obtain ⟨Q', hQ'⟩ := exists_hasPictureVia_of_r_le_two h huv hM hg B hB (by omega) hndB
      (hnd3 B) N' hN' f'
    have hQQ : (Q q).edgeData = Q'.edgeData := by
      by_contra hne
      exact R1.edgeData_ne h huv hM hg hH' hw hB₀ hA₀ (Ne.symm hAB) hrB hrA ℓ hℓ (N q) N'
        (hN q) hN' (f q) f' (hf q) hf' (hQ q) hQ' (hP q) hP' hne hqP
    exact ⟨Q q, Q', hQ q, hQ', hQQ, hinvR1 _ hB hrB _ _ (hQ q) hQ' hQQ⟩
  · -- every other vertex above `w₀` has `r₀ = 0`
    have := r_eq_zero_of_ne_of_ne h huv hM hg hw hA₀ hB₀ hB hAB hBA hBB hrA hrB
    omega

/-- DV19, §6.7, Case {w2-r2-nd2} assembled: Lemma 83 (in the form `balancing_self`) when the
vertex `A₀` above `w₀` has `r₀ = 2` and `nd = 2`. Its two non-dangling edges lie above different
edges (`R2.nd2_edgeMap_ne`), so Cardinality M is impossible (`R2.Nd2M.false`) and in Cardinality
P `det A_M = 0` (`R2.Nd2P.det_eq_zero`): `M` alone balances with `K = 1`, and every member has
its side and picture (`R2.Nd2P.picture_mem`). -/
theorem R2.nd2_members_self (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (L : M.Labelling m m)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 2) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit)
      (K : Fin r → ℕ), (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧
      (∀ q, CompatibleVia L (N q).labelling (f q)) ∧ (∃ q, Nonempty ((N q).datum.Iso M)) ∧
      ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 ∧
      ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit), N'.datum.InPStar g M₀ →
        CompatibleVia L N'.labelling f' → ∃ (q : Fin r) (x : V((N q).tree)) (x' : V(N'.tree)),
          (N q).tree.Inc (N q).edge.val x.val ∧ N'.tree.Inc N'.edge.val x'.val ∧
          (N q).side (f q) x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u ∧
          ∀ (B : V(M₀.graph)), M₀.toDTMorphism.vertexMap B = contractVertex {t.val} u →
            1 ≤ M₀.toDTMorphism.r B → ∃ (P P' : LocalPicture M₀ B m),
              (N q).HasPictureVia (f q) B P ∧ N'.HasPictureVia f' B P' ∧
              P.edgeData = P'.edgeData ∧
              (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
              ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε) := by
  classical
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1 := by omega
  have hN₀ : (CompatibleMember.self L h hm).datum.InPStar g M₀ :=
    InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩
  have hf₀ : CompatibleVia L (CompatibleMember.self L h hm).labelling (Iso.refl M₀) :=
    CompatibleVia.refl L
  obtain ⟨ℓ, hℓ⟩ := exists_labels h hM hg L
  obtain ⟨a, b, hab, hS⟩ := Set.ncard_eq_two.mp
    (show (M₀.graph.ndEdges A₀.val).ncard = 2 by rw [← ndDegree_eq_ncard_ndEdges, hnd])
  have ha : a ∈ M₀.graph.ndEdges A₀.val := by rw [hS]; exact Set.mem_insert _ _
  have hb : b ∈ M₀.graph.ndEdges A₀.val := by rw [hS]; exact Set.mem_insert_of_mem _ rfl
  let e₂ : M₀.graph.ndEdges A₀.val := ⟨a, ha⟩
  let e₃ : M₀.graph.ndEdges A₀.val := ⟨b, hb⟩
  have he : e₂ ≠ e₃ := fun h' ↦ hab (congrArg Subtype.val h')
  have hφ := R2.nd2_edgeMap_ne h huv hM hg hH hw A₀ hA₀ hr hnd L e₂ e₃ he
  have hndA := not_isDanglingVertex_of_r_ne_zero h huv hM hg hA₀ (by omega)
  -- Case {w2-r2-nd2-P}: `M` alone, with `det A_M = 0`; every member has `M`'s side and picture
  have hone : ∀ (a b : M₀.graph.ndEdges A₀.val),
      M₀.toDTMorphism.edgeMap a ≠ M₀.toDTMorphism.edgeMap b →
      M₀.edgeIndex b.val = M₀.edgeIndex a.val + 2 →
      ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit)
        (K : Fin r → ℕ), (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧
        (∀ q, CompatibleVia L (N q).labelling (f q)) ∧ (∃ q, Nonempty ((N q).datum.Iso M)) ∧
        ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 ∧
        ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit), N'.datum.InPStar g M₀ →
          CompatibleVia L N'.labelling f' → ∃ (q : Fin r) (x : V((N q).tree)) (x' : V(N'.tree)),
            (N q).tree.Inc (N q).edge.val x.val ∧ N'.tree.Inc N'.edge.val x'.val ∧
            (N q).side (f q) x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u ∧
            ∀ (B : V(M₀.graph)), M₀.toDTMorphism.vertexMap B = contractVertex {t.val} u →
              1 ≤ M₀.toDTMorphism.r B → ∃ (P P' : LocalPicture M₀ B m),
                (N q).HasPictureVia (f q) B P ∧ N'.HasPictureVia f' B P' ∧
                P.edgeData = P'.edgeData ∧
                (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
                ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε) := by
    intro a b hφ hk
    have h0 : L.matrix.det = 0 := R2.Nd2P.det_eq_zero h huv hM hg hH hw A₀ hA₀ hr hnd ℓ (hℓ A₀)
      a b hφ hk (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀) hf₀ u huv.inc_left
    obtain ⟨P₀, hP₀⟩ := exists_hasPictureVia_of_r_le_two h huv hM hg A₀ hA₀ hr.le hndA
      (by omega)
      (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀)
    have hpm := R2.Nd2P.picture_mem h huv hM hg hw A₀ hA₀ hr hnd ℓ (hℓ A₀) a b hφ hk
      (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀) hf₀ u huv.inc_left hP₀
    refine ⟨1, fun _ ↦ CompatibleMember.self L h hm, fun _ ↦ Iso.refl M₀, fun _ ↦ 1,
      fun _ ↦ one_pos, fun _ ↦ hN₀, fun _ ↦ hf₀, ⟨0, ⟨Iso.refl M⟩⟩, ?_,
      R2.cover_of_slots h huv hM hg hw A₀ hA₀ hr hndA (by omega) (fun _ ↦ 1) (fun _ ↦ le_rfl)
        (fun _ P ↦ P.edgeData = {(M₀.edgeIndex a.val + 1, ℓ a.val)}) _ _
        (fun _ ↦ ⟨u, P₀, huv.inc_left, hpm.1, hP₀, hpm.2⟩)
        fun N' f' x' P' hN' hf' hx' hP' ↦ ?_⟩
    · rw [Fin.sum_univ_one]
      change ((1 : ℕ) : ℝ) * L.matrix.det = 0
      rw [h0, mul_zero]
    · have := R2.Nd2P.picture_mem h huv hM hg hw A₀ hA₀ hr hnd ℓ (hℓ A₀) a b hφ hk N' hN' f' hf'
        x' hx' hP'
      exact ⟨0, iff_of_true this.1 rfl, fun x P hx _ hP hS ↦ ⟨hS.trans this.2.symm,
        R2.nd2P_inv h huv hM hg hw A₀ hA₀ hr hnd ℓ (hℓ A₀) a b hφ hk _ N' hN₀ hN' _ hf₀ f' hf' x hx
          x' hx' hP hP'⟩⟩
  rcases R2.nd2_cardinality h hM hg A₀ hr hnd e₂ e₃ he with hk | hk | hk
  · exact (R2.Nd2M.false h huv hM hg hH' hw A₀ hA₀ hr hnd e₂ e₃ hφ he hk).elim
  · exact hone e₂ e₃ hφ hk
  · exact hone e₃ e₂ (Ne.symm hφ) hk

/-- DV19, §6.7, Case {w2} assembled: Lemma 83 (in the form `balancing_self`) when `val w₀ = 2`,
with the slots: every member of `P*(M₀)` has, at an end of its contracted edge, the side at `w₀`
of a listed member, and the pictures of that member above the vertices with `r₀ ≥ 1` (the
hypotheses of `members_unique`). Since `ch w₀ = 2`, there is one vertex above `w₀` with `r₀ = 2`
(Cases {w2-r2-nd2}, {w2-r2-nd3}) or two with `r₀ = 1` (Case {w2-r1}). -/
theorem exists_members_slots (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (L : M.Labelling m m) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit)
      (K : Fin r → ℕ), (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧
      (∀ q, CompatibleVia L (N q).labelling (f q)) ∧ (∃ q, Nonempty ((N q).datum.Iso M)) ∧
      ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 ∧
      ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit), N'.datum.InPStar g M₀ →
        CompatibleVia L N'.labelling f' → ∃ (q : Fin r) (x : V((N q).tree)) (x' : V(N'.tree)),
          (N q).tree.Inc (N q).edge.val x.val ∧ N'.tree.Inc N'.edge.val x'.val ∧
          (N q).side (f q) x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u ∧
          ∀ (B : V(M₀.graph)), M₀.toDTMorphism.vertexMap B = contractVertex {t.val} u →
            1 ≤ M₀.toDTMorphism.r B → ∃ (P P' : LocalPicture M₀ B m),
              (N q).HasPictureVia (f q) B P ∧ N'.HasPictureVia f' B P' ∧
              P.edgeData = P'.edgeData ∧
              (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
              ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε) := by
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  rcases exists_r_cases h huv hM hg hw with ⟨A₀, hA₀, hr⟩ | ⟨A₀, B₀, hA₀, hB₀, hAB, hrA, hrB⟩
  · have hndA := not_isDanglingVertex_of_r_ne_zero h huv hM hg hA₀ (by omega)
    have h1 := h.ndDegree_mem hM hg hH' A₀
    have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph A₀.prop hndA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases (show M₀.graph.ndDegree A₀.val = 2 ∨ M₀.graph.ndDegree A₀.val = 3 by omega) with
      hnd | hnd
    · exact R2.nd2_members_self h huv hM hg hH hw L A₀ hA₀ hr hnd
    · exact R2.nd3_members_self h huv hM hg hH hw L A₀ hA₀ hr hnd
  · exact R1.members_self h huv hM hg hH hw L hA₀ hB₀ hAB hrA hrB

/-- DV19, §6.7, Case {w2} assembled: Lemma 83 (in the form `balancing_self`) when `val w₀ = 2`
(`exists_members_slots` without the slots). -/
theorem exists_members_self (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (L : M.Labelling m m) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (K : Fin r → ℕ),
      (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧ (∃ q, Nonempty ((N q).datum.Iso M)) ∧
      ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 := by
  obtain ⟨r, N, -, K, hK, hN, -, hq, hsum, -⟩ := exists_members_slots h huv hM hg hH hw L
  exact ⟨r, N, K, hK, hN, hq, hsum⟩

end W2

end Self

end GluingDatum

end DV19
