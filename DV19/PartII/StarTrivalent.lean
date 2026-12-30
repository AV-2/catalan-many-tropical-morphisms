/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.StarMultRows
public import DV19.Deformation.NextCone
public import DV19.Constructions.MembersUnique
public import DV19.Constructions.W2Unique

/-!
# The star at a trivalent limit (Var26, Prop. 4.8(1))

Var26, Prop. 4.8(1) (L1058): at a limit `M₀` of `M ∈ 𝔽𝔻_g` with `H(M₀) ≅ H(M)`, the
full-dimensional morphisms specialising to `M₀`, counted as branches
(`DV19.GluingDatum.CompatibleMember.SameBranchVia`), have signed multiplicities summing to `0`.

The members of each wall case come from the E rows (`*.members_exist`), are told apart by their
sides (`DV19.GluingDatum.CompatibleMember.SameBranchVia.side_picture`), and exhaust the
full-dimensional compatible members by the C and U rows (`*.members_complete`,
`*.members_unique_sameBranchVia`); the weights are the B rows of `PartII/StarMultRows`. A member
that is not full-dimensional has determinant `0`, so it drops out of the sum and of the list.

## Main statements

* `DV19.GluingDatum.exists_starList_of_members`: the bookkeeping.
* `DV19.GluingDatum.CompatibleMember.eq_of_mem_side_of_mem_side`: an edge at `w₀` lies on one
  end of the contracted edge.
* `DV19.GluingDatum.LocalPicture.edgeData_reverse`.
* `DV19.GluingDatum.W3.star_of_list` (the assembly of one leaf) and `DV19.GluingDatum.W3.star`:
  Case {w3}.
* `DV19.GluingDatum.IsLimit.edgeOver_notMem_of_edgeMap_ne`: edges at a vertex with `nd ≥ 3`
  over different edges of `T₀` lie on different edges of `H(M)`.
* `DV19.GluingDatum.W4.star`: Case {w4}.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)}

omit [(T.contract {t.val}).Loopless] in
/-- The bookkeeping of `star_trivalent`. Members `Nm q` of `P*(M₀)`, `q ∈ Fin r`, with compatible
identifications `fm q`, pairwise distinct branches, such that every full-dimensional compatible
member is one of them and whose signed multiplicities sum to `0`: their full-dimensional ones
are `Star(M₀)`, and their signed multiplicities still sum to `0` (the others have determinant
`0`, `DV19.GluingDatum.IsPossiblyFullDim.isFD_iff_det_ne_zero`). A member that is the same branch
as a full-dimensional one is full-dimensional
(`DV19.GluingDatum.Labelling.det_matrix_ne_zero_of_iso`). -/
theorem exists_starList_of_members (hM : M.IsFD g) {L : M.Labelling m m} {r : ℕ}
    (Nm : Fin r → CompatibleMember L M₀) (hN : ∀ q, (Nm q).datum.InPStar g M₀)
    (fm : ∀ q, M₀.Iso (Nm q).limit) (hf : ∀ q, CompatibleVia L (Nm q).labelling (fm q))
    (hinj : ∀ q q', (Nm q).SameBranchVia (fm q) (Nm q') (fm q') → q = q')
    (hcomp : ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit),
      CompatibleVia L N'.labelling f' → N'.datum.IsFD g → ∃ q, (Nm q).SameBranchVia (fm q) N' f')
    (hsum : ∑ q, (Nm q).labelling.signedMult = 0) :
    ∃ (r' : ℕ) (N : Fin r' → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
  classical
  let S := {q : Fin r // (Nm q).datum.IsFD g}
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  refine ⟨Fintype.card S, fun i ↦ Nm (e.symm i).val, fun i ↦ fm (e.symm i).val,
    ⟨fun i ↦ hf _, fun i ↦ (e.symm i).prop, fun i i' hb ↦ ?_, fun N' f' hf' hN' ↦ ?_⟩, ?_⟩
  · exact e.symm.injective (Subtype.ext (hinj _ _ hb))
  · obtain ⟨q, hb⟩ := hcomp N' f' hf' hN'
    obtain ⟨ψ, -⟩ := id hb
    have hdet : (Nm q).labelling.matrix.det ≠ 0 :=
      Labelling.det_matrix_ne_zero_of_iso N'.labelling (Nm q).labelling ψ
        (N'.labelling.det_matrix_ne_zero hN')
    have hq : (Nm q).datum.IsFD g :=
      ((hN q).1.isFD_iff_det_ne_zero hM.two_mul_degree_eq _).mpr hdet
    refine ⟨e ⟨q, hq⟩, ?_⟩
    beta_reduce
    rw [show e.symm (e ⟨q, hq⟩) = ⟨q, hq⟩ from e.symm_apply_apply _]
    exact hb
  · rw [← hsum, e.symm.sum_comp (fun s : S ↦ (Nm s.val).labelling.signedMult),
      ← Finset.sum_subtype (p := fun q ↦ (Nm q).datum.IsFD g)
        (Finset.univ.filter fun q ↦ (Nm q).datum.IsFD g) (by simp)
        (fun q ↦ (Nm q).labelling.signedMult)]
    refine Finset.sum_filter_of_ne fun q _ hq ↦ ?_
    rcases (Nm q).isFD_or_det_eq_zero hM (hN q) with h | h
    · exact h
    · exact absurd (by simp [Labelling.signedMult, h]) hq

omit [Fintype E(T)] in
/-- DV19, §6.4: an edge of `T₀` at `w₀` goes to one end of the contracted edge of a
change-minimal member (`DV19.GluingDatum.CompatibleMember.mem_side_iff_not_mem_side`), so two
ends whose sides both hold it are equal. -/
theorem CompatibleMember.eq_of_mem_side_of_mem_side (h : M₀.IsLimit M)
    (huv : T.IsLink t.val u.val v.val) (hg : M₀.graph.genus = M.graph.genus)
    (hcm : M.toDTMorphism.IsChangeMinimal) {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (hN : N.datum.toDTMorphism.IsChangeMinimal) (f : M₀.Iso N.limit) {x x' : V(N.tree)}
    (hx : N.tree.Inc N.edge.val x.val) (hx' : N.tree.Inc N.edge.val x'.val)
    {s : E(T.contract {t.val})} (hs : s ∈ W4.edgesAt t u) (h₁ : s ∈ N.side f x)
    (h₂ : s ∈ N.side f x') : x = x' := by
  obtain ⟨y, hxy⟩ := hx
  rcases hx'.eq_or_eq_of_isLink hxy with h' | h'
  · exact Subtype.ext h'.symm
  · rw [show x' = ⟨y, hxy.right_mem⟩ from Subtype.ext h'] at h₂
    exact absurd h₁ ((CompatibleMember.mem_side_iff_not_mem_side h huv hg hcm N hN f
      (y := ⟨y, hxy.right_mem⟩) hxy hs).mp h₂)

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A picture read backwards has the same edge data. -/
theorem LocalPicture.edgeData_reverse {A₀ : V(M₀.graph)} (P : LocalPicture M₀ A₀ m) :
    P.reverse.edgeData = P.edgeData := by
  change Finset.univ.val.map ((fun i ↦ (P.edgeSize i, P.edgeLabel i)) ∘ Fin.revPerm) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  rfl

/-- Two non-dangling edges `e`, `e'` of `G₀` at a vertex `A₀` with `nd(A₀) ≥ 3`, over different
edges of `T₀`, lie on different edges of `H(M)` (the B rows' `hℓne`). Otherwise `e'` is in the
chain of `e` (`DV19.GluingDatum.IsLimit.mem_chain_iff`), which ends twice at the essential `A₀`:
through `H(M) ≅ H(G / F)` (`DV19.exists_iso_combinatorialType_contract`) the edge of `H(M)` is a
loop, and a loop of `H(M)` lies over one edge of `T`
(`DV19.GluingDatum.IsFD.exists_leafEdge_of_isLoopAt`). -/
theorem IsLimit.edgeOver_notMem_of_edgeMap_ne (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    {A₀ : V(M₀.graph)} (hnd : 3 ≤ M₀.graph.ndDegree A₀.val) {e e' : E(M₀.graph)}
    (he : e ∈ M₀.graph.ndEdges A₀.val) (he' : e' ∈ M₀.graph.ndEdges A₀.val)
    (hne : M₀.toDTMorphism.edgeMap e ≠ M₀.toDTMorphism.edgeMap e')
    (hh : E(combinatorialType M.graph)) (hmem : h.edgeOver e.val ∈ hh.val) :
    h.edgeOver e'.val ∉ hh.val := by
  classical
  intro hmem'
  have hG := M.connected_graph
  have hg2 : 2 ≤ M.graph.genus := hM.two_le_genus
  have := h.loopless_contract
  set F := M.edgesAbove t
  set Gc := M.graph.contract F
  have hGc : Gc.Connected := hG.contract
  have hgc : Gc.genus = M.graph.genus := h.genus_contract_eq hg
  -- The edges `Λe`, `Λe'` of `G / F`.
  have hΛ : ∀ x : E(M₀.graph), x ∈ M₀.graph.ndEdges A₀.val →
      h.edgeOver x.val ∈ E(M.graph.deleteDangling) ∧ h.edgeOver x.val ∉ F := fun x hx ↦
    ⟨by
      rw [edgeSet_deleteDangling]
      exact ⟨(h.edgeOver_mem x.val).1, (h.isDanglingEdge_edgeOver_iff hg x.val).not.mpr hx.2⟩,
      (h.edgeOver_mem x.val).2⟩
  have hch : chain Gc (h.edgeOver e.val) = chain M.graph (h.edgeOver e.val) \ F :=
    chain_contract hG (h.cyclesLeave hg) (hΛ e he).1 (hΛ e he).2
  have hhval : hh.val = chain M.graph (h.edgeOver e.val) := val_eq_chain_of_mem hmem
  -- The vertex `X` of `G / F` over `A₀`: essential, and both edges meet it in the core.
  set X : V(Gc) := h.contractIso.vertexEquiv.symm A₀
  have hinc : ∀ x : E(M₀.graph), x ∈ M₀.graph.ndEdges A₀.val →
      Gc.deleteDangling.Inc (h.edgeOver x.val) X.val := fun x hx ↦ by
    have h1 : M₀.graph.deleteDangling.Inc x.val A₀.val :=
      Graph.deleteDangling_inc_iff.mpr ⟨hx.1, hx.2⟩
    have h2 := (h.contractIso.deleteDangling_inc_iff hGc (h.contractEdgeEquiv x) X).mp
    simp only [IsLimit.contractIso_edgeEquiv, Equiv.symm_apply_apply, X,
      Equiv.apply_symm_apply] at h2
    exact h2 h1
  have hXess : X.val ∈ essentialVertices Gc := by
    have hA₀ : A₀.val ∈ essentialVertices M₀.graph := by
      by_contra hn
      have := ndDegree_le_two_of_notMem_essentialVertices hn
      omega
    have hXd : X.val ∈ V(Gc.deleteDangling) := (hinc e he).vertex_mem
    have := (Graph.Iso.vertexEquiv_mem_essentialVertices_iff
      (h.contractIso.deleteDangling hGc) ⟨X.val, hXd⟩).mp
    apply this
    rw [Graph.Iso.deleteDangling_vertexEquiv, Subtype.coe_eta, Equiv.apply_symm_apply]
    exact hA₀
  -- `Λe'` is in the chain of `Λe` in `G / F`, so `X` is twice an end of it: a loop of `H(G / F)`.
  have hΛe'c : h.edgeOver e'.val ∈ chain Gc (h.edgeOver e.val) := by
    rw [hch, ← hhval]
    exact ⟨hmem', (hΛ e' he').2⟩
  have heGc : h.edgeOver e.val ∈ E(Gc.deleteDangling) := (hinc e he).edge_mem
  have hee' : h.edgeOver e.val ≠ h.edgeOver e'.val := fun h' ↦
    hne (by rw [Subtype.ext (h.edgeOver_injective h')])
  have hcount := two_le_count_chainEnds hXess (mem_chain_self heGc) hΛe'c hee' (hinc e he)
    (hinc e' he')
  obtain ⟨a, b, hab⟩ := chainEnds_eq_pair hGc (hgc ▸ hg2) heGc
  rw [hab] at hcount
  have haX : a = X.val ∧ b = X.val := by
    by_contra hn
    rw [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hcount
    split_ifs at hcount <;> simp_all
  -- Through `H(G) ≅ H(G / F)`, the edge `hh` of `H(M)` is a loop, so it lies over one edge of `T`.
  obtain ⟨Φ, hΦ⟩ := exists_iso_combinatorialType_contract hG hg2 hgc
    (fun c hc ↦ h.not_subset_edgesAbove hg hH hc)
  have hΦh : (Φ.edgeEquiv hh).val = chain Gc (h.edgeOver e.val) := by rw [hΦ, hhval, hch]
  have hlink : (combinatorialType Gc).IsLink (Φ.edgeEquiv hh).val X.val X.val := by
    rw [hΦh]
    exact combinatorialType_isLink.mpr ⟨⟨_, heGc, rfl⟩, hXess, hXess, by rw [hab, haX.1, haX.2]⟩
  set Y := Φ.vertexEquiv.symm ⟨X.val, hXess⟩
  have hloop : (combinatorialType M.graph).IsLink hh.val Y.val Y.val := by
    apply (Φ.map_isLink_iff hh Y Y).mp
    rw [show Φ.vertexEquiv Y = ⟨X.val, hXess⟩ from Φ.vertexEquiv.apply_symm_apply _]
    exact hlink
  obtain ⟨t', -, hall⟩ := hM.exists_leafEdge_of_isLoopAt (h := hh) (x₀ := Y.val) hloop
  apply hne
  change e.val.1 = e'.val.1
  have h3 : (ofContractEdge e.val.1 : E(T)) = ofContractEdge e'.val.1 :=
    (hall _ hmem).trans (hall _ hmem').symm
  have h4 : ((ofContractEdge e.val.1 : E(T)) : β) = ofContractEdge e'.val.1 :=
    congrArg Subtype.val h3
  exact Subtype.ext h4

namespace W3

/-- Var26, Prop. 4.8(1) in Case {w3} (DV19, §6.7), the assembly: let `A₀` be the vertex above
`w₀` with `r₀(A₀) = 1`, and `(sS q, sD q)`, `q ∈ Fin r`, distinct pairs of an edge at `w₀` and a
multiset of picture data. If every pair is the side and the picture of a member (E row), every
member's side and picture is a listed pair (C row), and members with the listed pictures have
signed multiplicities summing to `0` (B row), then so has `Star(M₀)`. Members with one side and
one picture are one branch (U row, `DV19.GluingDatum.W3.members_unique_sameBranchVia`), and one
branch has one side and one picture up to reversal (`SameBranchVia.side_picture`). -/
theorem star_of_list (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val ≤ 3)
    (hndA : ¬ M₀.graph.IsDanglingVertex A₀.val) {r : ℕ}
    (sS : Fin r → E(T.contract {t.val})) (sD : Fin r → Multiset (ℕ × Fin m))
    (hinj : ∀ q q', sS q = sS q' → sD q = sD q' → q = q')
    (hex : ∀ q, ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
      (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧
        N.tree.Inc N.edge.val x.val ∧ N.side f x ∩ W4.edgesAt t u = {sS q} ∧
        N.HasPictureVia f A₀ P ∧ P.edgeData = sD q)
    (hcomp : ∀ (N : CompatibleMember L M₀), N.datum.InPStar g M₀ → ∀ (f : M₀.Iso N.limit),
      CompatibleVia L N.labelling f → ∀ x : V(N.tree), N.tree.Inc N.edge.val x.val →
        (N.side f x ∩ W4.edgesAt t u).ncard = 1 → ∀ P : LocalPicture M₀ A₀ m,
          N.HasPictureVia f A₀ P → ∃ q, N.side f x ∩ W4.edgesAt t u = {sS q} ∧ P.edgeData = sD q)
    (hsum : ∀ (N : Fin r → CompatibleMember L M₀), (∀ q, (N q).datum.InPStar g M₀) →
      ∀ (f : ∀ q, M₀.Iso (N q).limit), (∀ q, CompatibleVia L (N q).labelling (f q)) →
      (∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
        (N q).tree.Inc (N q).edge.val x.val ∧ (N q).side (f q) x ∩ W4.edgesAt t u = {sS q} ∧
        (N q).HasPictureVia (f q) A₀ P ∧ P.edgeData = sD q) →
      ∑ q, (N q).labelling.signedMult = 0) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
  classical
  have hcm : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  choose Nm fm x P hN hf hx hside hP hD using hex
  -- The end with one edge at `w₀`: an end whose side shares an edge with it, or with one edge
  -- at `w₀` itself, is it.
  have hend (q : Fin r) (x' : V((Nm q).tree)) (hx' : (Nm q).tree.Inc (Nm q).edge.val x'.val)
      (h1 : ((Nm q).side (fm q) x' ∩ W4.edgesAt t u).ncard = 1) : x' = x q := by
    obtain ⟨y, hxy⟩ := hx q
    rcases hx'.eq_or_eq_of_isLink hxy with h' | h'
    · exact Subtype.ext h'
    · have hadd := ncard_side_add h huv hcm hg hw (Nm q) (hN q).1.2.2.1 (fm q)
        (y := ⟨y, hxy.right_mem⟩) hxy
      rw [hside q, Set.ncard_singleton, show (⟨y, hxy.right_mem⟩ : V((Nm q).tree)) = x' from
        Subtype.ext h'.symm, h1] at hadd
      omega
  refine exists_starList_of_members hM Nm hN fm hf (fun q q' hb ↦ ?_) (fun N' f' hf' hN' ↦ ?_)
    (hsum Nm hN fm hf fun q ↦ ⟨x q, P q, hx q, hside q, hP q, hD q⟩)
  · -- Distinct pairs are distinct branches.
    obtain ⟨x', hx', hS, hpic⟩ := hb.side_picture hM h huv hg (hN q) (hN q') (hf q) (hf q') (x q)
      (hx q)
    have h1 : ((Nm q').side (fm q') x' ∩ W4.edgesAt t u).ncard = 1 := by
      rw [hS, hside q, Set.ncard_singleton]
    have hxx := hend q' x' hx' h1
    subst hxx
    refine hinj q q' ?_ ?_
    · exact Set.singleton_eq_singleton_iff.mp ((hside q).symm.trans (hS ▸ hside q'))
    · rw [← hD q, ← hD q']
      rcases (hpic A₀ hA₀ (P q) (hP q)).eq_or_eq_reverse (hP q') with h' | h'
      · rw [h']
      · rw [h', LocalPicture.edgeData_reverse]
  · -- Every full-dimensional compatible member is one of them.
    have hNP : N'.datum.InPStar g M₀ :=
      InCStar.inPStar ⟨hN', N'.edge, N'.limit, N'.isLimit, ⟨f'.symm⟩⟩
    obtain ⟨y₁, y₂, hl⟩ := N'.tree.exists_isLink_of_mem_edgeSet N'.edge.prop
    have hadd := ncard_side_add h huv hcm hg hw N' hNP.1.2.2.1 f' (x := ⟨y₁, hl.left_mem⟩)
      (y := ⟨y₂, hl.right_mem⟩) hl
    obtain ⟨z, hz, hz1⟩ : ∃ z : V(N'.tree), N'.tree.Inc N'.edge.val z.val ∧
        (N'.side f' z ∩ W4.edgesAt t u).ncard = 1 := by
      have hm := members_side h huv hM hg hw N' hNP f' ⟨y₁, hl.left_mem⟩ hl.inc_left
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with hm | hm
      · exact ⟨_, hl.inc_left, hm⟩
      · exact ⟨⟨y₂, hl.right_mem⟩, hl.inc_right, by omega⟩
    obtain ⟨P', hP'⟩ := exists_hasPictureVia_of_r_le_one h huv hM hg A₀ hA₀ hr.le hndA hnd N' hNP
      f'
    obtain ⟨q, hSq, hDq⟩ := hcomp N' hNP f' hf' z hz hz1 P' hP'
    exact ⟨q, members_unique_sameBranchVia h huv hM hg hH' hw A₀ hA₀ hr (Nm q) N' (hN q) hNP
      (fm q) (hf q) f' hf' (x q) (hx q) z hz (by rw [hside q, Set.ncard_singleton])
      (by rw [hside q, hSq]) (hP q) hP' (by rw [hD q, hDq])⟩

/-- Var26, Prop. 4.8(1) in Case {w3} (DV19, §6.7): `Star(M₀)` has signed multiplicities summing
to `0`. The vertex `A₀` above `w₀` with `r₀(A₀) = 1` falls into one of the leaves Nd2, T3,
T2Eq, T2Gt (`DV19.GluingDatum.W3.exists_r_eq_one`, `.nd3_dichotomy`), each assembled by
`DV19.GluingDatum.W3.star_of_list` from its E, C and B rows. The B rows T2Eq and T2Gt need the
three edges at `A₀` on three different edges of `H(M)`
(`DV19.GluingDatum.IsLimit.edgeOver_notMem_of_edgeMap_ne`). -/
theorem star (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
  classical
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hgM : 2 ≤ M.graph.genus := IsFD.two_le_genus hM
  obtain ⟨A₀, hA₀, hr, hnd23⟩ := exists_r_eq_one h huv hM hg hH' hw
  have hnd : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega
  -- The labels `ℓ e` of the edges of `H(M)` through the edges of `G₀`.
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
  -- Edges at `A₀` over different edges of `T₀` have different labels.
  have hℓne : 3 ≤ M₀.graph.ndDegree A₀.val → ∀ e ∈ M₀.graph.ndEdges A₀.val,
      ∀ e' ∈ M₀.graph.ndEdges A₀.val,
      M₀.toDTMorphism.edgeMap e ≠ M₀.toDTMorphism.edgeMap e' → ℓ e ≠ ℓ e' := by
    intro h3 e he e' he' hne hl
    obtain ⟨hh, hmem, hlab⟩ := exists_mem_source_eq h ℓ hℓ he
    obtain ⟨hh', hmem', hlab'⟩ := exists_mem_source_eq h ℓ hℓ he'
    obtain rfl : hh = hh' := L.source.injective (hlab.trans (hl.trans hlab'.symm))
    exact h.edgeOver_notMem_of_edgeMap_ne hM hg hH' h3 he he' hne hh hmem hmem'
  have hpos : ∀ e : E(M₀.graph), 0 < M₀.edgeIndex e := fun e ↦ M₀.edgeIndex_pos e
  rcases hnd23 with h2 | h3
  · -- Case {w3-r1-nd2}
    have hE2 : (M₀.graph.ndEdges A₀.val).ncard = 2 := by rw [← ndDegree_eq_ncard_ndEdges, h2]
    obtain ⟨a, b, hab, hEab⟩ := Set.ncard_eq_two.mp hE2
    have key : ∀ e e' : M₀.graph.ndEdges A₀.val, e ≠ e' →
        M₀.edgeIndex e.val ≤ M₀.edgeIndex e'.val →
        ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
          IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
      intro e e' hee hle
      refine star_of_list L huv hM h hg hH hw A₀ hA₀ hr (by omega) hnd
        ![M₀.toDTMorphism.edgeMap e, M₀.toDTMorphism.edgeMap e']
        ![{(M₀.edgeIndex e.val + 1, ℓ e.val)}, {(M₀.edgeIndex e.val, ℓ e.val)}]
        (fun q q' hs hd ↦ ?_) (fun q ↦ ?_) (fun N' hN' f' hf' x' hx' hx1' P' hP' ↦ ?_)
        (fun N hN f hf hpic ↦
          Nd2.sum_signedMult_eq_zero h huv hM hg hH hw A₀ hA₀ hr h2 ℓ hℓ e e' hee hle N hN f hf
            hpic)
      · fin_cases q <;> fin_cases q' <;> simp at hd ⊢
      · exact Nd2.members_exist h huv hM hg hH hw A₀ hA₀ hr h2 L ℓ hℓ e e' hee hle _ _
          (by fin_cases q; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩])
      · rcases Nd2.picture_mem h huv hM hg hw A₀ hA₀ hr h2 ℓ hℓ e e' hee hle N' hN' f' hf' x' hx'
            hx1' hP' with ⟨hs', hD'⟩ | ⟨hs', hD'⟩
        exacts [⟨0, hs', hD'⟩, ⟨1, hs', hD'⟩]
    have ha : a ∈ M₀.graph.ndEdges A₀.val := by rw [hEab]; exact Set.mem_insert _ _
    have hb : b ∈ M₀.graph.ndEdges A₀.val := by rw [hEab]; exact Set.mem_insert_of_mem _ rfl
    rcases le_total (M₀.edgeIndex a) (M₀.edgeIndex b) with hle | hle
    · exact key ⟨a, ha⟩ ⟨b, hb⟩ (fun h' ↦ hab (congrArg Subtype.val h')) hle
    · exact key ⟨b, hb⟩ ⟨a, ha⟩ (fun h' ↦ hab (congrArg Subtype.val h').symm) hle
  · -- Case {w3-r1-nd3}
    obtain ⟨e₂, e₃, e₄, h23, h24, h34, hk2, hk3, ht34, -, hcase⟩ :=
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
      have hl : ℓ e₂.val ≠ ℓ e₃.val ∧ ℓ e₂.val ≠ ℓ e₄.val ∧ ℓ e₃.val ≠ ℓ e₄.val :=
        ⟨hℓne h3.ge _ e₂.prop _ e₃.prop h2_3, hℓne h3.ge _ e₂.prop _ e₄.prop h2_4,
          hℓne h3.ge _ e₃.prop _ e₄.prop ht34⟩
      have hk4A : M₀.edgeIndex e₄.val ≤ M₀.vertexIndex A₀ := by
        have := M₀.toDTMorphism.sum_edgeIndex_le_vertexIndex
          (t := M₀.toDTMorphism.edgeMap e₄.val) (M₀.toDTMorphism.map_inc e₄.prop.1) {e₄.val}
          fun e he ↦ by rw [Finset.mem_singleton.mp he]; exact ⟨e₄.prop.1, rfl⟩
        rw [Finset.sum_singleton] at this
        exact this
      rcases (show M₀.vertexIndex A₀ = M₀.edgeIndex e₄.val ∨
          M₀.edgeIndex e₄.val < M₀.vertexIndex A₀ by omega) with hA | hA
      · -- Case {w3-r1-nd3-t2-(a=k4)}
        refine star_of_list L huv hM h hg hH hw A₀ hA₀ hr (by omega) hnd
          ![M₀.toDTMorphism.edgeMap e₄, M₀.toDTMorphism.edgeMap e₄, M₀.toDTMorphism.edgeMap e₂,
            M₀.toDTMorphism.edgeMap e₃]
          ![{(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)},
            {(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)}, {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
            {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)}]
          (fun q q' hs hd ↦ ?_) (fun q ↦ ?_) (fun N' hN' f' hf' x' hx' hx1' P' hP' ↦ ?_)
          (fun N hN f hf hpic ↦ T2Eq.sum_signedMult_eq_zero h huv hM hg hH hw A₀ hA₀ hr h3 ℓ hℓ
            e₂ e₃ e₄ he ht hl N hN f hf hpic)
        · fin_cases q <;> fin_cases q' <;>
            first
              | rfl
              | exact absurd hs ht.1 | exact absurd hs.symm ht.1 | exact absurd hs ht.2.1
              | exact absurd hs.symm ht.2.1 | exact absurd hs ht.2.2 | exact absurd hs.symm ht.2.2
              | exact absurd (congrArg Multiset.card hd) (by simp)
        · exact T2Eq.members_exist h huv hM hg hH hw A₀ hA₀ hr h3 L ℓ hℓ e₂ e₃ e₄ he ht hmax hA
            _ _ (by
              fin_cases q
              exacts [.inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr (.inl ⟨rfl, rfl⟩)),
                .inr (.inr (.inr ⟨rfl, rfl⟩))])
        · rcases T2Eq.picture_mem h huv hM hg hw A₀ hA₀ hr h3 ℓ hℓ e₂ e₃ e₄ he ht hmax hA N' hN'
              f' hf' x' hx' hx1' hP' with
            ⟨hs', hD'⟩ | ⟨hs', hD'⟩ | ⟨hs', hD'⟩ | ⟨hs', hD'⟩
          exacts [⟨0, hs', hD'⟩, ⟨1, hs', hD'⟩, ⟨2, hs', hD'⟩, ⟨3, hs', hD'⟩]
      · -- Case {w3-r1-nd3-t2-(a>k4)}
        refine star_of_list L huv hM h hg hH hw A₀ hA₀ hr (by omega) hnd
          ![M₀.toDTMorphism.edgeMap e₄, M₀.toDTMorphism.edgeMap e₄, M₀.toDTMorphism.edgeMap e₂,
            M₀.toDTMorphism.edgeMap e₂, M₀.toDTMorphism.edgeMap e₃, M₀.toDTMorphism.edgeMap e₃]
          ![{(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)}, {(M₀.edgeIndex e₄.val + 1, ℓ e₄.val)},
            {(M₀.edgeIndex e₂.val - 1, ℓ e₂.val)}, {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
            {(M₀.edgeIndex e₃.val - 1, ℓ e₃.val)}, {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)}]
          (fun q q' hs hd ↦ ?_) (fun q ↦ ?_) (fun N' hN' f' hf' x' hx' hx1' P' hP' ↦ ?_)
          (fun N hN f hf hpic ↦ T2Gt.sum_signedMult_eq_zero h huv hM hg hH hw A₀ hA₀ hr h3 ℓ hℓ
            e₂ e₃ e₄ he ht hl N hN f hf hpic)
        · fin_cases q <;> fin_cases q' <;>
            first
              | rfl
              | exact absurd hs ht.1 | exact absurd hs.symm ht.1 | exact absurd hs ht.2.1
              | exact absurd hs.symm ht.2.1 | exact absurd hs ht.2.2 | exact absurd hs.symm ht.2.2
              | exact absurd (congrArg Prod.fst (Multiset.singleton_inj.mp hd))
                  (by dsimp only; omega)
        · exact T2Gt.members_exist h huv hM hg hH hw A₀ hA₀ hr h3 L ℓ hℓ e₂ e₃ e₄ he ht hmax hA
            _ _ (by
              fin_cases q
              exacts [.inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr (.inl ⟨rfl, rfl⟩)),
                .inr (.inr (.inr (.inl ⟨rfl, rfl⟩))),
                .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))),
                .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))])
        · rcases T2Gt.picture_mem h huv hM hg hw A₀ hA₀ hr h3 ℓ hℓ e₂ e₃ e₄ he ht hmax hA N' hN'
              f' hf' x' hx' hx1' hP' with
            ⟨hs', hD'⟩ | ⟨hs', hD'⟩ | ⟨hs', hD'⟩ | ⟨hs', hD'⟩ | ⟨hs', hD'⟩ | ⟨hs', hD'⟩
          exacts [⟨0, hs', hD'⟩, ⟨1, hs', hD'⟩, ⟨2, hs', hD'⟩, ⟨3, hs', hD'⟩, ⟨4, hs', hD'⟩,
            ⟨5, hs', hD'⟩]
    · -- Case {w3-r1-nd3-t3}
      have ht : M₀.toDTMorphism.edgeMap e₂ = M₀.toDTMorphism.edgeMap e₃ ∧
          M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄ := ⟨h23eq, ht34⟩
      refine star_of_list L huv hM h hg hH hw A₀ hA₀ hr (by omega) hnd
        ![M₀.toDTMorphism.edgeMap e₃, M₀.toDTMorphism.edgeMap e₄]
        ![{(M₀.edgeIndex e₄.val, ℓ e₄.val)},
          {(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)}]
        (fun q q' hs hd ↦ ?_) (fun q ↦ ?_) (fun N' hN' f' hf' x' hx' hx1' P' hP' ↦ ?_)
        (fun N hN f hf hpic ↦ T3.sum_signedMult_eq_zero h huv hM hg hH hw A₀ hA₀ hr h3 ℓ hℓ
          e₂ e₃ e₄ he ht N hN f hf hpic)
      · fin_cases q <;> fin_cases q' <;>
          first
            | rfl
            | exact absurd hs ht.2
            | exact absurd hs.symm ht.2
      · exact T3.members_exist h huv hM hg hH hw A₀ hA₀ hr h3 L ℓ hℓ e₂ e₃ e₄ he ht _ _
          (by fin_cases q; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩])
      · rcases T3.picture_mem h huv hM hg hw A₀ hA₀ hr h3 ℓ hℓ e₂ e₃ e₄ he ht N' hN' f' hf' x' hx'
            hx1' hP' with ⟨hs', hD'⟩ | ⟨hs', hD'⟩
        exacts [⟨0, hs', hD'⟩, ⟨1, hs', hD'⟩]

end W3

namespace W4

/-- Var26, Prop. 4.8(1) in Case {w4} (DV19, §6.7): with the four edges `s₀, s 0, s 1, s 2` at
`w₀`, the members put `{s₀, s q}` at one end (E row `DV19.GluingDatum.W4.members_exist`); they are
distinct branches (their sides differ), every full-dimensional compatible member is one of them
(`DV19.GluingDatum.W4.members_complete`, `.members_unique_sameBranchVia`), and their signed
multiplicities sum to `0` (`DV19.GluingDatum.W4.sum_signedMult_eq_zero`). -/
theorem star (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
  classical
  have hcm : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  -- The four edges at `w₀`: `s₀` and `s 0, s 1, s 2`.
  have hinc : (T.contract {t.val}).incidenceSet (contractVertex {t.val} u).val =
      Subtype.val '' edgesAt t u := by
    ext e
    exact ⟨fun he ↦ ⟨⟨e, he.edge_mem⟩, he, rfl⟩, by rintro ⟨s, hs, rfl⟩; exact hs⟩
  have hE4 : Nat.card (edgesAt t u) = 4 := by
    rw [Nat.card_coe_set_eq, ← hw, degree_eq_incidenceCount, incidenceCount_def, hinc,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  have : Finite (edgesAt t u) := Nat.finite_of_card_ne_zero (by omega)
  let e : Fin 4 ≃ edgesAt t u := (Finite.equivFinOfCardEq hE4).symm
  set s₀ : E(T.contract {t.val}) := (e 0).val with hs₀def
  set s : Fin 3 → E(T.contract {t.val}) := fun q ↦ (e q.succ).val with hsdef
  have hs₀ : s₀ ∈ edgesAt t u := (e 0).prop
  have hs : Function.Injective s := fun q q' hq ↦
    Fin.succ_injective _ (e.injective (Subtype.ext hq))
  have hs' : ∀ q, s q ∈ edgesAt t u ∧ s q ≠ s₀ := fun q ↦
    ⟨(e q.succ).prop, fun h0 ↦ Fin.succ_ne_zero q (e.injective (Subtype.ext h0))⟩
  have hsurj : ∀ a ∈ edgesAt t u, a ≠ s₀ → ∃ q, s q = a := by
    intro a ha hne
    obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hne (congrArg Subtype.val hi).symm
    obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    exact ⟨q, congrArg Subtype.val hi⟩
  -- The members (E row).
  have hE (q : Fin 3) := members_exist h huv hM hg hH hw L {s₀, s q}
    (Set.insert_subset hs₀ (Set.singleton_subset_iff.mpr (hs' q).1))
    (Set.ncard_pair (hs' q).2.symm)
  choose Nm fm x hN hf hx hside using hE
  have hmem (q : Fin 3) (a : E(T.contract {t.val})) (ha : a ∈ ({s₀, s q} : Set _)) :
      a ∈ (Nm q).side (fm q) (x q) := by
    rw [← hside q] at ha
    exact ha.1
  refine exists_starList_of_members hM Nm hN fm hf (fun q q' hb ↦ ?_) (fun N' f' hf' hN' ↦ ?_)
    (sum_signedMult_eq_zero h huv hM hg hH hw s₀ hs₀ s hs hs' Nm hN fm hf
      fun q ↦ ⟨x q, hx q, hside q⟩)
  · -- Distinct members are distinct branches: their sides at `w₀` differ.
    obtain ⟨x', hx', hS, -⟩ := hb.side_picture hM h huv hg (hN q) (hN q') (hf q) (hf q') (x q)
      (hx q)
    have h₀ : s₀ ∈ (Nm q').side (fm q') x' := by
      rw [hS]
      exact hmem q s₀ (Set.mem_insert _ _)
    have hxx : x' = x q' := CompatibleMember.eq_of_mem_side_of_mem_side h huv hg hcm (Nm q')
      (hN q').1.2.2.1 (fm q') hx' (hx q') hs₀ h₀ (hmem q' s₀ (Set.mem_insert _ _))
    have h₁ : s q ∈ (Nm q').side (fm q') x' := by
      rw [hS]
      exact hmem q (s q) (Set.mem_insert_of_mem _ rfl)
    rw [hxx] at h₁
    have h₂ : s q ∈ (Nm q').side (fm q') (x q') ∩ edgesAt t u := ⟨h₁, (hs' q).1⟩
    rw [hside q'] at h₂
    rcases h₂ with h₂ | h₂
    · exact absurd h₂ (hs' q).2
    · exact hs h₂
  · -- Every full-dimensional compatible member is one of them (C and U rows).
    have hNP : N'.datum.InPStar g M₀ :=
      InCStar.inPStar ⟨hN', N'.edge, N'.limit, N'.isLimit, ⟨f'.symm⟩⟩
    obtain ⟨y₁, y₂, hl⟩ := N'.tree.exists_isLink_of_mem_edgeSet N'.edge.prop
    obtain ⟨z, hz, hz₀⟩ : ∃ z : V(N'.tree), N'.tree.Inc N'.edge.val z.val ∧
        s₀ ∈ N'.side f' z := by
      by_cases h₀ : s₀ ∈ N'.side f' ⟨y₁, hl.left_mem⟩
      · exact ⟨_, hl.inc_left, h₀⟩
      · exact ⟨⟨y₂, hl.right_mem⟩, hl.inc_right,
          (CompatibleMember.mem_side_iff_not_mem_side h huv hg hcm N' hNP.1.2.2.1 f'
            (x := ⟨y₁, hl.left_mem⟩) hl hs₀).mpr h₀⟩
    obtain ⟨a, b, hab, hSab⟩ := Set.ncard_eq_two.mp (members_complete hw N' hNP f' z hz)
    obtain ⟨c, hc, hcs₀, hSc⟩ : ∃ c ∈ edgesAt t u, c ≠ s₀ ∧
        N'.side f' z ∩ edgesAt t u = {s₀, c} := by
      have hs₀S : s₀ ∈ N'.side f' z ∩ edgesAt t u := ⟨hz₀, hs₀⟩
      have ha : a ∈ N'.side f' z ∩ edgesAt t u := hSab ▸ Set.mem_insert _ _
      have hb : b ∈ N'.side f' z ∩ edgesAt t u := hSab ▸ Set.mem_insert_of_mem _ rfl
      rw [hSab] at hs₀S
      rcases hs₀S with rfl | rfl
      · exact ⟨b, hb.2, hab.symm, hSab⟩
      · exact ⟨a, ha.2, hab, by rw [hSab, Set.pair_comm]⟩
    obtain ⟨q, rfl⟩ := hsurj c hc hcs₀
    exact ⟨q, members_unique_sameBranchVia h huv hM hg hH' hw (Nm q) N' (hN q) hNP (fm q) (hf q)
      f' hf' (x q) (hx q) z hz (by rw [hside q, hSc])⟩

end W4

end GluingDatum

end DV19
