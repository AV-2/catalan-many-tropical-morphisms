/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.Branch
public import DV19.Constructions.LocalPicture
public import DV19.Constructions.W4
public import DV19.PartII.Mult
public import DV19.Constructions.RegrowBranch
public import DV19.PartII.LimitRank
public import DV19.Background.ContractType
public import DV19.PartII.Rigidity
public import DV19.PartII.BranchPicture
public import DV19.PartII.R0Pictures

/-!
# Part II: the setup at a wall (Var26, §5.1)

Var26 (Part II), §5.1 (L1186–1322). Let `M ∈ 𝔽𝔻_g` have the limit `M₀` at the edge `t = uv` of its
base tree, keeping the genus, and write `w₀` for the vertex to which `t` contracts.

* **Claim (0).** `|E(H(M₀))|` is `|E(H(M))|` or one less (Var26 L1190–1192, DV19 L2919): the
  limit contracts at most one edge of `H`. The first case is DV19's (Part I, the type does not
  change); the second is Var26 §5 (Part II, the type changes).
* In the second case, exactly one edge `h₁` of `H(M)` lies above `t` (L1194, item (1)),
  `val w₀ ∈ {2, 3, 4}`, and `H(M₀)` has a unique 4-valent vertex `A`, above `w₀`, with
  `r₀(A) = 4 - val w₀`, while `r₀(B) = 0` for every other `B` above `w₀` (Lemma 5.1, L1208–1226).
* Every member of `P*(M₀)` is then full-dimensional. It is the cofactor step in the proof of Lemma
  5.2 (L1319).
* **Types** (L1229–1234). A member resolves `A` into the two ends `A₁, A₂` of the edge of its `H`
  that lies above the contracted edge, and puts two of the four non-dangling edges of `G₀` at `A`
  at each end (`DV19.GluingDatum.CompatibleMember.HasSplitVia`). Fixing one of the four edges,
  there are three Types, and each member has exactly one.
* **Lemma 5.2** (L1303–1322), in compatible labellings: `det A^(q)` divided by the entry of `A^(q)`
  at `h₁` and `t₁` is the same for all members, and so is the signed multiplicity
  (`DV19.GluingDatum.Labelling.signedMult`). The paper writes the first as `k₁ det A^(q)`, with `1 /
  k₁` that entry; the invariant form needs no case split on whether `t₁` is a leaf edge .

## Main definitions

* `DV19.GluingDatum.CompatibleMember.AttachesVia`: the vertex of `G^(q)` at which an edge of `G₀`
  at `A₀` arrives, read through an isomorphism of limits.
* `DV19.GluingDatum.CompatibleMember.HasSplitVia`: the member resolves `A` with the edges `S` at one
  end of the contracted edge and the others at the other end.

## Main statements

* `DV19.GluingDatum.IsLimit.card_edgeSet_combinatorialType_eq_or_add_one_eq`: claim (0).
* `DV19.GluingDatum.IsLimit.existsUnique_subset_edgesAbove`: exactly one edge of `H` contracts.
* `DV19.GluingDatum.IsLimit.degree_mem_of_card_add_one`,
  `DV19.GluingDatum.IsLimit.nontrivalent_vertex`: `val w₀ ∈ {2, 3, 4}` and Lemma 5.1.
* `DV19.GluingDatum.InPStar.isFD_of_card_add_one`: `P*(M₀) = C*(M₀)` in the non-trivalent case.
* `DV19.GluingDatum.CompatibleMember.hasSplitVia_compl_iff`: a split and its complement agree.
* `DV19.GluingDatum.CompatibleMember.existsUnique_hasSplitVia` (each member has exactly one Type)
  is in `DV19.PartII.SplitUnique`, after the pictures.
* `DV19.GluingDatum.CompatibleMember.det_mul_eq_of_card_add_one`: Lemma 5.2(1); Lemma 5.2(2),
  `signedMult_eq_of_card_add_one`, is in `DV19.PartII.MultEq`.
* `DV19.GluingDatum.CompatibleMember.members_unique_of_card_add_one`,
  `DV19.GluingDatum.CompatibleMember.SameBranchVia.side_picture`: side and picture at `A` fix the
  branch, and conversely.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

namespace IsLimit

variable {u v : V(T)}

/-- Var26, §5.1 (L1190–1192); DV19, L2919. A genus-keeping limit of `M ∈ 𝔽𝔻_g` contracts at most
one edge of `H(M)`: `|E(H(M₀))|` is `|E(H(M))|` (DV19's case, `H(M₀) ≅ H(M)`) or one less (Var26's
case). The bound `≤` is `DV19.GluingDatum.IsLimit.card_edgeSet_combinatorialType`; the bound
`≥ |E(H(M))| - 1` is the full rank of the limit (DV19, Lemma 70,
`DV19.GluingDatum.IsLimit.hasFullRank`), whose `|E(T)| - 1` columns are independent. -/
theorem card_edgeSet_combinatorialType_eq_or_add_one_eq (h : M₀.IsLimit M) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus) :
    Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) ∨
      Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph) := by
  classical
  have hle : Nat.card E(combinatorialType M₀.graph) ≤ Nat.card E(combinatorialType M.graph) := by
    rw [h.card_edgeSet_combinatorialType hg]
    exact Finite.card_subtype_le _
  have : Finite E(T.contract {t.val}) :=
    ((Set.toFinite E(T)).subset fun x hx ↦ (show x ∈ E(T) \ {t.val} from hx).1).to_subtype
  have := Fintype.ofFinite E(T.contract {t.val})
  have := Fintype.ofFinite E(combinatorialType M₀.graph)
  have hfr : M₀.toDTMorphism.HasFullRank := h.hasFullRank hg hM.hasFullRank
  unfold DTMorphism.HasFullRank at hfr
  have hrk := M₀.toDTMorphism.edgeLengthMatrix.rank_le_card_height
  rw [hfr, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hrk
  have hT : Fintype.card E(T) = Nat.card E(combinatorialType M.graph) := by
    have : Finite V(T) := M.finite_vertexSet.to_subtype
    obtain ⟨-, hEH, hET, -⟩ := (M.toDTMorphism.isFullDimensional_iff M.hasDegree_toDTMorphism hM.1
      M.connected_graph hM.two_le_genus M.isTree).mp hM.2.1
    omega
  rw [← Nat.card_eq_fintype_card] at hT
  have hc : Nat.card E(T.contract {t.val}) + 1 = Nat.card E(T) := by
    have h1 : Nat.card E(T.contract {t.val}) = (E(T) \ {t.val}).ncard := Nat.card_coe_set_eq _
    have h2 := Set.ncard_sdiff_singleton_of_mem t.prop
    have h3 : 0 < E(T).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨t.val, t.prop⟩
    rw [h1, h2, ← Nat.card_coe_set_eq]
    rw [← Nat.card_coe_set_eq] at h3
    omega
  omega

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Var26, §5.1, item (1) (L1194): if the limit loses one edge of `H`, exactly one edge `h₁` of
`H(M)` lies above `t` (the edge that contracts). The edges of `H(M₀)` are the edges of `H(M)`
that meet an edge not above `t` (`DV19.GluingDatum.IsLimit.card_edgeSet_combinatorialType`). -/
theorem existsUnique_subset_edgesAbove (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph)) :
    ∃! h₁ : E(combinatorialType M.graph), h₁.val ⊆ M.edgesAbove t := by
  classical
  have hc := h.card_edgeSet_combinatorialType hg
  have : Finite E(combinatorialType M.graph) := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite E(combinatorialType M.graph)
  set P : E(combinatorialType M.graph) → Prop := fun H ↦ ∃ e ∈ H.val, e ∉ M.edgesAbove t
  have hcompl := Fintype.card_subtype_compl P
  rw [Nat.card_eq_fintype_card (α := {H // P H})] at hc
  rw [Nat.card_eq_fintype_card (α := E(combinatorialType M.graph))] at hH
  have h1 : Fintype.card {H // ¬ P H} = 1 := by omega
  obtain ⟨⟨h₁, hh₁⟩, huniq⟩ := Fintype.card_eq_one_iff.mp h1
  refine ⟨h₁, fun e he ↦ by_contra fun hne ↦ hh₁ ⟨e, he, hne⟩, fun h' hh' ↦ ?_⟩
  exact congrArg Subtype.val (huniq ⟨h', fun ⟨e, he, hne⟩ ↦ hne (hh' he)⟩)

/-- DV19, §6.3, L2803–2805, without `H(M₀) ≅ H(M)`: `val w₀ ∈ {2, 3, 4}` for every genus-keeping
limit of `M ∈ 𝔽𝔻_g`, so also in Var26's case. As `DV19.GluingDatum.IsLimit.degree_mem`, except that
`val w₀ = 1` is excluded through the genus: the loop of `H(M)` over `t` (Lemma 59) lies above `t`,
and contracting it would lower the genus of `H` (`DV19.genus_contract_combinatorialType_eq`). -/
theorem degree_mem_of_card_add_one (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) :
    (T.contract {t.val}).degree (contractVertex {t.val} u).val ∈ ({2, 3, 4} : Set ℕ) := by
  -- As `DV19.GluingDatum.IsLimit.degree_mem`, except at `val w₀ = 1`: the loop of `H(M)` over `t`
  -- (Lemma 59) lies above `t`, and contracting it would lower the genus of `H`.
  classical
  have hG := M.connected_graph
  have hTt : T.IsTree := M.isTree
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have := Fintype.ofFinite V(T)
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  obtain ⟨hφ, hFD, hgen⟩ := hM
  have hg2 := IsFD.two_le_genus ⟨hφ, hFD, hgen⟩
  have hgH := genus_combinatorialType hG (by omega)
  obtain ⟨d', hd, -, -⟩ := id hFD
  obtain ⟨-, -, hET, hrk⟩ :=
    (DTMorphism.isFullDimensional_iff M.toDTMorphism hd hφ hG hg2 hTt).mp hFD
  have hfr : M.toDTMorphism.HasFullRank := by
    unfold DTMorphism.HasFullRank
    omega
  have hC := h.change_add_degree huv hg hcmM
  have hch : 0 ≤ M₀.toDTMorphism.change (contractVertex {t.val} u) :=
    finsum_nonneg fun A ↦ finsum_nonneg fun _ ↦ M₀.toDTMorphism.r_nonneg A
  -- Case {val w₀ = 0}
  have h0 : (T.contract {t.val}).degree (contractVertex {t.val} u).val ≠ 0 := by
    intro h0
    have hT₀ : ∀ s : E(T.contract {t.val}), False := by
      intro s
      obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet s.prop
      have hconn := (M₀.isTree).connected
      have hiso : ∀ y, (T.contract {t.val}).Reachable (contractVertex {t.val} u).val y →
          y = (contractVertex {t.val} u).val := by
        intro y hy
        obtain ⟨-, ⟨w⟩⟩ := reachable_def.mp hy
        cases w with
        | nil => rfl
        | cons e he w =>
          exfalso
          have hne :
              ((T.contract {t.val}).incidenceSet (contractVertex {t.val} u).val).Nonempty :=
            ⟨e, he.inc_left⟩
          have hfin : ((T.contract {t.val}).incidenceSet (contractVertex {t.val} u).val).Finite :=
            (Set.toFinite E(T.contract {t.val})).subset fun e he ↦ he.edge_mem
          rw [degree_eq_incidenceCount, incidenceCount_def] at h0
          exact (Set.ncard_pos hfin).mpr hne |>.ne' h0
      have hp := hiso p ((connected_iff_forall_reachable.mp hconn).2
        (contractVertex {t.val} u).prop hpq.left_mem)
      have hq := hiso q ((connected_iff_forall_reachable.mp hconn).2
        (contractVertex {t.val} u).prop hpq.right_mem)
      exact hpq.ne (hp.trans hq.symm)
    have hall : ∀ e : E(M.graph), e.val ∈ M.edgesAbove t := by
      intro e
      by_contra hne
      exact hT₀ ⟨e.val.1.val, e.val.1.prop, fun h' ↦ hne (Subtype.ext h')⟩
    have hS := h.cyclesLeave hg
    have hF : M.graph.IsForest := isForest_def.mpr fun w p hp ↦ by
      obtain ⟨f, hf, hfF⟩ := hS p hp
      exact hfF (hall ⟨f, p.edges_subset_edgeSet hf⟩)
    have h0g := ((isTree_iff_connected_and_genus_eq_zero M.graph).mp ⟨hG, hF⟩).2
    omega
  -- Case {val w₀ = 1}: one of `u, v` is a leaf and the other is divalent.
  have key : ∀ a b : V(T), T.IsLink t.val a.val b.val → T.degree a.val = 2 →
      T.degree b.val = 1 → False := by
    intro a b hab ha hb
    obtain ⟨s₁, s₂, hs12, hs⟩ := exists_inc_iff_of_degree_eq_two ha
    obtain ⟨t', ht'a, htt'⟩ : ∃ t' : E(T), T.Inc t'.val a.val ∧ t ≠ t' := by
      rcases (hs t).mp hab.inc_left with h' | h'
      · exact ⟨s₂, (hs s₂).mpr (.inr rfl), h' ▸ hs12⟩
      · exact ⟨s₁, (hs s₁).mpr (.inl rfl), h' ▸ hs12.symm⟩
    -- the edge of `H(M)` over `t` is a loop (Lemma 59) lying above `t`
    obtain ⟨h₀, hh₀⟩ := DTMorphism.HasFullRank.exists_passesOver _ hfr t
    obtain ⟨x, hx⟩ := (M.toDTMorphism.existsUnique_passesOver_of_leaf hG hTt hcmM hfr htt' ha hb
      hab.inc_left ht'a hab.inc_right).2.2.1 h₀ hh₀
    have hsub : h₀.val ⊆ M.edgesAbove t := fun e he ↦ by
      obtain ⟨e', -, he'⟩ := exists_eq_chain_of_mem_edgeSet h₀.prop
      have heE : e ∈ E(M.graph) := chain_subset_edgeSet e' (he' ▸ he)
      exact M.toDTMorphism.edgeMap_eq_of_passesOver_of_leaf hG hTt hcmM hfr htt' ha hb
        hab.inc_left ht'a hab.inc_right hh₀ (e := ⟨e, heE⟩) he
    -- contracting the edges above `t` keeps the genus, so no cycle of `H(M)` lies above `t`
    have hgH := genus_contract_combinatorialType_eq (Z := {c | c ⊆ M.edgesAbove t}) hG hg2
      (fun _ _ ↦ Iff.rfl) (h.genus_contract_eq hg)
    have hcl := cyclesLeave_of_genus_contract_eq hgH
    have hx' : (combinatorialType M.graph).IsLink h₀.val x x := hx
    obtain ⟨f, hf, hfZ⟩ := hcl (Walk.cons h₀.val hx' .nil)
      ((Walk.cons_isCycle_iff _ hx' .nil).2 ⟨(Walk.isPath_def .nil).2 (by simp), by simp⟩)
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hf
    subst hf
    exact hfZ hsub
  have hdeg := degree_contract_singleton huv huv.ne
  rw [← contractVertex_val] at hdeg
  have hu1 : 1 ≤ T.degree u.val := by
    simpa using card_le_degree (G := T) (x := u.val) {t} (by simpa using huv.inc_left)
  have hv1 : 1 ≤ T.degree v.val := by
    simpa using card_le_degree (G := T) (x := v.val) {t} (by simpa using huv.inc_right)
  have h1 : (T.contract {t.val}).degree (contractVertex {t.val} u).val ≠ 1 := by
    intro h1
    rw [h1] at hdeg
    by_cases hu2 : T.degree u.val = 2
    · exact key u v huv hu2 (by omega)
    · exact key v u huv.symm (by omega) (by omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Var26, §5.1 (L1192) and Lemma 5.1 (L1208–1214). If the limit loses one edge of `H`, then
`H(M₀)` has a unique 4-valent vertex `A` (`nd(A) = 4`, and `nd(B) ≤ 3` for every other `B`), `A`
lies above `w₀`, `r₀(A) = ch w₀ = 4 - val w₀`, and `r₀(B) = 0` for every other `B` above `w₀`.
(The lemma's last sentence, that the classes contracting to such a `B` are fixed by the base tree,
is DV19's {aux-r0}, L2935–2950.) -/
theorem nontrivalent_vertex (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph)) :
    ∃ A : V(M₀.graph), M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u ∧
      M₀.graph.ndDegree A.val = 4 ∧
      M₀.toDTMorphism.r A = 4 - ((T.contract {t.val}).degree (contractVertex {t.val} u).val : ℤ) ∧
      ∀ B : V(M₀.graph), B ≠ A → M₀.graph.ndDegree B.val ≤ 3 ∧
        (M₀.toDTMorphism.vertexMap B = contractVertex {t.val} u → M₀.toDTMorphism.r B = 0) := by
  classical
  have : Finite V(T) := Set.finite_coe_iff.mpr M.finite_vertexSet
  have : Finite E(T) := Set.finite_coe_iff.mpr M.finite_edgeSet
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite E(T.contract {t.val}) := Set.finite_coe_iff.mpr M₀.finite_edgeSet
  have : Finite V(T.contract {t.val}) := Set.finite_coe_iff.mpr M₀.finite_vertexSet
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hG := M.connected_graph
  have hG₀ := M₀.connected_graph
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hg2 : 2 ≤ M.graph.genus := hM.two_le_genus
  have hg2₀ : 2 ≤ M₀.graph.genus := hg ▸ hg2
  have hEM : (Nat.card E(combinatorialType M.graph) : ℤ) = 3 * M.graph.genus - 3 := by
    rw [hPM.2.1]; exact hPM.2.2.2.2.2.2
  -- the unique vertex of `G₀` with `nd = 4`
  obtain ⟨a₀, ha4, hle3⟩ := exists_ndDegree_eq_four hG₀ hg2₀ (by rw [hg]; omega)
  have hnd3 := ndDegree_le_three_of_card hG hg2 hEM
  -- the edge `h₁` of `H(M)` above `t`, and its two ends
  obtain ⟨h₁, hh₁, -⟩ := h.existsUnique_subset_edgesAbove hg hH
  obtain ⟨B₁, B₂, hl⟩ := exists_isLink_of_mem_edgeSet h₁.prop
  obtain ⟨⟨e₀, he₀, hch⟩, hB₁e, hB₂e, hends⟩ := combinatorialType_isLink.mp hl
  have hsub : chain M.graph e₀ ⊆ M.edgesAbove t := hch ▸ hh₁
  have hB₁m : B₁ ∈ chainEnds M.graph h₁.val := by rw [hends]; simp
  have hB₂m : B₂ ∈ chainEnds M.graph h₁.val := by rw [hends]; simp
  obtain ⟨y₁, hy₁, hB₁y⟩ := exists_inc_of_mem_chainEnds hB₁m
  obtain ⟨y₂, hy₂, hB₂y⟩ := exists_inc_of_mem_chainEnds hB₂m
  rw [hch] at hy₁ hy₂
  have hbelow : h.below B₁ = h.below B₂ := h.below_eq_of_inc_chain hsub hy₁ hy₂ hB₁y hB₂y
  -- `h₁` is no loop: contracting it would lower the genus of `H`
  have hB12 : B₁ ≠ B₂ := by
    rintro rfl
    have hgH := genus_contract_combinatorialType_eq (Z := {c | c ⊆ M.edgesAbove t}) hG hg2
      (fun _ _ ↦ Iff.rfl) (h.genus_contract_eq hg)
    obtain ⟨f, hf, hfZ⟩ := cyclesLeave_of_genus_contract_eq hgH (Walk.cons h₁.val hl .nil)
      ((Walk.cons_isCycle_iff _ hl .nil).2 ⟨(Walk.isPath_def .nil).2 (by simp), by simp⟩)
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hf
    subst hf
    exact hfZ hh₁
  -- the ends have `nd = 3`
  have hess3 : ∀ B ∈ essentialVertices M.graph, M.graph.ndDegree B = 3 := fun B hB ↦ by
    have h2 := two_le_degree_deleteDangling hG hB.1
    have := hnd3 B
    rw [ndDegree, ← degree_eq_incidenceCount] at this ⊢
    have := hB.2
    omega
  set B₀ : V(M₀.graph) := ⟨h.below B₁, M₀.mem_vertexSet_graph _⟩ with hB₀
  set C₁ : V(M.graph) := ⟨B₁, M.mem_vertexSet_graph _⟩
  set C₂ : V(M.graph) := ⟨B₂, M.mem_vertexSet_graph _⟩
  have hC₁ : ContractsTo M₀ M C₁ B₀ := (h.contractsTo_iff_below_eq _ _).mpr rfl
  have hC₂ : ContractsTo M₀ M C₂ B₀ := (h.contractsTo_iff_below_eq _ _).mpr hbelow.symm
  have hndB : ∀ {B}, B ∈ essentialVertices M.graph → ¬ M.graph.IsDanglingVertex B := fun hB hd ↦ by
    have := hB.1
    rw [vertexSet_deleteDangling] at this
    exact this.2 hd
  have hB₀nd : ¬ M₀.graph.IsDanglingVertex B₀.val := fun hd ↦
    hndB hB₁e ((h.isDanglingVertex_iff hg B₀).mp hd C₁ hC₁)
  -- `nd(B₀) ≥ 4` by Lemma 85, so `B₀` is the vertex with `nd = 4`
  have h85 := ndDegree_eq_finsum h hg B₀ hB₀nd
  have hfin : V(ndFibre M₀ M B₀).Finite := (Set.toFinite V(M.graph)).subset fun B hB ↦ hB.2.1
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h85
  have hmem₁ : B₁ ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr ⟨hndB hB₁e, _, hC₁⟩
  have hmem₂ : B₂ ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr ⟨hndB hB₂e, _, hC₂⟩
  have hpair := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun C ↦ ((M.graph.ndDegree C : ℤ) - 2))
    (Finset.insert_subset_iff.mpr ⟨hmem₁, Finset.singleton_subset_iff.mpr hmem₂⟩)
    fun C hC _ ↦ by
      have := two_le_ndDegree_of_not_isDanglingVertex hG ((Set.Finite.mem_toFinset hfin).mp hC).2.1
        ((Set.Finite.mem_toFinset hfin).mp hC).1
      omega
  rw [Finset.sum_pair hB12, hess3 B₁ hB₁e, hess3 B₂ hB₂e] at hpair
  have hB₀a : B₀.val = a₀ := by
    by_contra hne
    have := hle3 B₀.val hne
    omega
  -- the tree side: `B₁, B₂` lie above `u` or `v`, so `B₀` above `w₀`
  have hW : ∀ y : V(T), y = u ∨ y = v → contractVertex {t.val} y = contractVertex {t.val} u :=
    fun y hy ↦ by
      rcases hy with rfl | rfl
      · rfl
      · rw [Subtype.ext_iff, contractVertex_val, contractVertex_val, mk_eq_mk_iff_of_isLink huv]
        exact .inr rfl
  have hendT : ∀ x : V(T), T.Inc t.val x.val → x = u ∨ x = v := fun x hx ↦ by
    obtain ⟨z, hz⟩ := hx
    rcases hz.left_eq_or_eq huv with h' | h'
    · exact .inl (Subtype.ext h')
    · exact .inr (Subtype.ext h')
  have hend : ∀ {y B}, y ∈ M.edgesAbove t → M.graph.Inc y B → B.1 = u ∨ B.1 = v := by
    intro y B hy hB
    obtain ⟨hTi, -⟩ := M.graph_inc.mp hB
    rw [show y.1 = t from hy] at hTi
    obtain ⟨z, hz⟩ := hTi
    rcases hz.left_eq_or_eq huv with h' | h'
    · exact .inl (Subtype.ext h')
    · exact .inr (Subtype.ext h')
  have hp₁ := hend (hsub hy₁) (deleteDangling_inc_iff.mp hB₁y).1
  have hp₂ := hend (hsub hy₂) (deleteDangling_inc_iff.mp hB₂y).1
  have hB₀W : M₀.toDTMorphism.vertexMap B₀ = contractVertex {t.val} u := Subtype.ext
    (congrArg Subtype.val (hW B₁.1 hp₁))
  -- `ch w₀ = 4 - val w₀`, and the valencies of `u`, `v`
  have hcm := hM.isChangeMinimal
  have hdng := hPM.2.2.2.1
  have hnr := hPM.2.2.2.2.1
  have hC := h.change_add_degree huv hg hcm
  have hdeg := degree_contract_singleton huv huv.ne
  rw [← contractVertex_val] at hdeg
  have hval := degree_mem_of_card_add_one h huv hM hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hval
  have hdeg3 : ∀ p : V(T), T.degree p.val ≤ 3 := fun p ↦ by
    have := hcm p
    have := finsum_nonneg (fun A ↦ finsum_nonneg fun (_ : M.toDTMorphism.vertexMap A = p) ↦
      M.toDTMorphism.r_nonneg A)
    unfold DTMorphism.IsChangeMinimalAt at *
    unfold DTMorphism.change at *
    omega
  have hrW := M₀.toDTMorphism.r_le_change B₀
  rw [hB₀W] at hrW
  -- lower bounds on `r` in `G`
  have hrdef : ∀ C : V(M.graph), M.toDTMorphism.r C = ((M.graph.degree C.val : ℤ) - 2) -
      ((T.degree C.val.1.val : ℤ) - 2) * M.toDTMorphism.vertexIndex C := fun _ ↦ rfl
  have hr2 : ∀ C : V(M.graph), T.degree C.val.1.val = 2 → M.graph.ndDegree C.val = 3 →
      1 ≤ M.toDTMorphism.r C := fun C h2 h3 ↦ by
    rw [hrdef, h2]
    have := ndDegree_le_degree (G := M.graph) C.val
    push_cast
    omega
  have hrle : ∀ C : V(M.graph), ContractsTo M₀ M C B₀ → M.toDTMorphism.r C ≤
      M₀.toDTMorphism.r B₀ := fun C hC ↦ h.r_le_of_contractsTo huv hg B₀ hB₀W hC
  have hrpair : M.toDTMorphism.r C₁ + M.toDTMorphism.r C₂ ≤ M₀.toDTMorphism.r B₀ := by
    rw [h.r_eq_finsum huv hg B₀ hB₀W]
    change _ ≤ ∑ᶠ B ∈ {B | ContractsTo M₀ M B B₀}, M.toDTMorphism.r B
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    have hne : C₁ ≠ C₂ := fun h' ↦ hB12 (congrArg Subtype.val h')
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset_iff.mpr ⟨(Set.Finite.mem_toFinset _).mpr hC₁,
        Finset.singleton_subset_iff.mpr ((Set.Finite.mem_toFinset _).mpr hC₂)⟩)
      fun C _ _ ↦ M.toDTMorphism.r_nonneg C
  -- above a leaf no end of `h₁` lies (its `r` would be `≥ 4 > 2 = ch`)
  have hleafedge : ∀ (p : V(T)) {s : E(T)}, T.degree p.val = 1 → T.Inc t.val p.val →
      T.Inc s.val p.val → s = t := fun p s h1 ht hs ↦ by
    rw [degree_eq_incidenceCount, incidenceCount_def] at h1
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
    have h1' : s.val ∈ T.incidenceSet p.val := hs
    have h2' : t.val ∈ T.incidenceSet p.val := ht
    rw [ha, Set.mem_singleton_iff] at h1' h2'
    exact Subtype.ext (h1'.trans h2'.symm)
  have hnotleaf : ∀ C : V(M.graph), C.val ∈ essentialVertices M.graph →
      (∃ y ∈ M.edgesAbove t, M.graph.Inc y C.val) → T.degree C.val.1.val ≠ 1 := by
    rintro C hCe ⟨y, hy, hyC⟩ h1
    have htC : T.Inc t.val C.val.1.val := by
      have := (M.graph_inc.mp hyC).1
      rwa [show y.1 = t from hy] at this
    have hall : ∀ e ∈ M.graph.ndEdges C.val, M.toDTMorphism.edgeMap e = t := fun e he ↦
      hleafedge C.val.1 h1 htC (M.graph_inc.mp he.1).1
    have h4 := M.toDTMorphism.two_mul_ndDegree_sub_two_le_r hdng (A := C) htC hall
    rw [hess3 _ hCe] at h4
    have h5 := M.toDTMorphism.r_le_change C
    have h6 := hcm C.val.1
    unfold DTMorphism.IsChangeMinimalAt at h6
    change _ ≤ M.toDTMorphism.change C.val.1 at h5
    push_cast at h4
    omega
  have hu1 : 1 ≤ T.degree u.val := by
    simpa using card_le_degree (G := T) (x := u.val) {t} (by simpa using huv.inc_left)
  have hv1 : 1 ≤ T.degree v.val := by
    simpa using card_le_degree (G := T) (x := v.val) {t} (by simpa using huv.inc_right)
  have hpos : ∀ x : V(T), x = u ∨ x = v → 1 ≤ T.degree x.val := by
    rintro x (rfl | rfl) <;> assumption
  have hd₁ := hnotleaf C₁ hB₁e ⟨y₁, hsub hy₁, (deleteDangling_inc_iff.mp hB₁y).1⟩
  have hd₂ := hnotleaf C₂ hB₂e ⟨y₂, hsub hy₂, (deleteDangling_inc_iff.mp hB₂y).1⟩
  -- an inner vertex of `h₁` next to `B₁`, when both ends lie above the same end of `t`
  have hinner : B₁.1 = B₂.1 → ∃ C : V(M.graph), ContractsTo M₀ M C B₀ ∧
      ¬ M.graph.IsDanglingVertex C.val ∧ M.graph.ndDegree C.val = 2 ∧
      (∀ e ∈ M.graph.ndEdges C.val, M.toDTMorphism.edgeMap e = t) ∧
      T.Inc t.val C.val.1.val ∧ C.val.1 ≠ B₁.1 := by
    intro hp
    obtain ⟨Cv, hlink⟩ := id hB₁y
    have hlG := deleteDangling_le.isLink_mono hlink
    have hT := (M.graph_isLink.mp hlG).1
    rw [show y₁.1 = t from hsub hy₁] at hT
    set C : V(M.graph) := ⟨Cv, M.mem_vertexSet_graph _⟩
    have hCB : C.val.1 ≠ B₁.1 := fun h' ↦ T.not_isLoopAt _ _ (by
      have := hT
      rw [show Cv.1.val = B₁.1.val from congrArg Subtype.val h'] at this
      exact this)
    have hCmem : Cv ∈ V(M.graph.deleteDangling) := hlink.right_mem
    have hCess : Cv ∉ essentialVertices M.graph := fun hCe ↦ by
      have hfin : (h₁.val).Finite := (Set.toFinite E(M.graph)).subset (by
        rw [hch]; exact chain_subset_edgeSet _)
      have hess : (essentialVertices M.graph).Finite :=
        (Set.toFinite V(M.graph)).subset fun _ h ↦ vertexSet_deleteDangling_subset h.1
      have := mem_chainEnds_of_inc hfin hess (hch ▸ hy₁) hCe hlink.inc_right
      rw [hends] at this
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
      rcases this with h' | h'
      · exact hCB (congrArg Sigma.fst h')
      · exact hCB ((congrArg Sigma.fst h').trans hp.symm)
    have hC2 : M.graph.deleteDangling.degree Cv = 2 := by
      by_contra h2
      exact hCess ⟨hCmem, h2⟩
    have hCnd : ¬ M.graph.IsDanglingVertex Cv := by
      rw [vertexSet_deleteDangling] at hCmem
      exact hCmem.2
    refine ⟨C, (h.contractsTo_iff_below_eq _ _).mpr
      (h.below_eq_of_inc_chain hsub hy₁ hy₁ hlink.inc_right hB₁y), hCnd, ?_, fun e he ↦ ?_,
      hT.inc_right, hCB⟩
    · rw [ndDegree, ← degree_eq_incidenceCount]
      exact hC2
    · have heC : M.graph.deleteDangling.Inc e.val Cv := deleteDangling_inc_iff.mpr he
      have hstep : ChainStep M.graph y₁ e.val := ⟨Cv, hC2, hlink.inc_right, heC⟩
      have hech : e.val ∈ chain M.graph e₀ :=
        ⟨heC.edge_mem, hy₁.2.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)⟩
      exact hsub hech
  -- the lower bound `r₀(B₀) ≥ ch w₀`
  have hge : M₀.toDTMorphism.change (contractVertex {t.val} u) ≤ M₀.toDTMorphism.r B₀ := by
    by_cases hp : B₁.1 = B₂.1
    · obtain ⟨C, hCc, hCnd, hC2, hall, htC, hCB⟩ := hinner hp
      have hq1 : T.degree C.val.1.val = 1 := by
        by_contra hq
        have hnrC := hnr C hCnd hq
        unfold DTMorphism.NoReturnAt at hnrC
        have : (M.toDTMorphism.edgeMap '' M.graph.ndEdges C.val).ncard ≤ 1 := by
          refine (Set.ncard_le_ncard (t := {t}) (fun s hs ↦ ?_) (Set.toFinite _)).trans
            (Set.ncard_singleton _).le
          obtain ⟨e, he, rfl⟩ := hs
          exact hall e he
        omega
      have h4 := M.toDTMorphism.two_mul_ndDegree_sub_two_le_r hdng (A := C) htC hall
      rw [hC2] at h4
      have h5 := hrle C hCc
      -- the end of `t` below `B₁` has valency `val w₀ + 1 ≤ 3`, so `val w₀ = 2`
      have hsum : T.degree B₁.1.val + T.degree C.val.1.val =
          (T.contract {t.val}).degree (contractVertex {t.val} u).val + 2 := by
        have hC1 := hendT C.val.1 htC
        rcases hp₁ with h' | h' <;> rcases hC1 with h'' | h''
        · exact absurd (h''.trans h'.symm) hCB
        · rw [h', h'']; omega
        · rw [h', h'']; omega
        · exact absurd (h''.trans h'.symm) hCB
      have := hdeg3 B₁.1
      push_cast at h4 hC
      omega
    · -- the ends lie above the two ends of `t`; each divalent one has `r ≥ 1`
      have hsum : T.degree B₁.1.val + T.degree B₂.1.val =
          (T.contract {t.val}).degree (contractVertex {t.val} u).val + 2 := by
        rcases hp₁ with h' | h' <;> rcases hp₂ with h'' | h''
        · exact absurd (h'.trans h''.symm) hp
        · rw [h', h'']; omega
        · rw [h', h'']; omega
        · exact absurd (h'.trans h''.symm) hp
      have hd₁' : T.degree B₁.1.val ≠ 1 := hd₁
      have hd₂' : T.degree B₂.1.val ≠ 1 := hd₂
      have hp1 := hpos B₁.1 hp₁
      have hp2 := hpos B₂.1 hp₂
      have hb₁ : 3 - (T.degree B₁.1.val : ℤ) ≤ M.toDTMorphism.r C₁ := by
        have := hdeg3 B₁.1
        rcases (by omega : T.degree B₁.1.val = 2 ∨ T.degree B₁.1.val = 3) with h2 | h3
        · have := hr2 C₁ h2 (hess3 _ hB₁e); rw [h2]; push_cast; omega
        · have := M.toDTMorphism.r_nonneg C₁; rw [h3]; push_cast; omega
      have hb₂ : 3 - (T.degree B₂.1.val : ℤ) ≤ M.toDTMorphism.r C₂ := by
        have := hdeg3 B₂.1
        rcases (by omega : T.degree B₂.1.val = 2 ∨ T.degree B₂.1.val = 3) with h2 | h3
        · have := hr2 C₂ h2 (hess3 _ hB₂e); rw [h2]; push_cast; omega
        · have := M.toDTMorphism.r_nonneg C₂; rw [h3]; push_cast; omega
      omega
  -- conclusion
  refine ⟨B₀, hB₀W, by rw [hB₀a]; exact ha4, by omega, fun B hB ↦ ⟨?_, fun hBW ↦ ?_⟩⟩
  · exact hle3 _ fun h' ↦ hB (Subtype.ext (h'.trans hB₀a.symm))
  · have h1 := M₀.toDTMorphism.r_add_r_le_change hB (hBW.trans hB₀W.symm)
    rw [hBW] at h1
    have := M₀.toDTMorphism.r_nonneg B
    omega

end IsLimit

/-- Var26, §5 (implicit in the proof of Lemma 5.2, L1319). If the limit loses one edge of `H`,
every member of `P*(M₀)` is full-dimensional, so `P*(M₀) = C*(M₀)`. In a compatible labelling
(DV19, Remark 72) the row of the contracted edge of `H(N)` vanishes off the column of the
contracted edge `t'`, and the complementary minors of `A_N` and `A_M` agree (DV19, Lemma 69), so
`det A_N` is a nonzero multiple of `det A_M ≠ 0`. -/
theorem InPStar.isFD_of_card_add_one {α' β' : Type*} {T' : Graph α' β'} [T'.Loopless]
    [Fintype E(T')] {N : GluingDatum T' d} (hN : N.InPStar g M₀) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph)) :
    N.IsFD g := by
  classical
  obtain ⟨hP, t', M', hl, ⟨φ⟩⟩ := hN
  have : (T'.contract {t'.val}).Loopless := M'.isTree.loopless
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hgM' : M'.graph.genus = N.graph.genus := by
    rw [← φ.toGraphIso.genus_eq, hg, hM.2.2, hP.2.1]
  have hcard : Nat.card E(combinatorialType M'.graph) + 1 =
      Nat.card E(combinatorialType N.graph) := by
    have h1 := Nat.card_congr φ.typeEdgeEquiv
    have h2 := hP.2.2.2.2.2.2
    have h3 := hPM.2.2.2.2.2.2
    omega
  obtain ⟨h₁, hh₁, -⟩ := hl.existsUnique_subset_edgesAbove hgM' hcard
  have : Finite E(T.contract {t.val}) :=
    ((Set.toFinite E(T)).subset fun x hx ↦ (show x ∈ E(T) \ {t.val} from hx).1).to_subtype
  have := Fintype.ofFinite E(T.contract {t.val})
  have : Finite E(T'.contract {t'.val}) :=
    ((Set.toFinite E(T')).subset fun x hx ↦ (show x ∈ E(T') \ {t'.val} from hx).1).to_subtype
  have := Fintype.ofFinite E(T'.contract {t'.val})
  have hfr₀ : M₀.toDTMorphism.HasFullRank := h.hasFullRank hg hM.hasFullRank
  have hfrM' : M'.toDTMorphism.HasFullRank := by
    unfold DTMorphism.HasFullRank at hfr₀ ⊢
    rw [φ.rank_edgeLengthMatrix_eq, hfr₀]
    exact (Fintype.card_congr φ.tree.edgeEquiv).symm
  have hfrN := hl.hasFullRank_of_subset_edgesAbove hgM' hfrM' hh₁
  -- a labelling of `N`, and `det ≠ 0` from the full rank
  have hm : Nat.card E(combinatorialType N.graph) = Fintype.card E(T') := by
    have h2 := hP.2.2.2.2.2.2
    have h4 := hP.2.2.2.2.2.1
    omega
  have := Fintype.ofFinite E(combinatorialType N.graph)
  let Lb : N.Labelling (Fintype.card E(T')) (Fintype.card E(T')) :=
    ⟨Fintype.equivFin E(T'),
      (Fintype.equivFin _).trans (finCongr (by rw [← Nat.card_eq_fintype_card, hm]))⟩
  refine (hP.isFD_iff_det_ne_zero hM.two_mul_degree_eq Lb).mpr ?_
  have hrk : Lb.matrix.rank = Fintype.card E(T') := by
    rw [Labelling.matrix, Matrix.rank_reindex]
    exact hfrN
  have hu : IsUnit Lb.matrix := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hrk))
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

namespace CompatibleMember

variable {L : M.Labelling m m}

/-- The edge `x` of `G₀` at `A₀`, carried by the isomorphism `f : M₀ → M^(q)₀` of limits to an edge
`(s, [j])` of `G^(q)₀` and lifted to the edge `(s, [j])` of `G^(q)` (the paper identifies the two),
arrives at the vertex `B` of `G^(q)`, which contracts to `f(A₀)`. As in
`DV19.GluingDatum.CompatibleMember.HasPictureVia`. -/
def AttachesVia (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) {A₀ : V(M₀.graph)}
    (x : M₀.graph.ndEdges A₀.val) (B : V(N.datum.graph)) : Prop :=
  N.limit.ContractsTo N.datum B (f.toGraphIso.vertexEquiv A₀) ∧
    ∃ (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
      f.graphEdge x.val.val = ⟨s, Quotient.mk _ j⟩ ∧
        N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ B.val

/-- Var26, §5.1 (L1229–1234): the member `N`, read through `f : M₀ → M^(q)₀`, *resolves `A₀` with
`S` at one end*: `H(N)` has an edge `h₁` lying above the contracted edge `t'`, and two edges of
`G₀` at `A₀` lie in `S` together (or outside it together) exactly when they arrive at the same
end of `h₁`, that is, when their vertices are joined by non-dangling edges above `t'` outside
`h₁`. With `S = {e₂, e_i}` this is the paper's `H_{2,i}`: Type I, II, III for `i = 3, 4, 5`.

The paper puts `h_i` "at `A₁`". This reads it through the edges `e_i` of `G` instead of the edges
`h_i` of `H`, which keeps the two ends of a loop `h_i` of `H(M₀)` at `A₀` apart, and needs no
path order on the fibre: Lean's Lemma 86 (`ndFibre` a path) assumes `nd(A₀) ≤ 3`. -/
def HasSplitVia (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (A₀ : V(M₀.graph))
    (S : Set (M₀.graph.ndEdges A₀.val)) : Prop :=
  ∃ h₁ : E(combinatorialType N.datum.graph), h₁.val ⊆ N.datum.edgesAbove N.edge ∧
    ∀ x y B B', N.AttachesVia f x B → N.AttachesVia f y B' →
      ((x ∈ S ↔ y ∈ S) ↔
        (N.datum.graph.restrict {e | e.1 = N.edge ∧ ¬ N.datum.graph.IsDanglingEdge e ∧
          e ∉ h₁.val}).Reachable B.val B'.val)

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A split and its complement are the same Type: `HasSplitVia` only asks which pairs of edges lie
on the same side. -/
theorem hasSplitVia_compl_iff (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (A₀ : V(M₀.graph))
    (S : Set (M₀.graph.ndEdges A₀.val)) : N.HasSplitVia f A₀ Sᶜ ↔ N.HasSplitVia f A₀ S := by
  constructor <;> rintro ⟨h₁, hsub, H⟩ <;> refine ⟨h₁, hsub, fun x y B B' hx hy ↦ ?_⟩ <;>
    rw [← H x y B B' hx hy] <;> simp only [Set.mem_compl_iff, not_iff_not]

omit [(T.contract {t.val}).Loopless] in
/-- Var26, Lemma 5.2(1) (L1303–1322), in compatible labellings: with `h₁` the edge of `H(M)` above
`t`, `det A^(q)` is proportional to the entry of `A^(q)` at `h₁` and `t₁` (the labels `λ(h₁)` and
`λ(t)` are those of the contracted edges of every member), with the same factor for all members.
The paper writes this as `k₁ det A^(q) = k₁' det A^(q')`, where that entry is `1 / k₁` (and `2`,
`k₁ = 1/2`, when `t₁` is a leaf edge). -/
theorem det_mul_eq_of_card_add_one (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (h₁ : E(combinatorialType M.graph)) (hh₁ : h₁.val ⊆ M.edgesAbove t)
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀) :
    N.labelling.matrix.det * N'.labelling.matrix (L.source h₁) (L.tree t) =
      N'.labelling.matrix.det * N.labelling.matrix (L.source h₁) (L.tree t) := by
  classical
  obtain ⟨f, hf⟩ := N.compatibleAt.2.2.2.2.2
  obtain ⟨f', hf'⟩ := N'.compatibleAt.2.2.2.2.2
  have hgN := N.genus_limit_eq hM hg hN f
  have hgN' := N'.genus_limit_eq hM hg hN' f'
  set r := L.source h₁
  set c := L.tree t
  -- the matrices agree off the column of `t` (Lemma 69)
  have hagree : ∀ i j, j ≠ c → N.labelling.matrix i j = N'.labelling.matrix i j := fun i j hj ↦
    (N.compatibleAt.matrix_apply_of_ne hg hgN i hj).symm.trans
      (N'.compatibleAt.matrix_apply_of_ne hg hgN' i hj)
  -- the row of the contracted edge of `H` vanishes off that column
  have hrow : ∀ (N₁ : CompatibleMember L M₀) (f₁ : M₀.Iso N₁.limit),
      CompatibleVia L N₁.labelling f₁ → N₁.limit.graph.genus = N₁.datum.graph.genus →
      ∀ j, j ≠ c → N₁.labelling.matrix r j = 0 := by
    intro N₁ f₁ hf₁ hgN₁ j hj
    change N₁.datum.toDTMorphism.edgeLengthMatrix (N₁.labelling.source.symm r)
      (N₁.labelling.tree.symm j) = 0
    unfold DTMorphism.edgeLengthMatrix
    refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
    rw [finsum_eq_if]
    refine ite_eq_right_iff.mpr fun ⟨he, hmap⟩ ↦ absurd ?_ hj
    have h1 := CompatibleMember.fst_eq_edge_of_mem_source_symm hg hgN₁ f₁ hf₁ hh₁ he
    have h2 : N₁.labelling.tree.symm j = N₁.edge := hmap.symm.trans h1
    rw [show c = N₁.labelling.tree N₁.edge from N₁.compatibleAt.2.2.1, ← h2,
      Equiv.apply_symm_apply]
  -- cofactor expansion along that row
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := r.pos; omega⟩
  have key : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, (∀ j, j ≠ c → A r j = 0) →
      A.det = (-1) ^ (r + c : ℕ) * A r c * (A.submatrix r.succAbove c.succAbove).det := by
    intro A hA
    rw [Matrix.det_succ_row A r, Finset.sum_eq_single c (fun j _ hj ↦ by rw [hA j hj]; ring)
      (fun h ↦ absurd (Finset.mem_univ c) h)]
  have hsub : N.labelling.matrix.submatrix r.succAbove c.succAbove =
      N'.labelling.matrix.submatrix r.succAbove c.succAbove :=
    Matrix.ext fun i k ↦ hagree _ _ (Fin.succAbove_ne c k)
  rw [key _ (hrow N f hf hgN), key _ (hrow N' f' hf' hgN'), hsub]
  ring

/-- Var26, §5 (L1324–1950, implicit in each case): at a non-trivalent limit a member is fixed, as a
branch, by its side at `w₀` and its picture above the 4-valent vertex `A`, both read through its
identification: by Lemma 5.1 every other vertex above `w₀` has `r₀ = 0`, and its classes are fixed
by the base tree (DV19, {aux-r0}). The analogue of the U rows of DV19 Lemma 83
(`DV19.GluingDatum.W4.members_unique` and its twins), with branches. -/
theorem members_unique_of_card_add_one {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (A : V(M₀.graph)) (hA : M₀.graph.ndDegree A.val = 4) (N N' : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') (x : V(N.tree)) (hx : N.tree.Inc N.edge.val x.val)
    (x' : V(N'.tree)) (hx' : N'.tree.Inc N'.edge.val x'.val)
    (hS : N.side f x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u)
    (P : LocalPicture M₀ A m) (hP : N.HasPictureVia f A P) (hP' : N'.HasPictureVia f' A P) :
    N.SameBranchVia f N' f' := by
  obtain ⟨y₀, hl⟩ := hx
  obtain ⟨y₀', hl'⟩ := hx'
  obtain ⟨A₁, -, hA₁4, -, hrest⟩ := IsLimit.nontrivalent_vertex h huv hM hg hH
  obtain rfl : A = A₁ := by
    by_contra hne
    have := (hrest A hne).1
    omega
  refine sameBranchVia_of_pictures h huv hM hg hN hN' f f' (y := ⟨y₀, hl.right_mem⟩) hl
    (y' := ⟨y₀', hl'.right_mem⟩) hl' hS fun A₀ hA₀ hnd ↦ ?_
  by_cases hA₀A : A₀ = A
  · subst hA₀A
    exact ⟨P, hP, hP'⟩
  · obtain ⟨hnd₃, hr⟩ := hrest A₀ hA₀A
    exact exists_hasPictureVia_of_side_eq h huv hM hg hN hN' f f' hf hf'
      (y := ⟨y₀, hl.right_mem⟩) hl (y' := ⟨y₀', hl'.right_mem⟩) hl' hS hA₀ hnd (hr hA₀) hnd₃

/-- The converse of `DV19.GluingDatum.CompatibleMember.members_unique_of_card_add_one`: one
branch has one side and one set of pictures above `w₀`. The isomorphism `ψ` of a branch carries
the end `x` of the contracted edge to an end `x'`, the side through `f` to the side through `f'`,
and (with compatible identifications, which carry the labels) a picture through `f` at a vertex
`A₀` above `w₀` to the same picture through `f'`
(`DV19.GluingDatum.CompatibleMember.hasPictureVia_of_iso`). So distinct data give distinct
branches. Restricted to `A₀` above `w₀`: there `f` and `f'` both put `A₀` above the contracted
vertex, which fixes the fibre that `ψ` carries. -/
theorem SameBranchVia.side_picture (hM : M.IsFD g) (h : M₀.IsLimit M) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hg : M₀.graph.genus = M.graph.genus)
    {N N' : CompatibleMember L M₀} (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    {f : M₀.Iso N.limit} (hf : CompatibleVia L N.labelling f) {f' : M₀.Iso N'.limit}
    (hf' : CompatibleVia L N'.labelling f') (hb : N.SameBranchVia f N' f') (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) :
    ∃ x' : V(N'.tree), N'.tree.Inc N'.edge.val x'.val ∧ N'.side f' x' = N.side f x ∧
      ∀ A₀ : V(M₀.graph), M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u →
        ∀ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P → N'.HasPictureVia f' A₀ P := by
  obtain ⟨ψ, hψt, hψc, hψs⟩ := hb
  have hgN := N.genus_limit hM hg hN f
  have hgN' := N'.genus_limit hM hg hN' f'
  refine ⟨ψ.tree.vertexEquiv x, ?_, ?_, fun A₀ hA₀ P hP ↦ hasPictureVia_of_iso h huv hg
    hM.isChangeMinimal hN.1.2.2.1 hN'.1.2.2.1 hgN hgN' hf hf' hψt hψc hψs hA₀ hP⟩
  · have := (ψ.tree.map_inc_iff N.edge x).mpr hx
    rwa [hψt] at this
  · ext s
    change N'.tree.Inc (ofContractEdge (f'.tree.edgeEquiv s)).val (ψ.tree.vertexEquiv x).val ↔
      N.tree.Inc (ofContractEdge (f.tree.edgeEquiv s)).val x.val
    rw [← hψc s]
    exact ψ.tree.map_inc_iff _ _

end CompatibleMember

end GluingDatum

end DV19
