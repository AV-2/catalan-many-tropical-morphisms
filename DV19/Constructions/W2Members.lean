/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W3
public import DV19.ForMathlib.Graph.IncMultIso

/-!
# The members of Case {w2}

DV19, §6.7, Case {w2}, part E: the members of `P*(M₀)` listed in the leaves, built by regrowing
`M₀` at `w₀` with the slots of Case {w3} (Constructions/W3Members). Design Each export proves the
conclusion of `members_exist` row of Constructions/W2, with the picture computed for the member,
so the E rows do not depend on the C rows.

## Main definitions and results

* `DV19.GluingDatum.CompatibleMember.HasPictureVia.edgeData_eq_map`: the edge data of a picture,
  read off an enumeration of the non-dangling edges above `t₁`.
* `DV19.GluingDatum.CompatibleMember.HasPictureVia.attach_eq_attach_iff`,
  `.HasPictureVia.edgesAt_attach_eq_map`: the attach partition and the edges at `B_(attach ε)` of a
  picture, read off the member; `DV19.GluingDatum.regrowVia_attach_eq_attach_iff` for a regrown
  member (for the U row {w2}).
* `DV19.GluingDatum.regrowVia_label_eq`: the label of a chain of a regrown member that contains an
  old edge.
* `DV19.GluingDatum.isChangeMinimal_regrowDatum_of_le`: change-minimality from lower bounds on the
  changes at the new vertices (Prop. 64).
* `DV19.GluingDatum.W3.r_slot_u`, `.r_slot_v`, `.r_slot_v_of_not_mem`: `r` of the cells of a slot
  member.
* `DV19.GluingDatum.W2.exists_slot_member_pic`: a slot member with its picture.
* `DV19.GluingDatum.W2.exists_whole_member`, `.exists_vsplit_member`: two kinds of members, `A₀`
  whole on both sides, and `A₀` whole above `u` split by `∼β` above `v`.
* `DV19.GluingDatum.W2.exists_usplit_member`: `A₀` whole above `v`, split above `u` by a labelling.
* `DV19.GluingDatum.W2.exists_mm_member`, `.exists_mm_member_of`: Base II.2.M of {w2-r2-nd3-M},
  `A₀` split on both sides, in a copy of `M₀` relabelled beyond `β` (`relabelBranch`).
* `DV19.GluingDatum.W2.R1.Nd3.exists_member`, `.R1.Nd2.exists_member`: the members of the leaves
  of Case {w2-r1}.
* `DV19.GluingDatum.W2.R2.P.exists_member`, `.R2.Nd2P.exists_member`: the members of the leaves
  {w2-r2-nd3-P} and {w2-r2-nd2-P}.
* `DV19.GluingDatum.W2.leafRegrowSetoids`, `.exists_leaf_member`, `.exists_leaf_member_of`: the
  members on `T_∅` (Base I, side `∅`): `u` a leaf with one cell `{jx, jy}` (`r = 2`).
* `DV19.GluingDatum.W2.R2.M.exists_member`: the members of Bases I and II of {w2-r2-nd3-M};
  `.R2.M11.exists_member`, `.R2.M1k.exists_member`, `.R2.Mkk.exists_member`: its three leaves.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

section PictureData

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {m : ℕ} {M : GluingDatum T d}
  {L : M.Labelling m m} {M₀ : GluingDatum (T.contract {t.val}) d}

/-- The edges of the fibre `ndG^q_{A'}` are the non-dangling edges above `t₁` into `A'`. -/
theorem CompatibleMember.mem_edgeSet_ndFibre_iff (N : CompatibleMember L M₀)
    (A' : V(N.limit.graph)) (z : E(N.datum.graph)) :
    z.val ∈ E(ndFibre N.limit N.datum A') ↔
      z ∈ N.edgesAboveInto A' ∧ ¬ N.datum.graph.IsDanglingEdge z.val := by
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

/-- The fibre `ndG^q_{A'}` has at most as many edges as a finite set `X` that contains every
non-dangling edge above `t₁` into `A'`. -/
theorem CompatibleMember.card_edgeSet_ndFibre_le (N : CompatibleMember L M₀)
    (A' : V(N.limit.graph)) (X : Finset E(N.datum.graph))
    (hX : ∀ z ∈ N.edgesAboveInto A', ¬ N.datum.graph.IsDanglingEdge z.val → z ∈ X) :
    Nat.card E(ndFibre N.limit N.datum A') ≤ X.card := by
  classical
  have hsub : ∀ e ∈ E(ndFibre N.limit N.datum A'), e ∈ E(N.datum.graph) := fun e he ↦ by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he
    exact (deleteDangling_isLink.mp hab.1.2).1.edge_mem
  let F : E(ndFibre N.limit N.datum A') → X := fun e ↦
    ⟨⟨e.val, hsub e.val e.prop⟩, by
      have := (N.mem_edgeSet_ndFibre_iff A' ⟨e.val, hsub e.val e.prop⟩).mp e.prop
      exact hX _ this.1 this.2⟩
  have hF : Function.Injective F := fun a b hab ↦ Subtype.ext (congrArg (fun x ↦ x.val.val) hab)
  have := Nat.card_le_card_of_injective F hF
  simpa using this

/-- The edge data of a picture, read off an enumeration `img` on a finite set `K` of the
non-dangling edges above `t₁` into `f(A₀)`, given the label `lab k` of the edge of `H` through
each `img k`. -/
theorem CompatibleMember.HasPictureVia.edgeData_eq_map {N : CompatibleMember L M₀}
    {f : M₀.Iso N.limit} {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) {ι : Type*} (K : Finset ι) (img : ι → E(N.datum.graph))
    (himg : Set.InjOn img K)
    (hX : ∀ z, z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge z.val ↔ ∃ k ∈ K, img k = z)
    (lab : ι → Fin m)
    (hlab : ∀ k ∈ K, ∀ hh : E(combinatorialType N.datum.graph), (img k).val ∈ hh.val →
      N.labelling.source hh = lab k) :
    P.edgeData = K.val.map fun k ↦ (N.datum.edgeIndex (img k), lab k) := by
  classical
  obtain ⟨B, e, -, he, -, hre, -, -, hsz, hl, -⟩ := hP
  have hex : ∀ k ∈ K, ∃ i, e i = img k := fun k hk ↦ (hre _).mpr ((hX _).mpr ⟨k, hk, rfl⟩)
  symm
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ K.nodup Finset.univ.nodup
    (fun k hk ↦ (hex k hk).choose) (fun _ _ ↦ Finset.mem_univ_val _) ?_ ?_ ?_
  · intro k₁ hk₁ k₂ hk₂ h12
    have := (hex k₁ hk₁).choose_spec
    rw [h12, (hex k₂ hk₂).choose_spec] at this
    exact himg hk₂ hk₁ this |>.symm
  · intro i _
    obtain ⟨k, hk, hki⟩ := (hX (e i)).mp ((hre (e i)).mp ⟨i, rfl⟩)
    exact ⟨k, hk, he ((hex k hk).choose_spec.trans hki)⟩
  · intro k hk
    have hik := (hex k hk).choose_spec
    obtain ⟨hh, hmem, hlh⟩ := hl (hex k hk).choose
    rw [hik] at hmem
    rw [← hsz, hik, ← hlh, hlab k hk hh hmem]

/-- The `edgeData` of a picture depends only on the member, the isomorphism `f` and the vertex:
it records the non-dangling edges above `t₁` into `f(A₀)` with their indices and labels
(`CompatibleMember.HasPictureVia.edgeData_eq_map`). -/
theorem CompatibleMember.HasPictureVia.edgeData_eq
    {N : CompatibleMember L M₀} {f : M₀.Iso N.limit} {A₀ : V(M₀.graph)}
    {P P' : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P)
    (hP' : N.HasPictureVia f A₀ P') : P.edgeData = P'.edgeData := by
  classical
  obtain ⟨B', e', -, he', -, hre', -, -, hsz', hl', -⟩ := id hP'
  rw [hP.edgeData_eq_map Finset.univ e' he'.injOn
    (fun z ↦ (hre' z).symm.trans ⟨fun ⟨k, hk⟩ ↦ ⟨k, Finset.mem_univ _, hk⟩,
      fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩) P'.edgeLabel fun k _ hh hmem ↦ by
      obtain ⟨h₀, hm₀, hl₀⟩ := hl' k
      have : hh = h₀ := Subtype.ext ((val_eq_chain_of_mem hmem).trans
        (val_eq_chain_of_mem hm₀).symm)
      rw [this]
      exact hl₀]
  unfold LocalPicture.edgeData
  congr 1
  funext k
  rw [hsz' k]

/-- The label of an edge of `H(G^(q))` through `z`: if the chain of `z` contains the edge of `G^(q)`
that `f` carries the sheet `[s, j]` to, the label is that of the edge of `H(M)` through `[s, j]`
(compatibility through `f`). -/
theorem CompatibleMember.label_eq_of_mem_chain {N : CompatibleMember L M₀} {f : M₀.Iso N.limit}
    (hf : CompatibleVia L N.labelling f) {s : E(T.contract {t.val})} {j : Fin d} {l : Fin m}
    {h₁ : E(combinatorialType M.graph)}
    (h₁m : (⟨ofContractEdge s, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val)
    (h₁l : L.source h₁ = l) {z : E(N.datum.graph)}
    (hz : (⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s j)⟩ :
      Σ s : E(N.tree), Quotient (N.datum.edgeRel s)) ∈ chain N.datum.graph z.val)
    (hh : E(combinatorialType N.datum.graph)) (hzh : z.val ∈ hh.val) :
    N.labelling.source hh = l := by
  rw [← h₁l]
  exact (hf.2 h₁ hh s j h₁m (by rw [val_eq_chain_of_mem hzh]; exact hz)).symm

end PictureData

section PictureAttach

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {L : M.Labelling m m} {M₀ : GluingDatum (T.contract {t.val}) d}

namespace CompatibleMember

/-- An edge of `G^(q)` over an edge of the limit meets at most one vertex contracting to a given
vertex of the limit: the tree is a forest, so its edge is not parallel to the contracted edge. -/
theorem eq_of_inc_edgeOver (N : CompatibleMember L M₀)
    (e₀ : Σ s : E(N.tree.contract {N.edge.val}), Quotient (N.limit.edgeRel s))
    {A A' : V(N.datum.graph)} {Z : V(N.limit.graph)}
    (hA : N.limit.ContractsTo N.datum A Z) (hA' : N.limit.ContractsTo N.datum A' Z)
    (h₁ : N.datum.graph.Inc (N.isLimit.edgeOver e₀) A.val)
    (h₂ : N.datum.graph.Inc (N.isLimit.edgeOver e₀) A'.val) : A = A' := by
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
  have hT := N.datum.isTree
  obtain ⟨s, c⟩ := e₀
  obtain ⟨j, rfl⟩ := Quotient.exists_rep c
  obtain ⟨⟨z, c₁⟩, hz⟩ := A
  obtain ⟨⟨z', c₂⟩, hz'⟩ := A'
  obtain ⟨i₁, rfl⟩ := Quotient.exists_rep c₁
  obtain ⟨i₂, rfl⟩ := Quotient.exists_rep c₂
  change N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ ⟨z, Quotient.mk _ i₁⟩ at h₁
  change N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ ⟨z', Quotient.mk _ i₂⟩ at h₂
  rw [graph_inc] at h₁ h₂
  obtain ⟨ht₁, k₁, hk₁e, hk₁v⟩ := h₁
  obtain ⟨ht₂, k₂, hk₂e, hk₂v⟩ := h₂
  have hZ : contractVertex {N.edge.val} z = contractVertex {N.edge.val} z' := hA.1.trans hA'.1.symm
  rw [Subtype.ext_iff, contractVertex_val, contractVertex_val, mk_eq_mk_iff_of_isLink' hab] at hZ
  -- over one end of the tree edge, the vertex is fixed by the class of the edge
  have key : z = z' →
      (⟨⟨z, Quotient.mk _ i₁⟩, hz⟩ : V(N.datum.graph)) = ⟨⟨z', Quotient.mk _ i₂⟩, hz'⟩ := by
    rintro rfl
    have h1 := Quotient.exact hk₁e
    have h2 := Quotient.exact hk₂e
    have hr := N.datum.refinement z (ofContractEdge s) ht₁
    have : N.datum.vertexRel z i₁ i₂ := (N.datum.vertexRel z).iseqv.trans
      ((N.datum.vertexRel z).iseqv.symm (Quotient.exact hk₁v)) ((N.datum.vertexRel z).iseqv.trans
        (hr ((N.datum.edgeRel _).iseqv.trans h1 ((N.datum.edgeRel _).iseqv.symm h2)))
        (Quotient.exact hk₂v))
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Quotient.sound this)))
  rcases hZ with hzz | ⟨hz₁, hz₂⟩
  · exact key (Subtype.ext hzz)
  · by_cases hzz : z.val = z'.val
    · exact key (Subtype.ext hzz)
    · exfalso
      have hl : N.tree.IsLink (ofContractEdge s).val z.val z'.val :=
        (isLink_iff_inc_and_inc_of_ne hzz).mpr ⟨ht₁, ht₂⟩
      have hab' : N.tree.IsLink N.edge.val z.val z'.val := by
        rcases hz₁ with h1 | h1 <;> rcases hz₂ with h2 | h2
        · exact absurd (h1.trans h2.symm) hzz
        · rw [h1, h2]; exact hab
        · rw [h1, h2]; exact hab.symm
        · exact absurd (h1.trans h2.symm) hzz
      have heq := hT.isForest.eq_of_isLink hl hab'
      exact s.prop.2 (Set.mem_singleton_iff.mpr heq.symm)

/-- DV19, §6.5–§6.7: the vertex `B_(attach ε)` of a picture is the vertex contracting to `f(A₀)`
that the edge of `G^(q)` over `f(ε)` meets. So two non-dangling edges at `A₀` attach to the same
vertex of the picture exactly when their edges over them meet the same vertex. -/
theorem HasPictureVia.attach_eq_attach_iff {N : CompatibleMember L M₀} {f : M₀.Iso N.limit}
    {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P)
    (ε ε' : M₀.graph.ndEdges A₀.val) {A A' : V(N.datum.graph)}
    (hA : N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε.val).val) A.val)
    (hAc : N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀))
    (hA' : N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε'.val).val) A'.val)
    (hA'c : N.limit.ContractsTo N.datum A' (f.toGraphIso.vertexEquiv A₀)) :
    P.attach ε = P.attach ε' ↔ A = A' := by
  obtain ⟨B, e, hBi, -, hBr, -, -, -, -, -, hatt⟩ := hP
  have hB : ∀ η : M₀.graph.ndEdges A₀.val,
      N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv η.val).val)
        (B (P.attach η)).val := by
    intro η
    obtain ⟨⟨⟨s', c⟩, hsc⟩, hη⟩ := η
    obtain ⟨j, rfl⟩ := Quotient.exists_rep c
    exact hatt _ (f.tree.edgeEquiv s') (f.edgePerm s' j) rfl
  have hBc : ∀ k, N.limit.ContractsTo N.datum (B k) (f.toGraphIso.vertexEquiv A₀) := fun k ↦
    ((hBr (B k)).mp ⟨k, rfl⟩).1
  have h1 : A = B (P.attach ε) := N.eq_of_inc_edgeOver _ hAc (hBc _) hA (hB ε)
  have h2 : A' = B (P.attach ε') := N.eq_of_inc_edgeOver _ hA'c (hBc _) hA' (hB ε')
  rw [h1, h2]
  exact hBi.eq_iff.symm

/-- DV19, §6.5–§6.7: the edges of a picture at `B_(attach ε)`, read off the member. If `img` lists
the non-dangling edges above `t₁` into `f(A₀)` at the vertex `A` that the edge over `f(ε)` meets,
with labels `lab`, then `edgesAt (attach ε)` is their multiset of sizes and labels. -/
theorem HasPictureVia.edgesAt_attach_eq_map {N : CompatibleMember L M₀} {f : M₀.Iso N.limit}
    {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P)
    (ε : M₀.graph.ndEdges A₀.val) {A : V(N.datum.graph)}
    (hA : N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε.val).val) A.val)
    (hAc : N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀))
    {ι : Type*} (K : Finset ι) (img : ι → E(N.datum.graph)) (himg : Set.InjOn img K)
    (hX : ∀ z, (z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge z.val ∧ N.datum.graph.Inc z.val A.val) ↔ ∃ k ∈ K, img k = z)
    (lab : ι → Fin m)
    (hlab : ∀ k ∈ K, ∀ hh : E(combinatorialType N.datum.graph), (img k).val ∈ hh.val →
      N.labelling.source hh = lab k) :
    P.edgesAt (P.attach ε) = K.val.map fun k ↦ (N.datum.edgeIndex (img k), lab k) := by
  classical
  obtain ⟨B, e, hBi, he, hBr, hre, hlink, -, hsz, hl, hatt⟩ := hP
  have hB : N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε.val).val)
      (B (P.attach ε)).val := by
    obtain ⟨⟨⟨s', c⟩, hsc⟩, hη⟩ := ε
    obtain ⟨j, rfl⟩ := Quotient.exists_rep c
    exact hatt _ (f.tree.edgeEquiv s') (f.edgePerm s' j) rfl
  have hAB : A = B (P.attach ε) :=
    N.eq_of_inc_edgeOver _ hAc ((hBr _).mp ⟨_, rfl⟩).1 hA hB
  -- the edge `e i` is at `A` exactly when `A` is one of its ends
  have hincA : ∀ i, N.datum.graph.Inc (e i).val A.val ↔
      i.castSucc = P.attach ε ∨ i.succ = P.attach ε := by
    intro i
    rw [hAB]
    constructor
    · intro hi
      rcases hi.eq_or_eq_of_isLink (hlink i) with h' | h'
      · exact .inl (hBi (Subtype.ext h').symm)
      · exact .inr (hBi (Subtype.ext h').symm)
    · rintro (h' | h')
      · rw [← h']; exact (hlink i).inc_left
      · rw [← h']; exact (hlink i).inc_right
  have hex : ∀ k ∈ K, ∃ i, e i = img k := fun k hk ↦ by
    obtain ⟨h1, h2, -⟩ := (hX (img k)).mpr ⟨k, hk, rfl⟩
    exact (hre _).mpr ⟨h1, h2⟩
  unfold LocalPicture.edgesAt
  symm
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ K.nodup (Finset.nodup _)
    (fun k hk ↦ (hex k hk).choose) (fun k hk ↦ ?_) ?_ ?_ ?_
  · rw [Finset.mem_val, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (hincA _).mp ?_⟩
    rw [(hex k hk).choose_spec]
    exact ((hX (img k)).mpr ⟨k, hk, rfl⟩).2.2
  · intro k₁ hk₁ k₂ hk₂ h12
    have := (hex k₁ hk₁).choose_spec
    rw [h12, (hex k₂ hk₂).choose_spec] at this
    exact himg hk₂ hk₁ this |>.symm
  · intro i hi
    rw [Finset.mem_val, Finset.mem_filter] at hi
    obtain ⟨h1, h2⟩ := (hre (e i)).mp ⟨i, rfl⟩
    obtain ⟨k, hk, hki⟩ := (hX (e i)).mp ⟨h1, h2, (hincA i).mpr hi.2⟩
    exact ⟨k, hk, he ((hex k hk).choose_spec.trans hki)⟩
  · intro k hk
    have hik := (hex k hk).choose_spec
    obtain ⟨hh, hmem, hlh⟩ := hl (hex k hk).choose
    rw [hik] at hmem
    rw [← hsz, hik, ← hlh, hlab k hk hh hmem]

end CompatibleMember

end PictureAttach

section RegrowAttach

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ M₀' : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {S : Set β} {hw : w ∈ V(T.contract {t.val})}

/-- The edge of a regrown member over an edge `f(ε)` of its limit, `f = φ ∘ isoRegrowLimit`: the
old edge `some s` of the regrown tree with the class of `φ(ε)`. -/
theorem regrowVia_edgeOver [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g)
    (ε : E(M₀.graph)) {s : E(T.contract {t.val})} {j : Fin d}
    (hε : φ.graphEdge ε.val = ⟨s, Quotient.mk _ j⟩) :
    (CompatibleMember.regrowVia L hM h hg hH φ R hP).isLimit.edgeOver
      ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).toGraphIso.edgeEquiv ε).val =
      ⟨⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩, Quotient.mk _ j⟩ := by
  obtain ⟨⟨e, c⟩, hm⟩ := ε
  obtain ⟨i, rfl⟩ := Quotient.exists_rep c
  rw [Iso.graphEdge_mk] at hε
  obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.mp hε
  have hij : M₀'.edgeRel (φ.tree.edgeEquiv e) (φ.edgePerm e i) j := Quotient.exact (eq_of_heq hc)
  rw [Iso.toGraphIso_edgeEquiv_apply, Iso.graphEdge_mk]
  have key : ∀ (X Y : E((T.contract {t.val}).regrow w S)), X = Y → ∀ a b,
      (regrowDatum R).edgeRel X a b →
      (⟨X, Quotient.mk _ a⟩ : Σ s : E((T.contract {t.val}).regrow w S),
        Quotient ((regrowDatum R).edgeRel s)) = ⟨Y, Quotient.mk _ b⟩ := by
    rintro X _ rfl a b hab
    exact congrArg (Sigma.mk X) (Quotient.sound hab)
  have hX : ofContractEdge ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).tree.edgeEquiv e) =
      ⟨some (φ.tree.edgeEquiv e).val,
        (some_mem_edgeSet_regrow hw).mpr (φ.tree.edgeEquiv e).prop⟩ := by
    apply Subtype.ext
    change ((φ.tree.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw).tree).edgeEquiv e).val =
      some (φ.tree.edgeEquiv e).val
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply]
    change ((contractRegrowIso (S := S) hw).symm.edgeEquiv (φ.tree.edgeEquiv e)).val = _
    rw [Graph.Iso.symm_edgeEquiv]
    rfl
  refine key _ _ hX _ _ ?_
  rw [hX]
  change regrowEdgeRel M₀' w S R.rt ⟨some (φ.tree.edgeEquiv e).val,
    (some_mem_edgeSet_regrow hw).mpr (φ.tree.edgeEquiv e).prop⟩ (φ.edgePerm e i) j
  rw [regrowEdgeRel_some R.rt (φ.tree.edgeEquiv e).prop]
  exact hij

/-- A vertex of a regrown member over an end of the new edge (`none` or `some w₀`), in the class
of a sheet of `[w₀, i₀]`, contracts to the image of `A₀ = [w₀, i₀]` in the limit. -/
theorem regrowVia_contractsTo [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g)
    {A₀ : V(M₀.graph)} {i₀ : Fin d} (hφA : φ.graphVertex A₀.val = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    {a : Option (Quot (T.ContractLink {t.val}))} (ha : a = none ∨ a = some w)
    (haV : a ∈ V((T.contract {t.val}).regrow w S)) {j : Fin d}
    (hj : M₀'.vertexRel ⟨w, hw⟩ i₀ j) :
    (CompatibleMember.regrowVia L hM h hg hH φ R hP).limit.ContractsTo
      (CompatibleMember.regrowVia L hM h hg hH φ R hP).datum
      ⟨⟨⟨a, haV⟩, Quotient.mk _ j⟩, (regrowDatum R).mem_vertexSet_graph _⟩
      ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).toGraphIso.vertexEquiv A₀) := by
  have hA' : ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).toGraphIso.vertexEquiv A₀).val =
      ⟨(isoRegrowLimit (M₀ := M₀') (S := S) hw).tree.vertexEquiv ⟨w, hw⟩, Quotient.mk _ i₀⟩ := by
    rw [Iso.toGraphIso_vertexEquiv_apply, Iso.graphVertex_trans, hφA]
    rfl
  -- the relation over the image of `w₀` in the limit is `∼w₀` of `M₀'`
  have hlim : ∀ i, Quotient.mk ((M₀'.regrowLimit S hw).vertexRel
      ((isoRegrowLimit (M₀ := M₀') (S := S) hw).tree.vertexEquiv ⟨w, hw⟩)) i =
      Quotient.mk _ i₀ ↔ M₀'.vertexRel ⟨w, hw⟩ i₀ i := by
    intro i
    rw [Quotient.eq]
    change M₀'.vertexRel ((contractRegrowIso (S := S) hw).vertexEquiv
      ((contractRegrowIso (S := S) hw).symm.vertexEquiv ⟨w, hw⟩)) i i₀ ↔ _
    rw [Graph.Iso.symm_vertexEquiv, Equiv.apply_symm_apply]
    exact ⟨fun h ↦ (M₀'.vertexRel _).symm h, fun h ↦ (M₀'.vertexRel _).symm h⟩
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [hA']
    change contractVertex _ _ = (contractRegrowIso (S := S) hw).symm.vertexEquiv ⟨w, hw⟩
    rw [Graph.Iso.symm_vertexEquiv]
    apply Subtype.ext
    change Quot.mk _ a = Quot.mk _ (some w)
    rcases ha with rfl | rfl
    · exact mk_none_eq_mk_some hw
    · rfl
  · rw [hA']
    refine (hlim i).mpr ?_
    have h1 : (regrowDatum R).vertexRel ⟨a, haV⟩ i j := Quotient.exact hi
    have h2 : M₀'.vertexRel ⟨w, hw⟩ i j := by
      rw [← R.sup_eq]
      rcases ha with rfl | rfl
      · exact (le_sup_right : R.rv ≤ R.ru ⊔ R.rv) h1
      · change regrowVertexRel M₀' w S R.ru R.rv ⟨some w, haV⟩ i j at h1
        rw [regrowVertexRel_self] at h1
        exact (le_sup_left : R.ru ≤ R.ru ⊔ R.rv) h1
    exact (M₀'.vertexRel _).trans hj ((M₀'.vertexRel _).symm h2)

/-- The vertex of a regrown member that the edge over an edge `φ(ε) = [s, j]` at `w₀` meets in the
fibre: over `some w₀` if `s ∈ S`, over `none` if not, in the class of `j`. -/
theorem regrowVia_inc_edgeOver [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g)
    (ε : E(M₀.graph)) {s : E(T.contract {t.val})} {j : Fin d}
    (hε : φ.graphEdge ε.val = ⟨s, Quotient.mk _ j⟩) (hs : (T.contract {t.val}).Inc s.val w)
    {a : Option (Quot (T.ContractLink {t.val}))}
    (ha : (s.val ∈ S ∧ a = some w) ∨ (s.val ∉ S ∧ a = none))
    (haV : a ∈ V((T.contract {t.val}).regrow w S)) :
    (regrowDatum R).graph.Inc
      ((CompatibleMember.regrowVia L hM h hg hH φ R hP).isLimit.edgeOver
        ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).toGraphIso.edgeEquiv ε).val)
      ⟨⟨a, haV⟩, Quotient.mk _ j⟩ := by
  rw [regrowVia_edgeOver L hM h hg hH φ R hP ε hε]
  refine (regrowDatum R).graph_inc.mpr ⟨?_, j, rfl, rfl⟩
  rcases ha with ⟨hsS, rfl⟩ | ⟨hsS, rfl⟩
  · exact regrow_inc_some_some.mpr ⟨hs, fun _ ↦ hsS⟩
  · exact regrow_inc_some_none.mpr ⟨hs, hsS⟩

/-- DV19, §6.7 (E rows): the attach partition of a picture of a regrown member. Two non-dangling
edges `ε`, `ε'` at `A₀`, with `φ(ε) = [s, j]` and `φ(ε') = [s', j']` for edges `s`, `s'` at `w₀` on
the same side of the new edge (both outside `S`, or both in `S`), attach to the same vertex
exactly when `j`, `j'` are related over that end: by `∼v` (outside `S`) or `∼u` (in `S`). -/
theorem regrowVia_attach_eq_attach_iff [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g)
    {A₀ : V(M₀.graph)} {i₀ : Fin d} (hφA : φ.graphVertex A₀.val = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    {P : LocalPicture M₀ A₀ m}
    (hPic : (CompatibleMember.regrowVia L hM h hg hH φ R hP).HasPictureVia
      (φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)) A₀ P)
    (ε ε' : M₀.graph.ndEdges A₀.val) {s s' : E(T.contract {t.val})} {j j' : Fin d}
    (hε : φ.graphEdge ε.val.val = ⟨s, Quotient.mk _ j⟩)
    (hε' : φ.graphEdge ε'.val.val = ⟨s', Quotient.mk _ j'⟩)
    (hs : (T.contract {t.val}).Inc s.val w) (hs' : (T.contract {t.val}).Inc s'.val w)
    (hj : M₀'.vertexRel ⟨w, hw⟩ i₀ j) (hj' : M₀'.vertexRel ⟨w, hw⟩ i₀ j') :
    (s.val ∉ S → s'.val ∉ S → (P.attach ε = P.attach ε' ↔ R.rv j j')) ∧
      (s.val ∈ S → s'.val ∈ S → (P.attach ε = P.attach ε' ↔ R.ru j j')) := by
  have key : ∀ {a : Option (Quot (T.ContractLink {t.val}))}
      (haV : a ∈ V((T.contract {t.val}).regrow w S)),
      (s.val ∈ S ∧ a = some w) ∨ (s.val ∉ S ∧ a = none) →
      (s'.val ∈ S ∧ a = some w) ∨ (s'.val ∉ S ∧ a = none) →
      (P.attach ε = P.attach ε' ↔ (regrowDatum R).vertexRel ⟨a, haV⟩ j j') := by
    intro a haV ha ha'
    have hav : a = none ∨ a = some w := by
      rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [.inr rfl, .inl rfl]
    rw [hPic.attach_eq_attach_iff ε ε'
      (A := ⟨⟨⟨a, haV⟩, Quotient.mk _ j⟩, (regrowDatum R).mem_vertexSet_graph _⟩)
      (A' := ⟨⟨⟨a, haV⟩, Quotient.mk _ j'⟩, (regrowDatum R).mem_vertexSet_graph _⟩)
      (regrowVia_inc_edgeOver L hM h hg hH φ R hP ε.val hε hs ha haV)
      (regrowVia_contractsTo L hM h hg hH φ R hP hφA hav haV hj)
      (regrowVia_inc_edgeOver L hM h hg hH φ R hP ε'.val hε' hs' ha' haV)
      (regrowVia_contractsTo L hM h hg hH φ R hP hφA hav haV hj'), Subtype.ext_iff,
      Sigma.mk.inj_iff, heq_eq_eq]
    exact ⟨fun h' ↦ Quotient.exact h'.2, fun h' ↦ ⟨rfl, Quotient.sound h'⟩⟩
  have hnV : none ∈ V((T.contract {t.val}).regrow w S) := Set.mem_insert _ _
  have hsV : some w ∈ V((T.contract {t.val}).regrow w S) := some_mem_vertexSet_regrow.mpr hw
  refine ⟨fun h1 h2 ↦ key hnV (.inr ⟨h1, rfl⟩) (.inr ⟨h2, rfl⟩), fun h1 h2 ↦ ?_⟩
  rw [key hsV (.inl ⟨h1, rfl⟩) (.inl ⟨h2, rfl⟩)]
  change regrowVertexRel M₀' w S R.ru R.rv ⟨some w, hsV⟩ j j' ↔ _
  rw [regrowVertexRel_self]

end RegrowAttach

section RegrowViaEdge

variable {α β : Type} {T : Graph α β} {d : ℕ} {t : E(T)}
  {M₀ M₀' : GluingDatum (T.contract {t.val}) d}
  {w : Quot (T.ContractLink {t.val})} {S : Set β} {hw : w ∈ V(T.contract {t.val})}

/-- The edge of a member regrown from a copy `M₀' ≅ M₀` (through `φ` fixing the tree, then
`isoRegrowLimit`) that the sheet `[s, j]` of `G₀` is carried to: `[some s, φ(j)]`. -/
theorem regrowVia_edge_eq (φ : M₀.Iso M₀') (hφ : ∀ s, φ.tree.edgeEquiv s = s)
    (R : RegrowSetoids M₀' w S hw) (s : E(T.contract {t.val})) (j : Fin d) :
    (⟨ofContractEdge ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).tree.edgeEquiv s),
      Quotient.mk _ ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).edgePerm s j)⟩ :
        Σ s : E((T.contract {t.val}).regrow w S), Quotient ((regrowDatum R).edgeRel s)) =
      ⟨⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩, Quotient.mk _ (φ.edgePerm s j)⟩ := by
  have key : ∀ X Y : E((T.contract {t.val}).regrow w S), X = Y → ∀ a : Fin d,
      (⟨X, Quotient.mk _ a⟩ : Σ s : E((T.contract {t.val}).regrow w S),
        Quotient ((regrowDatum R).edgeRel s)) = ⟨Y, Quotient.mk _ a⟩ := by
    rintro X Y rfl a; rfl
  refine (key _ _ (Subtype.ext ?_) _).trans rfl
  change (ofContractEdge ((φ.tree.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw).tree).edgeEquiv
    s)).val = some s.val
  rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, hφ]
  change ((contractRegrowIso (S := S) hw).symm.edgeEquiv s).val = some s.val
  rw [Graph.Iso.symm_edgeEquiv]
  rfl

/-- The label of a chain of a member regrown from a copy `M₀' ≅ M₀`: if the chain of `z` contains
the edge `[some s, φ(j₀)]`, any labelling compatible through `φ` and `isoRegrowLimit` gives it the
label of the edge of `H(M)` through `[s, j₀]`. -/
theorem regrowVia_label_eq {m : ℕ} [T.Loopless] {M : GluingDatum T d} {L : M.Labelling m m}
    (φ : M₀.Iso M₀') (hφ : ∀ s, φ.tree.edgeEquiv s = s) (R : RegrowSetoids M₀' w S hw)
    {L' : (regrowDatum R).Labelling m m}
    (hf : CompatibleVia L L' (φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)))
    {s : E(T.contract {t.val})} {j₀ j : Fin d} (hj : φ.edgePerm s j₀ = j) {l : Fin m}
    {h₁ : E(combinatorialType M.graph)}
    (h₁m : (⟨ofContractEdge s, Quotient.mk _ j₀⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val)
    (h₁l : L.source h₁ = l) {z : Σ s : E((T.contract {t.val}).regrow w S),
      Quotient ((regrowDatum R).edgeRel s)}
    (hz : (⟨⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩, Quotient.mk _ j⟩ :
      Σ s : E((T.contract {t.val}).regrow w S), Quotient ((regrowDatum R).edgeRel s)) ∈
        chain (regrowDatum R).graph z)
    (hh : E(combinatorialType (regrowDatum R).graph)) (hzh : z ∈ hh.val) : L'.source hh = l := by
  rw [← h₁l]
  refine (hf.2 h₁ hh s j₀ h₁m ?_).symm
  rw [val_eq_chain_of_mem hzh, regrowVia_edge_eq φ hφ R s j₀, hj]
  exact hz

end RegrowViaEdge

section RegrowChange

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} {w : α} {S : Set β}
  {hw : w ∈ V(T₀)} [T₀.Loopless]

/-- DV19, §6.4 and Prop. 64: a regrown member is change-minimal when its changes at the new
vertices are at least `cu`, `cv`, with `cu + cv = ch w₀` and `cu + val u = cv + val v = 3`. -/
theorem isChangeMinimal_regrowDatum_of_le (R : RegrowSetoids M₀ w S hw)
    (hcm₀ : ∀ y : V(T₀), y.val ≠ w → M₀.toDTMorphism.IsChangeMinimalAt y)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus) {cu cv : ℤ}
    (hsum : M₀.toDTMorphism.change ⟨w, hw⟩ = cu + cv)
    (hu3 : cu + (T₀.regrow w S).degree (some w) = 3) (hv3 : cv + (T₀.regrow w S).degree none = 3)
    (hu : cu ≤ (regrowDatum R).toDTMorphism.change ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩)
    (hv : cv ≤ (regrowDatum R).toDTMorphism.change
      ⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩) :
    (regrowDatum R).toDTMorphism.IsChangeMinimal := by
  have : ((T₀.regrow w S).contract {(regrowNewEdge S hw).val}).Loopless :=
    (M₀.regrowLimit S hw).isTree.loopless
  have hu' : some w ∈ V(T₀.regrow w S) := some_mem_vertexSet_regrow.mpr hw
  have hv' : none ∈ V(T₀.regrow w S) := by rw [vertexSet_regrow]; exact Set.mem_insert _ _
  have hlink : (T₀.regrow w S).IsLink (regrowNewEdge S hw).val
      (⟨some w, hu'⟩ : V(T₀.regrow w S)).val (⟨none, hv'⟩ : V(T₀.regrow w S)).val :=
    regrow_isLink_none_some_none hw
  have hg₁ : (M₀.regrowLimit S hw).graph.genus = (regrowDatum R).graph.genus := by
    rw [hgen, (regrowLimitIso (M₀ := M₀) (S := S) hw).toGraphIso.genus_eq]
  have hs := (isLimit_regrowLimit R).change_eq_add hlink hg₁
  rw [← (regrowLimitIso (M₀ := M₀) (S := S) hw).change_vertexEquiv] at hs
  have hw₀ : (regrowLimitIso (M₀ := M₀) (S := S) hw).tree.vertexEquiv
      (contractVertex {(regrowNewEdge S hw).val} ⟨some w, hu'⟩) = ⟨w, hw⟩ := rfl
  rw [hw₀, hsum] at hs
  refine isChangeMinimal_regrowDatum R hcm₀ ?_ ?_
  · unfold DTMorphism.IsChangeMinimalAt
    have : (regrowDatum R).toDTMorphism.change ⟨some w, hu'⟩ = cu := by
      change cu + cv = (regrowDatum R).toDTMorphism.change ⟨some w, hu'⟩ +
        (regrowDatum R).toDTMorphism.change ⟨none, hv'⟩ at hs
      omega
    rw [this]
    exact hu3
  · unfold DTMorphism.IsChangeMinimalAt
    have : (regrowDatum R).toDTMorphism.change ⟨none, hv'⟩ = cv := by
      change cu + cv = (regrowDatum R).toDTMorphism.change ⟨some w, hu'⟩ +
        (regrowDatum R).toDTMorphism.change ⟨none, hv'⟩ at hs
      omega
    rw [this]
    exact hv3

end RegrowChange

section W2Helpers

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {w : α}

/-- At a vertex with exactly two edges `a ≠ b`, a sum over the edges other than `a` is the term
at `b`. -/
theorem W2.finsum_inc_ne_of_two {X : Type*} [AddCommMonoid X] {aE bE : E(T₀)}
    (hI : ∀ e : E(T₀), T₀.Inc e.val w ↔ e = aE ∨ e = bE) (hab : aE ≠ bE) (F : E(T₀) → X) :
    ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e ≠ aE), F e = F bE := by
  classical
  rw [finsum_eq_single _ bE fun e he ↦ by
    rw [finsum_eq_if, ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    rcases (hI e).mp h1 with h | h
    · exact absurd h h2
    · exact absurd h he]
  rw [finsum_eq_if, ite_eq_left ⟨(hI bE).mpr (.inr rfl), hab.symm⟩]

/-- Two different vertices of `G₀` above one vertex of `T₀`: their `r` add up to at most the change
there. -/
theorem W2.r_add_r_le_change [T₀.Loopless] (M₀ : GluingDatum T₀ d) {A B : V(M₀.graph)}
    (hAB : A ≠ B)
    (h : M₀.toDTMorphism.vertexMap A = M₀.toDTMorphism.vertexMap B) :
    M₀.toDTMorphism.r A + M₀.toDTMorphism.r B ≤
      M₀.toDTMorphism.change (M₀.toDTMorphism.vertexMap A) := by
  classical
  have := Fintype.ofFinite V(M₀.graph)
  unfold DTMorphism.change
  rw [finsum_eq_sum_of_fintype]
  have hpos : ∀ C : V(M₀.graph), 0 ≤ ∑ᶠ (_ : M₀.toDTMorphism.vertexMap C =
      M₀.toDTMorphism.vertexMap A), M₀.toDTMorphism.r C := fun C ↦
    finsum_nonneg fun _ ↦ M₀.toDTMorphism.r_nonneg C
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {A, B})
    (fun C _ _ ↦ hpos C)
  rw [Finset.sum_pair hAB, finsum_eq_if, finsum_eq_if, ite_eq_left rfl, ite_eq_left h.symm] at this
  exact this

/-- At a divalent vertex `w`, two different edges at `w` are all the edges at `w`. -/
theorem W2.inc_iff_of_degree_two [T₀.Loopless] [Finite E(T₀)] (hdeg : T₀.degree w = 2)
    {aE bE : E(T₀)} (ha : T₀.Inc aE.val w) (hb : T₀.Inc bE.val w) (hab : aE ≠ bE) :
    ∀ e : E(T₀), T₀.Inc e.val w ↔ e = aE ∨ e = bE := by
  have hab' : aE.val ≠ bE.val := fun h' ↦ hab (Subtype.ext h')
  have hset : T₀.incidenceSet w = {aE.val, bE.val} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (T₀.finite_incidenceSet w)
    · rintro _ (rfl | rfl)
      exacts [ha, hb]
    · rw [Set.ncard_pair hab', ← incidenceCount_def, ← degree_eq_incidenceCount, hdeg]
  intro e
  constructor
  · intro he
    have : e.val ∈ T₀.incidenceSet w := he
    rw [hset] at this
    rcases this with h' | h'
    · exact .inl (Subtype.ext h')
    · exact .inr (Subtype.ext h')
  · rintro (rfl | rfl)
    exacts [ha, hb]

/-- If `ch w₀ = 2` and `r(A₀) = 1`, another vertex above `w₀` has `r ≥ 1`. -/
theorem W2.exists_r_pos_of_change [T₀.Loopless] (M₀ : GluingDatum T₀ d) {hw : w ∈ V(T₀)}
    {i₀ : Fin d} (hch : M₀.toDTMorphism.change ⟨w, hw⟩ = 2)
    (hr : M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ = 1) :
    ∃ i ∉ W3.wClass M₀ hw i₀,
      1 ≤ M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ := by
  classical
  by_contra hno
  push Not at hno
  have hzero : ∀ C : V(M₀.graph), M₀.toDTMorphism.vertexMap C = ⟨w, hw⟩ →
      C ≠ ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ → M₀.toDTMorphism.r C = 0 := by
    rintro ⟨⟨x, c⟩, hC⟩ hx hne
    change x = ⟨w, hw⟩ at hx
    subst hx
    obtain ⟨i, rfl⟩ := Quotient.exists_rep c
    have hi : i ∉ W3.wClass M₀ hw i₀ := fun hi ↦ hne (Subtype.ext (congrArg (Sigma.mk _)
      (Quotient.sound ((M₀.vertexRel _).symm hi))))
    have := hno i hi
    have := M₀.toDTMorphism.r_nonneg ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, hC⟩
    omega
  have : M₀.toDTMorphism.change ⟨w, hw⟩ = 1 := by
    unfold DTMorphism.change
    rw [finsum_eq_single _ ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ fun C hC ↦ by
      rw [finsum_eq_if]
      split_ifs with h'
      · exact hzero C h' hC
      · rfl]
    rw [finsum_eq_if, ite_eq_left (show M₀.toDTMorphism.vertexMap
      ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ = ⟨w, hw⟩ from rfl), hr]
  omega

/-- Three non-dangling edges `[τ₁, j₁] ≠ [τ₁, j₂]`, `[τ₃, j₃]` (`τ₁ ≠ τ₃`) at a vertex `[w, i₀]`
with `nd = 3` are all its non-dangling edges. -/
theorem W2.ndEdges_eq_three [T₀.Loopless] {M₀ : GluingDatum T₀ d} {hw : w ∈ V(T₀)}
    {i₀ : Fin d} {τ₁ τ₃ : E(T₀)} {j₁ j₂ j₃ : Fin d}
    (h₁ : (⟨⟨τ₁, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (h₂ : (⟨⟨τ₁, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (h₃ : (⟨⟨τ₃, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (h12 : ¬ M₀.edgeRel τ₁ j₁ j₂) (h13 : τ₁ ≠ τ₃)
    (hnd : M₀.graph.ndDegree ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ = 3) :
    (⟨⟨τ₁, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
        ⟨⟨τ₁, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ ∧
      (∀ j j', (⟨⟨τ₁, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
        ⟨⟨τ₃, Quotient.mk _ j'⟩, M₀.mem_edgeSet_graph' _⟩) ∧
      M₀.graph.ndEdges ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ =
        {⟨⟨τ₁, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩,
          ⟨⟨τ₁, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩,
          ⟨⟨τ₃, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩} := by
  have hne₁ : (⟨⟨τ₁, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
      ⟨⟨τ₁, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ := fun h' ↦
    h12 (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).2))
  have hne₂ : ∀ j j', (⟨⟨τ₁, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
      ⟨⟨τ₃, Quotient.mk _ j'⟩, M₀.mem_edgeSet_graph' _⟩ := fun j j' h' ↦
    h13 (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
  refine ⟨hne₁, hne₂, ?_⟩
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro _ (rfl | rfl | rfl)
    exacts [h₁, h₂, h₃]
  · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hne₁, hne₂ j₁ j₃⟩), Set.ncard_pair (hne₂ j₂ j₃)]

/-- Under the hypotheses of `ndEdges_eq_three`, every non-dangling sheet at `w₀` inside `A₀` lies
in one of the three edges. -/
theorem W2.mem_of_ndDegree_three [T₀.Loopless] {M₀ : GluingDatum T₀ d} {hw : w ∈ V(T₀)}
    {i₀ : Fin d} {τ₁ τ₃ : E(T₀)} {j₁ j₂ j₃ : Fin d}
    (h₁ : (⟨⟨τ₁, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (h₂ : (⟨⟨τ₁, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (h₃ : (⟨⟨τ₃, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (h12 : ¬ M₀.edgeRel τ₁ j₁ j₂) (h13 : τ₁ ≠ τ₃)
    (hnd : M₀.graph.ndDegree ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ = 3) :
    ∀ (s : E(T₀)) (k : Fin d), T₀.Inc s.val w → k ∈ W3.wClass M₀ hw i₀ →
      ¬ M₀.graph.IsDanglingEdge ⟨s, Quotient.mk _ k⟩ →
      (s = τ₁ ∧ (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)) ∨ (s = τ₃ ∧ M₀.edgeRel τ₃ j₃ k) := by
  intro s k hs hk hsk
  have hset := (W2.ndEdges_eq_three h₁ h₂ h₃ h12 h13 hnd).2.2
  have hmem : (⟨⟨s, Quotient.mk _ k⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ := ⟨W3.graph_inc_of_mem_wClass hs hk, hsk⟩
  rw [hset] at hmem
  rcases hmem with h' | h' | h' <;>
    obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.mp (congrArg Subtype.val h')
  · exact .inl ⟨rfl, .inl ((M₀.edgeRel _).symm (Quotient.exact (eq_of_heq h'')))⟩
  · exact .inl ⟨rfl, .inr ((M₀.edgeRel _).symm (Quotient.exact (eq_of_heq h'')))⟩
  · exact .inr ⟨rfl, (M₀.edgeRel _).symm (Quotient.exact (eq_of_heq h''))⟩

/-- Sheets above one edge of `T₀` at a vertex `[w, i₀]`: two different edges `[τ, j₁]`, `[τ, j₂]`
have sizes adding up to at most `|A₀|`. -/
theorem W2.edgeIndex_add_le [T₀.Loopless] {M₀ : GluingDatum T₀ d} {hw : w ∈ V(T₀)}
    {i₀ : Fin d} {τ : E(T₀)} {j₁ j₂ : Fin d} (hτ : T₀.Inc τ.val w)
    (h₁ : j₁ ∈ W3.wClass M₀ hw i₀) (h₂ : j₂ ∈ W3.wClass M₀ hw i₀) (h12 : ¬ M₀.edgeRel τ j₁ j₂) :
    {k | M₀.edgeRel τ j₁ k}.ncard + {k | M₀.edgeRel τ j₂ k}.ncard ≤
      (W3.wClass M₀ hw i₀).ncard := by
  classical
  have hne : (⟨⟨τ, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
      ⟨⟨τ, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ := fun h' ↦
    h12 (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).2))
  have := M₀.toDTMorphism.sum_edgeIndex_le_vertexIndex
    (A := ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩) (t := τ) hτ
    {⟨⟨τ, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩,
      ⟨⟨τ, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩} (by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨W3.graph_inc_of_mem_wClass hτ h₁, rfl⟩
      · exact ⟨W3.graph_inc_of_mem_wClass hτ h₂, rfl⟩)
  rw [Finset.sum_pair hne] at this
  change M₀.edgeIndex _ + M₀.edgeIndex _ ≤ M₀.vertexIndex _ at this
  rw [edgeIndex_mk, edgeIndex_mk, M₀.vertexIndex_mk] at this
  exact this

/-- Two non-dangling edges `[τ₂, j₂]`, `[τ₃, j₃]` (`τ₂ ≠ τ₃`) at a vertex `[w, i₀]` with `nd = 2`
are all its non-dangling edges; every non-dangling sheet at `w₀` inside `A₀` lies in one of them.
-/
theorem W2.mem_of_ndDegree_two [T₀.Loopless] {M₀ : GluingDatum T₀ d} {hw : w ∈ V(T₀)}
    {i₀ : Fin d} {τ₂ τ₃ : E(T₀)} {j₂ j₃ : Fin d}
    (h₂ : (⟨⟨τ₂, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (h₃ : (⟨⟨τ₃, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (h23 : τ₂ ≠ τ₃) (hnd : M₀.graph.ndDegree ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ = 2) :
    (⟨⟨τ₂, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
        ⟨⟨τ₃, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ ∧
      M₀.graph.ndEdges ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ =
        {⟨⟨τ₂, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩,
          ⟨⟨τ₃, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩} ∧
      ∀ (s : E(T₀)) (k : Fin d), T₀.Inc s.val w → k ∈ W3.wClass M₀ hw i₀ →
        ¬ M₀.graph.IsDanglingEdge ⟨s, Quotient.mk _ k⟩ →
        (s = τ₂ ∧ M₀.edgeRel τ₂ j₂ k) ∨ (s = τ₃ ∧ M₀.edgeRel τ₃ j₃ k) := by
  have hne : (⟨⟨τ₂, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
      ⟨⟨τ₃, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ := fun h' ↦
    h23 (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
  have hset : M₀.graph.ndEdges ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ =
      {⟨⟨τ₂, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩,
        ⟨⟨τ₃, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ (rfl | rfl)
      exacts [h₂, h₃]
    · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_pair hne]
  refine ⟨hne, hset, fun s k hs hk hsk ↦ ?_⟩
  have hmem : (⟨⟨s, Quotient.mk _ k⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ := ⟨W3.graph_inc_of_mem_wClass hs hk, hsk⟩
  rw [hset] at hmem
  rcases hmem with h' | h' <;>
    obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.mp (congrArg Subtype.val h')
  · exact .inl ⟨rfl, (M₀.edgeRel _).symm (Quotient.exact (eq_of_heq h''))⟩
  · exact .inr ⟨rfl, (M₀.edgeRel _).symm (Quotient.exact (eq_of_heq h''))⟩

/-- A finite set splits by a predicate. -/
theorem W2.ncard_sep_add_ncard_sep_not {X : Type*} (A : Set X) [Finite A] (p : X → Prop) :
    {j | j ∈ A ∧ p j}.ncard + {j | j ∈ A ∧ ¬ p j}.ncard = A.ncard := by
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard A {j | p j} (Set.toFinite A)
  rwa [show A ∩ {j | p j} = {j | j ∈ A ∧ p j} from rfl,
    show A \ {j | p j} = {j | j ∈ A ∧ ¬ p j} from rfl] at h

end W2Helpers

namespace W3

section SlotChain

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} {w : α}
  {hw : w ∈ V(T₀)} {aE : E(T₀)} {i₀ : Fin d} {XU XV XT : Type*} {gU : Fin d → XU}
  {gV : Fin d → XV} {gT : Fin d → XT} [T₀.Loopless] [Finite E(T₀)]

/-- The first case of `SlotLiveT`, with its witness: the old edge `[α, j]` lies on the chain of the
new edge `[t₁, i]`. -/
theorem slot_mem_chain_u (haE : T₀.Inc aE.val w) (hc : SlotConditions M₀ hw aE i₀ gU gV gT)
    (hgen : (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph.genus = M₀.graph.genus)
    {i j : Fin d} (hi : i ∈ wClass M₀ hw i₀) (hjA : j ∈ wClass M₀ hw i₀) (hj : gU i = gU j)
    (hnd : ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩)
    (hS : ∀ k ∈ wClass M₀ hw i₀, gU i = gU k →
      M₀.edgeRel aE j k ∨ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k⟩)
    (ht : ∀ k ∈ wClass M₀ hw i₀, gU i = gU k → gT i = gT k ∨ SlotDanglingT M₀ hw aE i₀ gU gV gT k) :
    (⟨⟨some aE.val, (some_mem_edgeSet_regrow hw).mpr aE.prop⟩, Quotient.mk _ j⟩ :
      Σ s : E(T₀.regrow w {aE.val}),
        Quotient ((regrowDatum (slotRegrowSetoids gU gV gT haE hc)).edgeRel s)) ∈
      chain (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph
        ⟨regrowNewEdge _ hw, Quotient.mk _ i⟩ := by
  have hij := (slot_ru_iff haE hc hi).mpr ⟨hjA, hj⟩
  refine mem_chain_regrowNewEdge_of_some_self _ hgen haE rfl hij hnd (fun e _ heS k hk ↦ ?_)
    fun k hk ↦ ?_
  · have he : e = aE := Subtype.ext heS
    subst he
    obtain ⟨hkA, hk⟩ := (slot_ru_iff haE hc hi).mp hk
    rcases hS k hkA hk with h | h
    · exact .inl ⟨rfl, h⟩
    · exact .inr h
  · obtain ⟨hkA, hk⟩ := (slot_ru_iff haE hc hi).mp hk
    rcases ht k hkA hk with h | h
    · exact .inl ((slot_rt_iff haE hc hi).mpr ⟨hkA, h⟩)
    · exact .inr (h.isDanglingEdge haE hc hgen hkA)

/-- The second case of `SlotLiveT`, with its witness: the old edge `[e₀, j]` lies on the chain of
the new edge `[t₁, i]`. -/
theorem slot_mem_chain_v (haE : T₀.Inc aE.val w) (hc : SlotConditions M₀ hw aE i₀ gU gV gT)
    (hgen : (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph.genus = M₀.graph.genus)
    {i j : Fin d} (hi : i ∈ wClass M₀ hw i₀) (hjA : j ∈ wClass M₀ hw i₀) (hj : gV i = gV j)
    {e₀ : E(T₀)} (he₀ : T₀.Inc e₀.val w) (hne : e₀ ≠ aE)
    (hnd : ¬ M₀.graph.IsDanglingEdge ⟨e₀, Quotient.mk _ j⟩)
    (hS : ∀ k ∈ wClass M₀ hw i₀, gV i = gV k → ∀ e : E(T₀), T₀.Inc e.val w → e ≠ aE →
      (e = e₀ ∧ M₀.edgeRel e₀ j k) ∨ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩)
    (ht : ∀ k ∈ wClass M₀ hw i₀, gV i = gV k → gT i = gT k ∨ SlotDanglingT M₀ hw aE i₀ gU gV gT k) :
    (⟨⟨some e₀.val, (some_mem_edgeSet_regrow hw).mpr e₀.prop⟩, Quotient.mk _ j⟩ :
      Σ s : E(T₀.regrow w {aE.val}),
        Quotient ((regrowDatum (slotRegrowSetoids gU gV gT haE hc)).edgeRel s)) ∈
      chain (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph
        ⟨regrowNewEdge _ hw, Quotient.mk _ i⟩ := by
  have hij := (slot_rv_iff haE hc hi).mpr ⟨hjA, hj⟩
  have he₀S : e₀.val ∉ ({aE.val} : Set β) := fun h' ↦ hne (Subtype.ext h')
  refine mem_chain_regrowNewEdge_of_none _ hgen he₀ he₀S hij hnd (fun e he heS k hk ↦ ?_)
    fun k hk ↦ ?_
  · obtain ⟨hkA, hk⟩ := (slot_rv_iff haE hc hi).mp hk
    exact hS k hkA hk e he fun h' ↦ heS (h' ▸ rfl)
  · obtain ⟨hkA, hk⟩ := (slot_rv_iff haE hc hi).mp hk
    rcases ht k hkA hk with h | h
    · exact .inl ((slot_rt_iff haE hc hi).mpr ⟨hkA, h⟩)
    · exact .inr (h.isDanglingEdge haE hc hgen hkA)

/-- `r` of the cell above `u = some w₀` of class `i ∈ A₀` of a slot member: the number of its
edges minus `2` (`val u = 2`). -/
theorem r_slot_u (haE : T₀.Inc aE.val w) (hc : SlotConditions M₀ hw aE i₀ gU gV gT) {i : Fin d}
    (hi : i ∈ wClass M₀ hw i₀) :
    (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).toDTMorphism.r
      ⟨⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ i⟩,
        (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).mem_vertexSet_graph _⟩ =
      ((gT '' {j | j ∈ wClass M₀ hw i₀ ∧ gU i = gU j}).ncard +
        (Quotient.mk (M₀.edgeRel aE) '' {j | j ∈ wClass M₀ hw i₀ ∧ gU i = gU j}).ncard : ℤ) -
        2 := by
  classical
  set R := slotRegrowSetoids gU gV gT haE hc
  set D := regrowDatum R
  rw [toDTMorphism_r_mk]
  set C := {j | j ∈ wClass M₀ hw i₀ ∧ gU i = gU j}
  have hC : {j | D.vertexRel ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ i j} = C := by
    ext j
    change regrowVertexRel M₀ w {aE.val} R.ru R.rv _ i j ↔ _
    rw [regrowVertexRel_self]
    exact slot_ru_iff haE hc hi
  rw [hC, finsum_inc_regrow_some_self hw, degree_regrow_some_self hw,
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr haE), Set.ncard_singleton,
    finsum_eq_single _ aE fun e he ↦ by
      have : ¬ (T₀.Inc e.val w ∧ e.val ∈ ({aE.val} : Set β)) := fun h' ↦ he (Subtype.ext h'.2)
      rw [finsum_eq_if]
      exact ite_eq_right this,
    finsum_eq_if, ite_eq_left ⟨haE, rfl⟩]
  have hT : (Quotient.mk (D.edgeRel (regrowNewEdge {aE.val} hw)) '' C).ncard =
      (gT '' C).ncard := by
    refine ncard_image_eq_of_iff fun a ha b hb ↦ ?_
    rw [Quotient.eq]
    exact (slot_rt_iff haE hc ha.1).trans (and_iff_right hb.1)
  have hα : (Quotient.mk (D.edgeRel ⟨some aE.val, (some_mem_edgeSet_regrow hw).mpr aE.prop⟩) ''
      C).ncard = (Quotient.mk (M₀.edgeRel aE) '' C).ncard := by
    change (Quotient.mk (regrowEdgeRel M₀ w {aE.val} R.rt
      ⟨some aE.val, (some_mem_edgeSet_regrow hw).mpr aE.prop⟩) '' C).ncard = _
    rw [regrowEdgeRel_some _ aE.prop]
  rw [hT, hα]
  push_cast
  ring

/-- `r` of the cell above `v = none` of class `i ∈ A₀` of a slot member. -/
theorem r_slot_v (haE : T₀.Inc aE.val w) (hc : SlotConditions M₀ hw aE i₀ gU gV gT) {i : Fin d}
    (hi : i ∈ wClass M₀ hw i₀) :
    (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).toDTMorphism.r
      ⟨⟨⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩, Quotient.mk _ i⟩,
        (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).mem_vertexSet_graph _⟩ =
      (((gT '' {j | j ∈ wClass M₀ hw i₀ ∧ gV i = gV j}).ncard +
        ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e ≠ aE),
          (Quotient.mk (M₀.edgeRel e) '' {j | j ∈ wClass M₀ hw i₀ ∧ gV i = gV j}).ncard : ℕ) :
        ℤ) - 2 -
      ({j | j ∈ wClass M₀ hw i₀ ∧ gV i = gV j}.ncard : ℤ) * ((T₀.degree w : ℤ) - 2) := by
  classical
  set R := slotRegrowSetoids gU gV gT haE hc
  set D := regrowDatum R
  rw [toDTMorphism_r_mk]
  set C := {j | j ∈ wClass M₀ hw i₀ ∧ gV i = gV j}
  have hC : {j | D.vertexRel ⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩ i j} =
      C := by
    ext j
    change R.rv i j ↔ _
    exact slot_rv_iff haE hc hi
  have hdeg : ((T₀.incidenceSet w \ {aE.val}).ncard + 1 : ℕ) = T₀.degree w := by
    rw [degree_eq_incidenceCount, incidenceCount_def, Set.ncard_sdiff_singleton_of_mem haE]
    have : 0 < (T₀.incidenceSet w).ncard :=
      (Set.ncard_pos (T₀.finite_incidenceSet w)).mpr ⟨_, haE⟩
    omega
  have hsum : ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e.val ∉ ({aE.val} : Set β)),
      (Quotient.mk (D.edgeRel ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩) '' C).ncard =
      ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e ≠ aE), (Quotient.mk (M₀.edgeRel e) '' C).ncard := by
    refine finsum_congr fun e ↦ ?_
    change ∑ᶠ (_ : _), (Quotient.mk (regrowEdgeRel M₀ w {aE.val} R.rt _) '' C).ncard = _
    rw [regrowEdgeRel_some _ e.prop]
    refine finsum_congr_Prop (propext (and_congr_right fun _ ↦ ?_)) fun _ ↦ rfl
    exact ⟨fun h h' ↦ h (congrArg Subtype.val h'), fun h h' ↦ h (Subtype.ext h')⟩
  have hT : (Quotient.mk (D.edgeRel (regrowNewEdge {aE.val} hw)) '' C).ncard =
      (gT '' C).ncard := by
    refine ncard_image_eq_of_iff fun a ha b hb ↦ ?_
    rw [Quotient.eq]
    exact (slot_rt_iff haE hc ha.1).trans (and_iff_right hb.1)
  rw [hC, finsum_inc_regrow_none hw, degree_regrow_none hw, hsum, hT, hdeg]

/-- Away from `A₀`, the cell above `v = none` of a slot member keeps `r` of `[w₀, i]`. -/
theorem r_slot_v_of_not_mem (haE : T₀.Inc aE.val w) (hc : SlotConditions M₀ hw aE i₀ gU gV gT)
    {i : Fin d} (hi : i ∉ wClass M₀ hw i₀) :
    (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).toDTMorphism.r
      ⟨⟨⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩, Quotient.mk _ i⟩,
        (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).mem_vertexSet_graph _⟩ =
      M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ := by
  classical
  set R := slotRegrowSetoids gU gV gT haE hc
  set D := regrowDatum R
  rw [toDTMorphism_r_mk, toDTMorphism_r_mk]
  set C := {j | M₀.vertexRel ⟨w, hw⟩ i j}
  have hC : {j | D.vertexRel ⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩ i j} =
      C := by
    ext j
    change R.rv i j ↔ _
    exact slot_rv_iff_of_not_mem haE hc hi
  have hdeg : ((T₀.incidenceSet w \ {aE.val}).ncard + 1 : ℕ) = T₀.degree w := by
    rw [degree_eq_incidenceCount, incidenceCount_def, Set.ncard_sdiff_singleton_of_mem haE]
    have : 0 < (T₀.incidenceSet w).ncard :=
      (Set.ncard_pos (T₀.finite_incidenceSet w)).mpr ⟨_, haE⟩
    omega
  have hsum : ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e.val ∉ ({aE.val} : Set β)),
      (Quotient.mk (D.edgeRel ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩) '' C).ncard =
      ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e ≠ aE), (Quotient.mk (M₀.edgeRel e) '' C).ncard := by
    refine finsum_congr fun e ↦ ?_
    change ∑ᶠ (_ : _), (Quotient.mk (regrowEdgeRel M₀ w {aE.val} R.rt _) '' C).ncard = _
    rw [regrowEdgeRel_some _ e.prop]
    refine finsum_congr_Prop (propext (and_congr_right fun _ ↦ ?_)) fun _ ↦ rfl
    exact ⟨fun h h' ↦ h (congrArg Subtype.val h'), fun h h' ↦ h (Subtype.ext h')⟩
  have hT : (Quotient.mk (D.edgeRel (regrowNewEdge {aE.val} hw)) '' C).ncard =
      (Quotient.mk (M₀.edgeRel aE) '' C).ncard := by
    refine ncard_image_eq_of_iff fun a ha b hb ↦ ?_
    have ha' : a ∉ wClass M₀ hw i₀ := fun h ↦ hi ((mem_wClass_iff_of_rel ha).mpr h)
    rw [Quotient.eq, Quotient.eq]
    exact slot_rt_iff_of_not_mem haE hc ha'
  rw [hC, finsum_inc_regrow_none hw, degree_regrow_none hw, hsum, hT, hdeg,
    finsum_inc_eq_add haE]

end SlotChain

end W3

namespace W2

section LeafSlot

open W3

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} (M₀ : GluingDatum T₀ d) {w : α}
  (hw : w ∈ V(T₀)) (i₀ : Fin d)

open scoped Classical in
/-- The merge of the sheet `jy` into `jx`: the label of the cells above the leaf `u` of a member of
Case {w2} on `T_∅` (Base I), where `{jx, jy}` is the one cell with two sheets. -/
noncomputable def leafMerge (jx jy : Fin d) (k : Fin d) : Fin d :=
  if k = jy then jx else k

theorem leafMerge_eq_iff {jx jy : Fin d} {i k : Fin d} :
    leafMerge jx jy i = leafMerge jx jy k ↔ i = k ∨ (i = jx ∧ k = jy) ∨ (i = jy ∧ k = jx) := by
  unfold leafMerge
  by_cases hi : i = jy <;> by_cases hk : k = jy
  · rw [ite_eq_left hi, ite_eq_left hk]
    exact iff_of_true rfl (.inl (hi.trans hk.symm))
  · rw [ite_eq_left hi, ite_eq_right hk]
    refine ⟨fun h' ↦ .inr (.inr ⟨hi, h'.symm⟩), ?_⟩
    rintro (h' | ⟨-, h'⟩ | ⟨-, h'⟩)
    · exact absurd (h' ▸ hi) hk
    · exact absurd h' hk
    · exact h'.symm
  · rw [ite_eq_right hi, ite_eq_left hk]
    refine ⟨fun h' ↦ .inr (.inl ⟨h', hk⟩), ?_⟩
    rintro (h' | ⟨h', -⟩ | ⟨h', -⟩)
    · exact absurd (h' ▸ hk) hi
    · exact h'
    · exact absurd h' hi
  · rw [ite_eq_right hi, ite_eq_right hk]
    refine ⟨.inl, ?_⟩
    rintro (h' | ⟨-, h'⟩ | ⟨h', -⟩)
    · exact h'
    · exact absurd h' hk
    · exact absurd h' hi

variable {M₀ hw i₀}

/-- The edges of `T_∅` at `v = none` are those at `w₀` and the new edge; at a divalent `w₀` with
edges `α ≠ β`, a sum of class counts there splits as `t₁ + α + β`. -/
theorem finsum_inc_regrow_empty_none [Finite E(T₀)] (hw : w ∈ V(T₀)) {aE bE : E(T₀)}
    (hab : aE ≠ bE)
    (hI : ∀ e : E(T₀), T₀.Inc e.val w ↔ e = aE ∨ e = bE) (rt : Setoid (Fin d)) (C : Set (Fin d)) :
    ∑ᶠ (t : E(T₀.regrow w ∅)) (_ : (T₀.regrow w ∅).Inc t.val none),
      (Quotient.mk (regrowEdgeRel M₀ w ∅ rt t) '' C).ncard =
      (Quotient.mk rt '' C).ncard + ((Quotient.mk (M₀.edgeRel aE) '' C).ncard +
        (Quotient.mk (M₀.edgeRel bE) '' C).ncard) := by
  have haw : T₀.Inc aE.val w := (hI aE).mpr (.inl rfl)
  rw [finsum_inc_regrow_none hw]
  congr 1
  rw [← finsum_inc_ne_of_two hI hab (fun e ↦ (Quotient.mk (M₀.edgeRel e) '' C).ncard),
    ← finsum_inc_eq_add haw (fun e ↦ (Quotient.mk (M₀.edgeRel e) '' C).ncard)]
  refine finsum_congr fun e ↦ ?_
  rw [regrowEdgeRel_some _ e.prop]
  exact finsum_congr_Prop (propext ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', fun h'' ↦ h''⟩⟩) fun _ ↦ rfl

/-- At `u = some w₀` of `T_∅`, a sum over the edges is the term of the new edge. -/
theorem finsum_inc_regrow_empty_some [Finite E(T₀)] {X : Type*} [AddCommMonoid X]
    (F : E(T₀.regrow w ∅) → X) :
    ∑ᶠ (t : E(T₀.regrow w ∅)) (_ : (T₀.regrow w ∅).Inc t.val (some w)), F t =
      F (regrowNewEdge ∅ hw) := by
  rw [finsum_inc_regrow_some_self hw]
  have h0 : ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e.val ∈ (∅ : Set β)),
      F ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩ = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun e ↦ by
      have : IsEmpty (T₀.Inc e.val w ∧ e.val ∈ (∅ : Set β)) :=
        ⟨fun h' ↦ Set.notMem_empty _ h'.2⟩
      exact finsum_of_isEmpty _
  rw [h0, add_zero]

variable (M₀ hw i₀)

/-- DV19, §6.7, Case {w2-r2} (E), Base I: the gluing relations of a member on `T_∅` (side `∅`,
`u` a leaf). Above `u` the cells are `{jx, jy}` and singletons, above `t₁` every edge has one
sheet, and above `v` the class `A₀ = [w₀, i₀]` splits into `{jy}` and `A₀ ∖ {jy}` (canonical
elsewhere, `∼v = ∼w₀`). The sheet `jy` is a whole class of every edge at `w₀` (`hsing`). -/
noncomputable def leafRegrowSetoids [T₀.Loopless] [Finite E(T₀)] {aE bE : E(T₀)} (hab : aE ≠ bE)
    (hI : ∀ e : E(T₀), T₀.Inc e.val w ↔ e = aE ∨ e = bE) (hdeg : T₀.degree w = 2) {jx jy : Fin d}
    (hjx : jx ∈ wClass M₀ hw i₀) (hxy : jx ≠ jy)
    (hsing : ∀ e : E(T₀), T₀.Inc e.val w → ∀ k, M₀.edgeRel e jy k → k = jy) :
    RegrowSetoids M₀ w ∅ hw where
  ru := splitSetoid ⊥ (wClass M₀ hw i₀) (leafMerge jx jy)
  rv := splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) fun k ↦ decide (k = jy)
  rt := ⊥
  rt_le_u := bot_le
  rt_le_v := bot_le
  sup_eq := by
    refine le_antisymm (sup_le (fun i j h ↦ ?_) (fun i j h ↦ ?_)) (fun i j h ↦ ?_)
    · rw [splitSetoid_iff] at h
      rcases h with ⟨hi, hj, -⟩ | ⟨-, -, h⟩
      · exact rel_of_mem_wClass hi hj
      · exact (show i = j by simpa [Setoid.bot_def] using h) ▸ (M₀.vertexRel _).refl i
    · rw [splitSetoid_iff] at h
      rcases h with ⟨hi, hj, -⟩ | ⟨-, -, h⟩
      · exact rel_of_mem_wClass hi hj
      · exact h
    · by_cases hi : i ∈ wClass M₀ hw i₀
      · have hj := (mem_wClass_iff_of_rel h).mp hi
        have hv : ∀ a ∈ wClass M₀ hw i₀, ∀ b ∈ wClass M₀ hw i₀, a ≠ jy → b ≠ jy →
            (splitSetoid ⊥ (wClass M₀ hw i₀) (leafMerge jx jy) ⊔
              splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) fun k ↦ decide (k = jy)) a b :=
          fun a ha b hb hay hby ↦ (le_sup_right : splitSetoid (M₀.vertexRel ⟨w, hw⟩)
            (wClass M₀ hw i₀) (fun k ↦ decide (k = jy)) ≤ _)
            (splitSetoid_iff.mpr (.inl ⟨ha, hb, by simp [hay, hby]⟩))
        have hyx : ∀ hy : jy ∈ wClass M₀ hw i₀,
            (splitSetoid ⊥ (wClass M₀ hw i₀) (leafMerge jx jy) ⊔
              splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) fun k ↦ decide (k = jy)) jy jx :=
          fun hy ↦ (le_sup_left : splitSetoid ⊥ (wClass M₀ hw i₀) (leafMerge jx jy) ≤ _)
            (splitSetoid_iff.mpr (.inl ⟨hy, hjx, (leafMerge_eq_iff).mpr (.inr (.inr ⟨rfl, rfl⟩))⟩))
        by_cases hiy : i = jy <;> by_cases hjy : j = jy
        · rw [hiy, hjy]
        · rw [hiy] at hi ⊢
          exact Setoid.trans' _ (hyx hi) (hv jx hjx j hj hxy hjy)
        · rw [hjy] at hj ⊢
          exact Setoid.trans' _ (hv i hi jx hjx hiy hxy) (Setoid.symm' _ (hyx hj))
        · exact hv i hi j hj hiy hjy
      · have hj : j ∉ wClass M₀ hw i₀ := fun hj ↦ hi ((mem_wClass_iff_of_rel h).mpr hj)
        exact (le_sup_right : splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀)
          (fun k ↦ decide (k = jy)) ≤ _) (splitSetoid_iff.mpr (.inr ⟨hi, hj, h⟩))
  le_u := fun _ _ he ↦ absurd he (Set.notMem_empty _)
  le_v := by
    intro e he _ i j h
    have hw' := M₀.refinement ⟨w, hw⟩ e he h
    rw [splitSetoid_iff]
    by_cases hi : i ∈ wClass M₀ hw i₀
    · refine .inl ⟨hi, (mem_wClass_iff_of_rel hw').mp hi, ?_⟩
      simp only [decide_eq_decide]
      exact ⟨fun h' ↦ hsing e he j (h' ▸ h), fun h' ↦ hsing e he i (h' ▸ (M₀.edgeRel e).symm h)⟩
    · exact .inr ⟨hi, fun hj ↦ hi ((mem_wClass_iff_of_rel hw').mpr hj), hw'⟩
  rh_u i := by
    rw [finsum_inc_regrow_empty_some (hw := hw), degree_regrow_some_self hw, Set.empty_inter,
      Set.ncard_empty]
    change ((Quotient.mk (⊥ : Setoid (Fin d)) '' _).ncard : ℤ) - 2 ≥ _
    rw [Set.ncard_image_of_injective _ fun a b h' ↦ (Quotient.exact h' : a = b)]
    have : 1 ≤ {j | splitSetoid ⊥ (wClass M₀ hw i₀) (leafMerge jx jy) i j}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, Setoid.refl'
        (splitSetoid ⊥ (wClass M₀ hw i₀) (leafMerge jx jy)) i⟩
    push_cast
    omega
  rh_v i := by
    have haw : T₀.Inc aE.val w := (hI aE).mpr (.inl rfl)
    rw [finsum_inc_regrow_empty_none hw hab hI, degree_regrow_none hw, Set.sdiff_empty,
      ← incidenceCount_def, ← degree_eq_incidenceCount, hdeg,
      Set.ncard_image_of_injective _ fun a b h' ↦ (Quotient.exact h' : a = b)]
    set C := {j | splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀)
      (fun k ↦ decide (k = jy)) i j}
    have hiC : i ∈ C := Setoid.refl' (splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀)
      (fun k ↦ decide (k = jy))) i
    have h1 : 1 ≤ (Quotient.mk (M₀.edgeRel aE) '' C).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, i, hiC, rfl⟩
    have h2 : 1 ≤ (Quotient.mk (M₀.edgeRel bE) '' C).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, i, hiC, rfl⟩
    push_cast
    omega

variable {M₀ hw i₀} [T₀.Loopless] [Finite E(T₀)] {aE bE : E(T₀)} {hab : aE ≠ bE}
  {hI : ∀ e : E(T₀), T₀.Inc e.val w ↔ e = aE ∨ e = bE} {hdeg : T₀.degree w = 2} {jx jy : Fin d}
  {hjx : jx ∈ wClass M₀ hw i₀} {hxy : jx ≠ jy}
  {hsing : ∀ e : E(T₀), T₀.Inc e.val w → ∀ k, M₀.edgeRel e jy k → k = jy}

/-- Above `u` the cells of the leaf member are `{jx, jy}` and singletons. -/
theorem leaf_ru_iff (hjy : jy ∈ wClass M₀ hw i₀) {i k : Fin d} :
    (leafRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hxy hsing).ru i k ↔
      i = k ∨ (i = jx ∧ k = jy) ∨ (i = jy ∧ k = jx) := by
  change splitSetoid _ _ _ i k ↔ _
  rw [splitSetoid_iff, leafMerge_eq_iff, Setoid.bot_def]
  constructor
  · rintro (⟨-, -, h'⟩ | ⟨-, -, h'⟩)
    · exact h'
    · exact .inl h'
  · intro h'
    by_cases hi : i ∈ wClass M₀ hw i₀
    · refine .inl ⟨hi, ?_, h'⟩
      rcases h' with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hi, hjy, hjx]
    · rcases h' with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inr ⟨hi, hi, rfl⟩
      · exact absurd hjx hi
      · exact absurd hjy hi

/-- Above `v`, inside `A₀`, the cells of the leaf member are `{jy}` and `A₀ ∖ {jy}`. -/
theorem leaf_rv_iff_of_mem {i k : Fin d} (hi : i ∈ wClass M₀ hw i₀) :
    (leafRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hxy hsing).rv i k ↔
      k ∈ wClass M₀ hw i₀ ∧ (i = jy ↔ k = jy) := by
  change splitSetoid _ _ _ i k ↔ _
  rw [splitSetoid_iff]
  simp only [decide_eq_decide]
  exact ⟨fun h ↦ h.elim (fun h ↦ ⟨h.2.1, h.2.2⟩) (fun h ↦ absurd hi h.1),
    fun h ↦ .inl ⟨hi, h.1, h.2⟩⟩

/-- Away from `A₀` the leaf member has `∼v = ∼w₀`. -/
theorem leaf_rv_iff_of_not_mem {i k : Fin d} (hi : i ∉ wClass M₀ hw i₀) :
    (leafRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hxy hsing).rv i k ↔
      M₀.vertexRel ⟨w, hw⟩ i k := by
  change splitSetoid _ _ _ i k ↔ _
  rw [splitSetoid_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ absurd h.1 hi) (fun h ↦ h.2.2), fun h ↦ .inr ⟨hi,
    fun hk ↦ hi ((mem_wClass_iff_of_rel h).mpr hk), h⟩⟩

/-- Above `t₁` every edge of the leaf member has one sheet. -/
theorem leaf_rt_iff {i k : Fin d} :
    (leafRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hxy hsing).rt i k ↔ i = k := by
  change (⊥ : Setoid (Fin d)) i k ↔ _
  rw [Setoid.bot_def]

/-- The leaf member keeps the genus: `#∼t₁ + #∼w₀ = #∼u + #∼v` (`d + #∼w₀ = (d - 1) + (#∼w₀ +
1)`). -/
theorem genus_leaf (hjy : jy ∈ wClass M₀ hw i₀) :
    (regrowDatum (leafRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hxy hsing)).graph.genus =
      M₀.graph.genus := by
  classical
  refine genus_regrowDatum _ ?_
  set A := wClass M₀ hw i₀ with hAdef
  have hinj : Function.Injective (Quotient.mk (⊥ : Setoid (Fin d))) := fun a b h' ↦
    (Quotient.exact h' : a = b)
  have hbot : Nat.card (Quotient (⊥ : Setoid (Fin d))) = d := by
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, Quotient.mk_surjective⟩),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  change Nat.card (Quotient (⊥ : Setoid (Fin d))) + Nat.card (Quotient (M₀.vertexRel ⟨w, hw⟩)) =
    Nat.card (Quotient (splitSetoid ⊥ A (leafMerge jx jy))) +
    Nat.card (Quotient (splitSetoid (M₀.vertexRel ⟨w, hw⟩) A fun k ↦ decide (k = jy)))
  rw [hbot, card_quotient_splitSetoid, card_quotient_splitSetoid,
    card_quotient_eq_add (M₀.vertexRel ⟨w, hw⟩) A fun i j h ↦ mem_wClass_iff_of_rel h,
    Set.ncard_image_of_injective _ hinj]
  have h1 : (Quotient.mk (M₀.vertexRel ⟨w, hw⟩) '' A).ncard = 1 := by
    rw [Set.ncard_eq_one]
    refine ⟨Quotient.mk _ i₀, Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨i₀, Setoid.refl' _ i₀, rfl⟩, ?_⟩⟩
    rintro _ ⟨j, hj, rfl⟩
    exact (Quotient.sound hj).symm
  have hmerge : leafMerge jx jy '' A = A \ {jy} := by
    ext k
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      unfold leafMerge
      split_ifs with h'
      · exact ⟨hjx, hxy⟩
      · exact ⟨hj, h'⟩
    · rintro ⟨hk, hky⟩
      exact ⟨k, hk, by unfold leafMerge; rw [ite_eq_right hky]⟩
  have hgV : ((fun k ↦ decide (k = jy)) '' A).ncard = 2 := by
    have hsub : ({true, false} : Set Bool) ⊆ (fun k ↦ decide (k = jy)) '' A := by
      rintro _ (rfl | rfl)
      · exact ⟨jy, hjy, by simp⟩
      · exact ⟨jx, hjx, by simp [hxy]⟩
    refine le_antisymm ?_ ?_
    · exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)
    · have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_pair (by decide)] at this
  have hA := Set.ncard_add_ncard_compl A
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hA
  have hA2 : 1 ≤ A.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨jy, hjy⟩
  rw [hmerge, Set.ncard_sdiff_singleton_of_mem hjy, hgV, h1]
  omega

end LeafSlot

end W2

namespace W2

section LeafMember

open W3

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {hw : w ∈ V(T.contract {t.val})} {i₀ : Fin d}

/-- DV19, §6.7, Case {w2-r2} (E), Base I: the member on `T_∅` (side `∅`, `u` a leaf) regrown from
a copy `M₀' ≅ M₀` by `leafRegrowSetoids`, where the sheet `jy` is a whole class `[α, jy]`, `[β, jy]`
(the latter dangling). Its cell `{jx, jy}` above `u` has `r = 2`; the two edges `[t₁, jx]`,
`[t₁, jy]` lie on the chain of `[α, jy]`, and the picture is `{(1, l), (1, l)}`. -/
theorem exists_leaf_member (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {M₀' : GluingDatum (T.contract {t.val}) d} (φ : M₀.Iso M₀')
    (hφ : ∀ s, φ.tree.edgeEquiv s = s) (A₀ : V(M₀.graph))
    (hφA : φ.graphVertex A₀.val = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val)
    {aE bE : E(T.contract {t.val})} (hab : aE ≠ bE)
    (hI : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔ e = aE ∨ e = bE)
    (hdeg : (T.contract {t.val}).degree w = 2)
    (hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₀'.toDTMorphism.IsChangeMinimalAt y)
    (hch₀ : M₀'.toDTMorphism.change ⟨w, hw⟩ = 2) (hdng₀ : M₀'.toDTMorphism.DanglingNoGlue)
    (hrout : ∀ i ∉ wClass M₀' hw i₀,
      M₀'.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀'.mem_vertexSet_graph _⟩ ≤ 1)
    {jx jy : Fin d} (hjx : jx ∈ wClass M₀' hw i₀) (hjy : jy ∈ wClass M₀' hw i₀) (hxy : jx ≠ jy)
    (hsing : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w →
      ∀ k, M₀'.edgeRel e jy k → k = jy)
    (hndx : ¬ M₀'.graph.IsDanglingEdge ⟨aE, Quotient.mk _ jx⟩)
    (hndy : ¬ M₀'.graph.IsDanglingEdge ⟨aE, Quotient.mk _ jy⟩)
    (hdby : M₀'.graph.IsDanglingEdge ⟨bE, Quotient.mk _ jy⟩)
    {jy' : Fin d} (hp : φ.edgePerm aE jy' = jy) {l : Fin m}
    (hl : ∃ h₁ : E(combinatorialType M.graph),
      (⟨ofContractEdge aE, Quotient.mk _ jy'⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val ∧
        L.source h₁ = l) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = ∅ ∧ N.HasPictureVia f A₀ P ∧
        P.edgeData = {(1, l), (1, l)} ∧
        ∀ (ε ε' : M₀.graph.ndEdges A₀.val) (s s' : E(T.contract {t.val})) (j j' : Fin d),
          φ.graphEdge ε.val.val = ⟨s, Quotient.mk _ j⟩ →
          φ.graphEdge ε'.val.val = ⟨s', Quotient.mk _ j'⟩ →
          (T.contract {t.val}).Inc s.val w → (T.contract {t.val}).Inc s'.val w →
          j ∈ wClass M₀' hw i₀ → j' ∈ wClass M₀' hw i₀ →
          (P.attach ε = P.attach ε' ↔ (j = jy ↔ j' = jy)) := by
  classical
  have haw : (T.contract {t.val}).Inc aE.val w := (hI aE).mpr (.inl rfl)
  have hbw : (T.contract {t.val}).Inc bE.val w := (hI bE).mpr (.inr rfl)
  have hvn : none ∈ V((T.contract {t.val}).regrow w ∅) := by
    rw [vertexSet_regrow]; exact Set.mem_insert _ _
  have hun : some w ∈ V((T.contract {t.val}).regrow w ∅) := some_mem_vertexSet_regrow.mpr hw
  set R := leafRegrowSetoids M₀' hw i₀ hab hI hdeg hjx hxy hsing with hRdef
  set D := regrowDatum R with hDdef
  have : Fintype E((T.contract {t.val}).regrow w ∅) :=
    @Fintype.ofFinite _ (finite_edgeSet_regrow (S := ∅) M₀' hw).to_subtype
  have hgen : D.graph.genus = M₀'.graph.genus := genus_leaf hjy
  have hru : ∀ {i k}, R.ru i k ↔ i = k ∨ (i = jx ∧ k = jy) ∨ (i = jy ∧ k = jx) :=
    leaf_ru_iff hjy
  have hrt : ∀ {i k}, R.rt i k ↔ i = k := leaf_rt_iff
  have hrvy : ∀ k, R.rv jy k ↔ k = jy := fun k ↦ by
    rw [leaf_rv_iff_of_mem hjy]
    exact ⟨fun h' ↦ h'.2.mp rfl, fun h' ↦ ⟨h' ▸ hjy, fun _ ↦ h', fun _ ↦ rfl⟩⟩
  -- the edges `[t₁, jy]` and `[t₁, jx]` are not dangling and lie on the chain of `[α, jy]`
  have hSy : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w →
      e.val ∉ (∅ : Set β) → ∀ k, R.rv jy k → (e = aE ∧ M₀'.edgeRel aE jy k) ∨
        M₀'.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ := by
    intro e he _ k hk
    rw [(hrvy k).mp hk]
    rcases (hI e).mp he with rfl | rfl
    · exact .inl ⟨rfl, (M₀'.edgeRel _).refl jy⟩
    · exact .inr hdby
  have hty : ∀ k, R.rv jy k → R.rt jy k ∨
      D.graph.IsDanglingEdge ⟨regrowNewEdge ∅ hw, Quotient.mk _ k⟩ := fun k hk ↦
    .inl (hrt.mpr ((hrvy k).mp hk).symm)
  have hndty : ¬ D.graph.IsDanglingEdge ⟨regrowNewEdge ∅ hw, Quotient.mk _ jy⟩ :=
    not_isDanglingEdge_regrowNewEdge_of_none R hgen haw (Set.notMem_empty _)
      (R.rv.refl jy) hndy hSy hty
  have hchy : (⟨⟨some aE.val, (some_mem_edgeSet_regrow hw).mpr aE.prop⟩, Quotient.mk _ jy⟩ :
      Σ s : E((T.contract {t.val}).regrow w ∅), Quotient (D.edgeRel s)) ∈
        chain D.graph ⟨regrowNewEdge ∅ hw, Quotient.mk _ jy⟩ :=
    mem_chain_regrowNewEdge_of_none R hgen haw (Set.notMem_empty _) (R.rv.refl jy) hndy hSy hty
  -- the edges at the cell `{jx, jy}` above `u`
  have hAu : ∀ f', D.graph.Inc f' ⟨⟨some w, hun⟩, Quotient.mk _ jx⟩ →
      f' = ⟨regrowNewEdge ∅ hw, Quotient.mk _ jx⟩ ∨ f' = ⟨regrowNewEdge ∅ hw, Quotient.mk _ jy⟩ :=
    fun f' hf' ↦ forall_inc_regrow_some_self R jx (P := fun f' ↦
      f' = ⟨regrowNewEdge ∅ hw, Quotient.mk _ jx⟩ ∨ f' = ⟨regrowNewEdge ∅ hw, Quotient.mk _ jy⟩)
      (fun k hk ↦ by
        rcases hru.mp hk with rfl | ⟨-, rfl⟩ | ⟨h', -⟩
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd h' hxy)
      (fun _ _ he _ _ ↦ absurd he (Set.notMem_empty _)) f' hf'
  have hincx : D.graph.Inc ⟨regrowNewEdge ∅ hw, Quotient.mk _ jx⟩
      ⟨⟨some w, hun⟩, Quotient.mk _ jx⟩ := inc_regrowNewEdge_some_self R (R.ru.refl jx)
  have hincy : D.graph.Inc ⟨regrowNewEdge ∅ hw, Quotient.mk _ jy⟩
      ⟨⟨some w, hun⟩, Quotient.mk _ jx⟩ := inc_regrowNewEdge_some_self R (hru.mpr (.inr (.inl
        ⟨rfl, rfl⟩)))
  have hne_xy : (⟨regrowNewEdge ∅ hw, Quotient.mk _ jx⟩ :
      Σ s : E((T.contract {t.val}).regrow w ∅), Quotient (D.edgeRel s)) ≠
        ⟨regrowNewEdge ∅ hw, Quotient.mk _ jy⟩ := fun h' ↦
    hxy (hrt.mp (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2)))
  have : Finite V((T.contract {t.val}).regrow w ∅) := D.finite_vertexSet.to_subtype
  have : Finite V(D.graph) := by rw [vertexSet_graph]; infer_instance
  have hndtx : ¬ D.graph.IsDanglingEdge ⟨regrowNewEdge ∅ hw, Quotient.mk _ jx⟩ :=
    not_isDanglingEdge_of_inc_of_forall D.connected_graph hincy hndty fun f' hf' h1 h2 ↦
      ((hAu f' hf').elim (fun h' ↦ absurd h' h2) fun h' ↦ absurd h' h1)
  have hchx : (⟨⟨some aE.val, (some_mem_edgeSet_regrow hw).mpr aE.prop⟩, Quotient.mk _ jy⟩ :
      Σ s : E((T.contract {t.val}).regrow w ∅), Quotient (D.edgeRel s)) ∈
        chain D.graph ⟨regrowNewEdge ∅ hw, Quotient.mk _ jx⟩ := by
    have hyx : (⟨regrowNewEdge ∅ hw, Quotient.mk _ jy⟩ :
        Σ s : E((T.contract {t.val}).regrow w ∅), Quotient (D.edgeRel s)) ∈
          chain D.graph ⟨regrowNewEdge ∅ hw, Quotient.mk _ jx⟩ :=
      mem_chain_of_inc_of_forall hne_xy hincy hincx hndty hndtx fun f' hf' h1 h2 ↦
        ((hAu f' hf').elim (fun h' ↦ absurd h' h2) fun h' ↦ absurd h' h1)
    rw [← chain_eq_of_mem hyx]
    exact hchy
  -- the other new edges end at a leaf above `u`
  have hdang : ∀ i, i ≠ jx → i ≠ jy →
      D.graph.IsDanglingEdge ⟨regrowNewEdge ∅ hw, Quotient.mk _ i⟩ := fun i hix hiy ↦
    isDanglingEdge_regrowNewEdge_of_some_self R hgen (fun _ _ he _ _ ↦ absurd he
      (Set.notMem_empty _)) fun k hk ↦ hrt.mpr (by
        rcases hru.mp hk with h' | ⟨h', -⟩ | ⟨h', -⟩
        · exact h'
        · exact absurd h' hix
        · exact absurd h' hiy)
  -- change-minimality: `r = 2` at the cell `{jx, jy}` above the leaf `u`
  have hCu : {j | R.ru jx j} = {jx, jy} := Set.ext fun k ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [hru]
    constructor
    · rintro (rfl | ⟨-, rfl⟩ | ⟨h', -⟩)
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd h' hxy
    · rintro (rfl | rfl)
      · exact .inl rfl
      · exact .inr (.inl ⟨rfl, rfl⟩)
  have hrtinj : Function.Injective (Quotient.mk (D.edgeRel (regrowNewEdge ∅ hw))) := fun a b h' ↦
    hrt.mp (Quotient.exact h')
  have hrAu :
      D.toDTMorphism.r ⟨⟨⟨some w, hun⟩, Quotient.mk _ jx⟩, D.mem_vertexSet_graph _⟩ = 2 := by
    rw [toDTMorphism_r_mk, finsum_inc_regrow_empty_some (hw := hw), degree_regrow_some_self hw,
      Set.empty_inter, Set.ncard_empty]
    have hC : {j | D.vertexRel ⟨some w, hun⟩ jx j} = {j | R.ru jx j} := by
      ext j
      change regrowVertexRel M₀' w ∅ R.ru R.rv _ jx j ↔ R.ru jx j
      rw [regrowVertexRel_self]
    rw [hC, Set.ncard_image_of_injective _ hrtinj, hCu, Set.ncard_pair hxy]
    norm_num
  have hcm : D.toDTMorphism.IsChangeMinimal := by
    refine isChangeMinimal_regrowDatum_of_le R hcm₀ hgen (cu := 2) (cv := 0)
      (by rw [hch₀]; rfl) ?_ ?_ ?_ ?_
    · rw [degree_regrow_some_self hw, Set.empty_inter, Set.ncard_empty]
      norm_num
    · rw [degree_regrow_none hw, Set.sdiff_empty, ← incidenceCount_def,
        ← degree_eq_incidenceCount, hdeg]
      norm_num
    · exact hrAu.symm.le.trans
        (D.toDTMorphism.r_le_change ⟨⟨⟨some w, hun⟩, Quotient.mk _ jx⟩, D.mem_vertexSet_graph _⟩)
    · exact finsum_nonneg fun A ↦ finsum_nonneg fun _ ↦ D.toDTMorphism.r_nonneg A
  -- dangling-no-glue
  have hyE : (⟨regrowNewEdge ∅ hw, Quotient.mk _ jy⟩ :
      Σ s : E((T.contract {t.val}).regrow w ∅), Quotient (D.edgeRel s)) ∈
        E(D.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]; exact ⟨D.mem_edgeSet_graph' _, hndty⟩
  have hdng : D.toDTMorphism.DanglingNoGlue := by
    refine danglingNoGlue_regrowDatum_of_two_le R hdng₀ hgen (fun i h2 ↦ ?_) (fun i h2 ↦ ?_)
      (fun i h2 ↦ ?_)
    · have hi : R.ru i jy := by
        by_contra hiy
        have : {j | R.ru i j} = {i} := Set.ext fun k ↦ by
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          rw [hru]
          constructor
          · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · rfl
            · exact absurd (hru.mpr (.inr (.inl ⟨rfl, rfl⟩))) hiy
            · exact absurd (R.ru.refl _) hiy
          · rintro rfl; exact .inl rfl
        rw [this, Set.ncard_singleton] at h2
        omega
      exact not_isDanglingVertex_of_inc hyE (inc_regrowNewEdge_some_self R hi)
    · by_cases hi : i ∈ wClass M₀' hw i₀
      · by_cases hiy : i = jy
        · subst hiy
          have : {j | R.rv i j} = {i} := Set.ext fun k ↦ (hrvy k)
          rw [this, Set.ncard_singleton] at h2
          omega
        · exact not_isDanglingVertex_regrow_none R hgen ((leaf_rv_iff_of_mem hi).mpr
            ⟨hjx, ⟨fun h' ↦ absurd h' hiy, fun h' ↦ absurd h' hxy⟩⟩) haw (Set.notMem_empty _)
            hndx
      · have hs : {j | R.rv i j} = {j | M₀'.vertexRel ⟨w, hw⟩ i j} :=
          Set.ext fun _ ↦ leaf_rv_iff_of_not_mem (hab := hab) (hI := hI) (hdeg := hdeg)
            (hjx := hjx) (hxy := hxy) (hsing := hsing) hi
        rw [hs] at h2
        obtain ⟨e, he, -, j, hij, hnd'⟩ :=
          exists_not_isDanglingEdge_of_two_le hdng₀ aE i (hrout i hi) h2
        exact not_isDanglingVertex_regrow_none R hgen ((leaf_rv_iff_of_not_mem (hab := hab)
          (hI := hI) (hdeg := hdeg) (hjx := hjx) (hxy := hxy) (hsing := hsing) hi).mpr hij) he
          (Set.notMem_empty _) hnd'
    · have : {j | R.rt i j} = {i} := Set.ext fun k ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        rw [hrt]
        exact eq_comm
      rw [this, Set.ncard_singleton] at h2
      omega
  have hnr := DTMorphism.IsChangeMinimal.noReturn _ D.connected_graph hcm hdng
  have hnoc := forall_exists_not_mem_edgesAbove_regrow R fun i hnd' ↦ by
    by_cases hix : i = jx
    · subst hix
      exact ⟨_, hchx, fun h' ↦ by cases congrArg Subtype.val h'⟩
    · by_cases hiy : i = jy
      · subst hiy
        exact ⟨_, hchy, fun h' ↦ by cases congrArg Subtype.val h'⟩
      · exact absurd (hdang i hix hiy) hnd'
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hHD : (Nat.card E(combinatorialType D.graph) : ℤ) = 3 * g - 3 := by
    rw [card_edgeSet_combinatorialType_regrowDatum_eq R hgen hnoc,
      ← Nat.card_congr φ.typeEdgeEquiv, hH]
    have h2 := hPM.2.2.2.2.2.2
    have h3 : Nat.card E(combinatorialType M.graph) = m := by
      simpa using Nat.card_congr L.source
    omega
  have hgen' : D.graph.genus = g := hgen.trans (φ.toGraphIso.genus_eq.trans (hg.trans hM.2.2))
  have hP := isPossiblyFullDim_regrowDatum hM h R hgen' hcm hdng hnr hHD
  obtain ⟨hIn, hVia⟩ := CompatibleMember.regrowVia_spec L hM h hg hH φ R hP
  have hA' : ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := ∅) hw)).toGraphIso.vertexEquiv A₀).val =
      ⟨(isoRegrowLimit (M₀ := M₀') (S := ∅) hw).tree.vertexEquiv ⟨w, hw⟩, Quotient.mk _ i₀⟩ := by
    rw [Iso.toGraphIso_vertexEquiv_apply, Iso.graphVertex_trans, hφA]
    rfl
  let img : Fin d → E(D.graph) := fun k ↦
    ⟨⟨regrowNewEdge _ hw, Quotient.mk _ k⟩, mem_edgeSet_graph' _ _⟩
  have hKx : jx ∉ ({jy} : Finset (Fin d)) := by simpa using hxy
  have himg : Set.InjOn img ({jx, jy} : Finset (Fin d)) := by
    intro k hk k' hk' hkk'
    exact hrt.mp (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val hkk')).2))
  have hX : ∀ z, z ∈ (CompatibleMember.regrowVia L hM h hg hH φ R hP).edgesAboveInto
      ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := ∅) hw)).toGraphIso.vertexEquiv A₀) ∧
      ¬ D.graph.IsDanglingEdge z.val ↔ ∃ k ∈ ({jx, jy} : Finset (Fin d)), img k = z := by
    intro z
    constructor
    · rintro ⟨hz, hzd⟩
      obtain ⟨hz1, k, hk2, hk⟩ :=
        (mem_edgesAboveInto_regrowVia_iff L hM h hg hH φ R hP _ hA' z).mp hz
      have hzk : z = img k := by
        obtain ⟨⟨s', b⟩, hzm⟩ := z
        change s' = regrowNewEdge _ hw at hz1
        subst hz1
        change b = Quotient.mk _ k at hk2
        subst hk2
        rfl
      subst hzk
      by_cases hkx : k = jx
      · exact ⟨k, by simp [hkx], rfl⟩
      · by_cases hky : k = jy
        · exact ⟨k, by simp [hky], rfl⟩
        · exact absurd (hdang k hkx hky) hzd
    · rintro ⟨k, hk, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      refine ⟨(mem_edgesAboveInto_regrowVia_iff L hM h hg hH φ R hP _ hA' (img k)).mpr
        ⟨rfl, k, rfl, ?_⟩, ?_⟩
      · rcases hk with rfl | rfl
        exacts [hjx, hjy]
      · rcases hk with rfl | rfl
        exacts [hndtx, hndty]
  have hcard : Nat.card E(ndFibre (CompatibleMember.regrowVia L hM h hg hH φ R hP).limit
      (CompatibleMember.regrowVia L hM h hg hH φ R hP).datum
      ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := ∅) hw)).toGraphIso.vertexEquiv A₀)) ≤ 2 :=
    ((CompatibleMember.regrowVia L hM h hg hH φ R hP).card_edgeSet_ndFibre_le _
      (({jx, jy} : Finset (Fin d)).image img) fun z hz hzd ↦ by
        obtain ⟨k, hk, rfl⟩ := (hX z).mp ⟨hz, hzd⟩
        exact Finset.mem_image_of_mem _ hk).trans (Finset.card_image_le.trans
          Finset.card_le_two)
  obtain ⟨P, hPic⟩ := exists_hasPictureVia_of_card_le_two hM hg A₀ hnd _ hIn _ hcard
  obtain ⟨h₁, h₁m, h₁l⟩ := hl
  refine ⟨CompatibleMember.regrowVia L hM h hg hH φ R hP,
    φ.trans (isoRegrowLimit (M₀ := M₀') (S := ∅) hw), ⟨some w, hun⟩, P, hIn, hVia,
    regrow_inc_none.mpr ⟨hw, .inl rfl⟩, ?_, hPic, ?_, ?_⟩
  · ext s
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hs _
    exact Set.notMem_empty _ ((side_regrowVia_some L hM h hg hH φ hφ R hP s).mp hs).2
  · rw [hPic.edgeData_eq_map {jx, jy} img himg hX (fun _ ↦ l) fun k hk hh hkh ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact regrowVia_label_eq φ hφ R hVia hp h₁m h₁l hchx hh hkh
      · exact regrowVia_label_eq φ hφ R hVia hp h₁m h₁l hchy hh hkh]
    have h1 : ∀ k, D.edgeIndex (img k) = 1 := fun k ↦ by
      refine (edgeIndex_mk (M₀ := D) (regrowNewEdge _ hw) k _).trans ?_
      rw [show {j | D.edgeRel (regrowNewEdge ∅ hw) k j} = {k} from
        Set.ext fun j ↦ (hrt.trans eq_comm), Set.ncard_singleton]
    rw [Finset.insert_val_of_notMem hKx, Multiset.map_cons, Finset.singleton_val,
      Multiset.map_singleton]
    change {(D.edgeIndex (img jx), l), (D.edgeIndex (img jy), l)} = _
    rw [h1, h1]
  · -- the attach partition: `{jy}` and the rest of `A₀`, above `v`
    intro ε ε' s s' j j' hε hε' hs hs' hj hj'
    rw [(regrowVia_attach_eq_attach_iff L hM h hg hH φ R hP hφA hPic ε ε' hε hε' hs hs' hj
      hj').1 (Set.notMem_empty _) (Set.notMem_empty _), leaf_rv_iff_of_mem hj]
    exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hj', h'⟩⟩

/-- DV19, §6.7, Case {w2-r2} (E), Base I, in `M₀` itself: the copy of `exists_leaf_member` is `M₀`
relabelled beyond `β` by the transposition of the dangling sheet `x₄` with the one sheet `jy` of
`[α, jy]`. The member has side `∅` and picture `{(1, l), (1, l)}`. -/
theorem exists_leaf_member_of (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hAm : (⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ : Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) ∈
      V(M₀.graph))
    (hnd : ¬ M₀.graph.IsDanglingVertex ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    {aE bE : E(T.contract {t.val})} (hab : aE ≠ bE)
    (hI : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔ e = aE ∨ e = bE)
    (hdeg : (T.contract {t.val}).degree w = 2)
    (hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₀.toDTMorphism.IsChangeMinimalAt y)
    (hch₀ : M₀.toDTMorphism.change ⟨w, hw⟩ = 2) (hdng₀ : M₀.toDTMorphism.DanglingNoGlue)
    (hrout : ∀ i ∉ wClass M₀ hw i₀,
      M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ ≤ 1)
    {jx jy x₄ : Fin d} (hjx : jx ∈ wClass M₀ hw i₀) (hjy : jy ∈ wClass M₀ hw i₀)
    (hx₄ : x₄ ∈ wClass M₀ hw i₀) (hxy : ¬ M₀.edgeRel aE jx jy)
    (hcovA : ∀ k ∈ wClass M₀ hw i₀, M₀.edgeRel aE jx k ∨ k = jy)
    (hndx : ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ jx⟩)
    (hndy : ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ jy⟩)
    (hd₄ : M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ x₄⟩) {l : Fin m}
    (hl : ∃ h₁ : E(combinatorialType M.graph),
      (⟨ofContractEdge aE, Quotient.mk _ jy⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val ∧
        L.source h₁ = l) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
      (P : LocalPicture M₀ ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, hAm⟩ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = ∅ ∧
        N.HasPictureVia f ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, hAm⟩ P ∧
        P.edgeData = {(1, l), (1, l)} ∧
        ∀ (ε ε' : M₀.graph.ndEdges (⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ :
            Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
          (s s' : E(T.contract {t.val})) (j j' : Fin d),
          ε.val.val = ⟨s, Quotient.mk _ j⟩ → ε'.val.val = ⟨s', Quotient.mk _ j'⟩ →
          (T.contract {t.val}).Inc s.val w → (T.contract {t.val}).Inc s'.val w →
          j ∈ wClass M₀ hw i₀ → j' ∈ wClass M₀ hw i₀ →
          (P.attach ε = P.attach ε' ↔ ((s = aE ∧ j = jy) ∨ (s = bE ∧ j = x₄) ↔
            (s' = aE ∧ j' = jy) ∨ (s' = bE ∧ j' = x₄))) := by
  classical
  have hbw : (T.contract {t.val}).Inc bE.val w := (hI bE).mpr (.inr rfl)
  have haw : (T.contract {t.val}).Inc aE.val w := (hI aE).mpr (.inl rfl)
  have hjxy : jx ≠ jy := fun h' ↦ hxy (h' ▸ (M₀.edgeRel aE).refl jx)
  obtain ⟨yb, hyb⟩ := hbw
  set wv : V(T.contract {t.val}) := ⟨w, hw⟩ with hwvdef
  have hwyb : (T.contract {t.val}).IsLink bE.val wv.val
      (⟨yb, hyb.right_mem⟩ : V(T.contract {t.val})).val := hyb
  set σ : Equiv.Perm (Fin d) := Equiv.swap x₄ jy with hσdef
  have hσ : ∀ i, M₀.vertexRel wv i (σ i) := fun i ↦ by
    by_cases hi : i = x₄
    · rw [hi, hσdef, Equiv.swap_apply_left]
      exact rel_of_mem_wClass hx₄ hjy
    · by_cases hi' : i = jy
      · rw [hi', hσdef, Equiv.swap_apply_right]
        exact rel_of_mem_wClass hjy hx₄
      · rw [hσdef, Equiv.swap_apply_of_ne_of_ne hi hi']
  set M₁ := M₀.relabelBranch hwyb hσ with hM₁
  set φ : M₀.Iso M₁ := relabelBranchIso hwyb hσ with hφdef
  have hφe : ∀ s, φ.tree.edgeEquiv s = s := relabelBranchIso_tree_edgeEquiv hwyb hσ
  have hφv : ∀ y, φ.tree.vertexEquiv y = y := relabelBranchIso_tree_vertexEquiv hwyb hσ
  have hφA : φ.graphVertex ⟨wv, Quotient.mk _ i₀⟩ = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ :=
    relabelBranchIso_graphVertex_left hwyb hσ i₀
  have hA₁ : ∀ k, k ∈ wClass M₁ hw i₀ ↔ k ∈ wClass M₀ hw i₀ := fun k ↦ by
    change M₁.vertexRel wv i₀ k ↔ M₀.vertexRel wv i₀ k
    rw [hM₁, relabelBranch_vertexRel_left]
  have hRa : M₁.edgeRel aE = M₀.edgeRel aE := relabelBranch_edgeRel_of_inc hwyb hσ haw hab
  have hRb : ∀ i k, M₁.edgeRel bE i k ↔ M₀.edgeRel bE (σ.symm i) (σ.symm k) := fun i k ↦ by
    rw [hM₁, relabelBranch_edgeRel_self, Setoid.comap_rel]
  have hpa : ∀ j, φ.edgePerm aE j = j := fun j ↦ by
    rw [hφdef, relabelBranchIso_edgePerm_of_inc hwyb hσ haw hab]
    rfl
  have hpb : ∀ j, φ.edgePerm bE j = σ j := fun j ↦ by
    rw [hφdef, relabelBranchIso_edgePerm_self]
  have hdang : ∀ (τ : E(T.contract {t.val})) (j : Fin d),
      M₁.graph.IsDanglingEdge ⟨τ, Quotient.mk _ (φ.edgePerm τ j)⟩ ↔
        M₀.graph.IsDanglingEdge ⟨τ, Quotient.mk _ j⟩ := fun τ j ↦ by
    have himg : φ.toGraphIso.edgeEquiv ⟨⟨τ, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩ =
        ⟨⟨τ, Quotient.mk _ (φ.edgePerm τ j)⟩, M₁.mem_edgeSet_graph' _⟩ :=
      Subtype.ext ((Iso.toGraphIso_edgeEquiv_apply φ _).trans (φ.graphEdge_mk_of_eq (hφe τ) j))
    have := φ.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph
      ⟨⟨τ, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩
    rw [himg] at this
    exact this
  have hr₁ : ∀ i, M₁.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ =
      M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ := fun i ↦ by
    have hv : φ.toGraphIso.vertexEquiv ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ =
        ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ :=
      Subtype.ext ((Iso.toGraphIso_vertexEquiv_apply φ _).trans
        (relabelBranchIso_graphVertex_left hwyb hσ i))
    rw [← hv, φ.r_toGraphIso]
  have hcm₁ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₁.toDTMorphism.IsChangeMinimalAt y := by
    intro y hy
    have h1 := φ.change_vertexEquiv y
    rw [hφv] at h1
    unfold DTMorphism.IsChangeMinimalAt
    rw [h1]
    exact hcm₀ y hy
  have hch₁ : M₁.toDTMorphism.change ⟨w, hw⟩ = 2 := by
    have h1 := φ.change_vertexEquiv ⟨w, hw⟩
    rw [hφv] at h1
    rw [h1]
    exact hch₀
  have hσx : σ x₄ = jy := by rw [hσdef, Equiv.swap_apply_left]
  have hσy : σ jy = x₄ := by rw [hσdef, Equiv.swap_apply_right]
  have hσs : ∀ k, σ.symm k = σ k := fun k ↦ by rw [hσdef, Equiv.symm_swap]
  -- the class of `x₄` above `β` is `{x₄}` (dangling-no-glue)
  have hx₄b : ∀ j, M₀.edgeRel bE x₄ j → j = x₄ := by
    have h1 : {j | M₀.edgeRel bE x₄ j}.ncard ≤ 1 := by
      by_contra h2
      exact not_isDanglingEdge_of_two_le hdng₀ bE x₄ (by omega) hd₄
    intro j hj
    exact (Set.ncard_le_one (Set.toFinite _)).mp h1 j hj x₄ ((M₀.edgeRel _).refl x₄)
  have hsing : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w →
      ∀ k, M₁.edgeRel e jy k → k = jy := by
    intro e he k hk
    rcases (hI e).mp he with rfl | rfl
    · rw [hRa] at hk
      have hkA : k ∈ wClass M₀ hw i₀ :=
        (mem_wClass_iff_of_rel (M₀.refinement ⟨w, hw⟩ e haw hk)).mp hjy
      rcases hcovA k hkA with h' | h'
      · exact absurd ((M₀.edgeRel _).trans h' ((M₀.edgeRel _).symm hk)) hxy
      · exact h'
    · rw [hRb, hσs, hσs, hσy] at hk
      have := congrArg σ (hx₄b _ hk)
      rwa [hσdef, Equiv.swap_apply_self, ← hσdef, hσx] at this
  have hdby : M₁.graph.IsDanglingEdge ⟨bE, Quotient.mk _ jy⟩ := by
    rw [← hσx, ← hpb, hdang]; exact hd₄
  have hndx' : ¬ M₁.graph.IsDanglingEdge ⟨aE, Quotient.mk _ jx⟩ := by
    rw [← hpa jx, hdang]; exact hndx
  have hndy' : ¬ M₁.graph.IsDanglingEdge ⟨aE, Quotient.mk _ jy⟩ := by
    rw [← hpa jy, hdang]; exact hndy
  obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD, hatt⟩ := exists_leaf_member (i₀ := i₀) L hM h
    hg hH φ hφe ⟨⟨wv, Quotient.mk _ i₀⟩, hAm⟩ hφA hnd hab hI hdeg hcm₁ hch₁ (φ.danglingNoGlue hdng₀)
    (fun i hi ↦ by rw [hr₁]; exact hrout i fun h' ↦ hi ((hA₁ i).mpr h'))
    ((hA₁ jx).mpr hjx) ((hA₁ jy).mpr hjy) hjxy hsing hndx' hndy' hdby (hpa jy) hl
  refine ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD, fun ε ε' s s' j j' hε hε' hs hs' hj hj' ↦ ?_⟩
  -- `φ` fixes the sheets beyond `α` and swaps `x₄`, `jy` beyond `β`
  -- the sheet `jy` beyond `α` and the sheet `x₄ = σ⁻¹ jy` beyond `β` are the ones sent to `jy`
  have hperm : ∀ (s : E(T.contract {t.val})) (j : Fin d), (T.contract {t.val}).Inc s.val w →
      (φ.edgePerm s j = jy ↔ (s = aE ∧ j = jy) ∨ (s = bE ∧ j = x₄)) := by
    intro s j hs
    rcases (hI s).mp hs with rfl | rfl
    · rw [hpa]
      exact ⟨fun h' ↦ .inl ⟨rfl, h'⟩, fun h' ↦ h'.elim (fun h'' ↦ h''.2)
        fun h'' ↦ absurd h''.1 hab⟩
    · rw [hpb, ← hσx]
      exact ⟨fun h' ↦ .inr ⟨rfl, σ.injective h'⟩, fun h' ↦ h'.elim
        (fun h'' ↦ absurd h''.1.symm hab) fun h'' ↦ by rw [h''.2]⟩
  have hmem : ∀ (s : E(T.contract {t.val})) (j : Fin d), (T.contract {t.val}).Inc s.val w →
      j ∈ wClass M₀ hw i₀ → φ.edgePerm s j ∈ wClass M₁ hw i₀ := by
    intro s j hs hj
    rw [hA₁]
    rcases (hI s).mp hs with rfl | rfl
    · rw [hpa]; exact hj
    · rw [hpb]; exact (M₀.vertexRel wv).trans hj (hσ j)
  have hg : ∀ {ε : M₀.graph.ndEdges (⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))} {s j},
      ε.val.val = ⟨s, Quotient.mk _ j⟩ →
      φ.graphEdge ε.val.val = ⟨s, Quotient.mk _ (φ.edgePerm s j)⟩ := fun hε ↦ by
    rw [hε]; exact φ.graphEdge_mk_of_eq (hφe _) _
  rw [hatt ε ε' s s' _ _ (hg hε) (hg hε') hs hs' (hmem s j hs hj) (hmem s' j' hs' hj'),
    hperm s j hs, hperm s' j' hs']

end LeafMember

end W2

namespace W2

section SlotPicture

open W3

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {hw : w ∈ V(T.contract {t.val})} {aE : E(T.contract {t.val})} {i₀ : Fin d} {XU XV XT : Type*}
  {gU : Fin d → XU} {gV : Fin d → XV} {gT : Fin d → XT}

/-- DV19, §6.7, Case {w2} (E): a change-minimal slot of `A₀` (as `exists_slot_member_via` of Case
{w3}) whose non-dangling new edges are the classes of a set `K` of at most two sheets, with labels
`lab`, gives a member of `P*(M₀)` with side `{α}` and a picture at `A₀` whose edge data are the
sizes and labels of those classes. -/
theorem exists_slot_member_pic [DecidableEq XU] (L : M.Labelling m m) (hM : M.IsFD g)
    (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {M₀' : GluingDatum (T.contract {t.val}) d} (φ : M₀.Iso M₀')
    (hφ : ∀ s, φ.tree.edgeEquiv s = s) (A₀ : V(M₀.graph))
    (hφA : φ.graphVertex A₀.val = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val)
    (haE : (T.contract {t.val}).Inc aE.val w) (hc : SlotConditions M₀' hw aE i₀ gU gV gT)
    (hrout : ∀ i ∉ wClass M₀' hw i₀,
      M₀'.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀'.mem_vertexSet_graph _⟩ ≤ 1)
    (hcount : (gT '' wClass M₀' hw i₀).ncard + 1 =
      (gU '' wClass M₀' hw i₀).ncard + (gV '' wClass M₀' hw i₀).ncard)
    (hcm : (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).toDTMorphism.IsChangeMinimal)
    (hAu : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gU i = gU j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gU i = gU j ∧ ¬ M₀'.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩)
    (hAv : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gV i = gV j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gV i = gV j ∧ ∃ e : E(T.contract {t.val}),
        (T.contract {t.val}).Inc e.val w ∧ e ≠ aE ∧ ¬ M₀'.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩)
    (hAt : ∀ i ∈ wClass M₀' hw i₀, SlotLiveT M₀' hw aE i₀ gU gV gT i ∨
      (SlotDanglingT M₀' hw aE i₀ gU gV gT i ∧
        {j | j ∈ wClass M₀' hw i₀ ∧ gT i = gT j}.ncard = 1))
    (K : Finset (Fin d)) (hKA : ∀ k ∈ K, k ∈ wClass M₀' hw i₀)
    (hKlive : ∀ k ∈ K, SlotLiveT M₀' hw aE i₀ gU gV gT k)
    (hKcov : ∀ k ∈ wClass M₀' hw i₀, SlotLiveT M₀' hw aE i₀ gU gV gT k →
      ∃ k' ∈ K, gT k = gT k')
    (hKinj : ∀ k ∈ K, ∀ k' ∈ K, gT k = gT k' → k = k') (hK2 : K.card ≤ 2) (lab : Fin d → Fin m)
    (hlab : ∀ k ∈ K, ∀ L' : (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).Labelling m m,
      CompatibleVia L L' (φ.trans (isoRegrowLimit (M₀ := M₀') (S := {aE.val}) hw)) →
      ∀ hh : E(combinatorialType (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph),
        (⟨regrowNewEdge _ hw, Quotient.mk _ k⟩ : Σ s : E((T.contract {t.val}).regrow w {aE.val}),
          Quotient ((regrowDatum (slotRegrowSetoids gU gV gT haE hc)).edgeRel s)) ∈ hh.val →
        L'.source hh = lab k) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {aE} ∧ N.HasPictureVia f A₀ P ∧
        P.edgeData = K.val.map (fun k ↦ ({j | j ∈ wClass M₀' hw i₀ ∧ gT k = gT j}.ncard, lab k)) ∧
        ∀ (ε : M₀.graph.ndEdges A₀.val) (j : Fin d),
          φ.graphEdge ε.val.val = ⟨aE, Quotient.mk _ j⟩ → j ∈ wClass M₀' hw i₀ →
          P.edgesAt (P.attach ε) = (K.filter fun k ↦ gU k = gU j).val.map
            fun k ↦ ({j' | j' ∈ wClass M₀' hw i₀ ∧ gT k = gT j'}.ncard, lab k) := by
  classical
  set R := slotRegrowSetoids gU gV gT haE hc with hRdef
  have : Fintype E((T.contract {t.val}).regrow w {aE.val}) :=
    @Fintype.ofFinite _ (finite_edgeSet_regrow (S := {aE.val}) M₀' hw).to_subtype
  have hgen' := genus_slot haE hc hcount
  have hP := isPossiblyFullDim_slot_of_isChangeMinimal L hM h hg hH φ haE hc hrout hcount hcm hAu
    hAv hAt
  obtain ⟨hIn, hVia⟩ := CompatibleMember.regrowVia_spec L hM h hg hH φ R hP
  set N := CompatibleMember.regrowVia L hM h hg hH φ R hP with hNdef
  set f := φ.trans (isoRegrowLimit (M₀ := M₀') (S := {aE.val}) hw) with hfdef
  have hA' : (f.toGraphIso.vertexEquiv A₀).val =
      ⟨(isoRegrowLimit (M₀ := M₀') (S := {aE.val}) hw).tree.vertexEquiv ⟨w, hw⟩,
        Quotient.mk _ i₀⟩ := by
    rw [Iso.toGraphIso_vertexEquiv_apply, Iso.graphVertex_trans, hφA]
    rfl
  let img : Fin d → E(N.datum.graph) := fun k ↦
    ⟨⟨regrowNewEdge _ hw, Quotient.mk _ k⟩, mem_edgeSet_graph' _ _⟩
  have himg_eq : ∀ {k k' : Fin d}, k ∈ wClass M₀' hw i₀ → k' ∈ wClass M₀' hw i₀ →
      (img k = img k' ↔ gT k = gT k') := by
    intro k k' hk hk'
    constructor
    · intro hkk'
      have h'' : R.rt k k' :=
        Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val hkk')).2)
      exact ((slot_rt_iff haE hc hk).mp h'').2
    · intro hkk'
      exact Subtype.ext (congrArg (Sigma.mk _)
        (Quotient.sound ((slot_rt_iff haE hc hk).mpr ⟨hk', hkk'⟩)))
  have himg : Set.InjOn img K := fun k hk k' hk' hkk' ↦
    hKinj k hk k' hk' ((himg_eq (hKA k hk) (hKA k' hk')).mp hkk')
  have hX : ∀ z, z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge z.val ↔ ∃ k ∈ K, img k = z := by
    intro z
    constructor
    · rintro ⟨hz, hzd⟩
      obtain ⟨hz1, k, hk2, hk⟩ :=
        (mem_edgesAboveInto_regrowVia_iff L hM h hg hH φ R hP _ hA' z).mp hz
      have hkA : k ∈ wClass M₀' hw i₀ := hk
      have hzk : z = img k := by
        obtain ⟨⟨s, b⟩, hzm⟩ := z
        change s = regrowNewEdge _ hw at hz1
        subst hz1
        change b = Quotient.mk _ k at hk2
        subst hk2
        rfl
      subst hzk
      rcases hAt k hkA with hl | ⟨hd, -⟩
      · obtain ⟨k', hk', hkk'⟩ := hKcov k hkA hl
        exact ⟨k', hk', ((himg_eq (hKA k' hk') hkA).mpr hkk'.symm)⟩
      · exact absurd (hd.isDanglingEdge haE hc hgen' hkA) hzd
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(mem_edgesAboveInto_regrowVia_iff L hM h hg hH φ R hP _ hA' (img k)).mpr
        ⟨rfl, k, rfl, hKA k hk⟩, (SlotLiveT.spec haE hc hgen' (hKA k hk) (hKlive k hk)).1⟩
  have hcard : Nat.card E(ndFibre N.limit N.datum (f.toGraphIso.vertexEquiv A₀)) ≤ 2 :=
    (N.card_edgeSet_ndFibre_le _ (K.image img) fun z hz hzd ↦ by
      obtain ⟨k, hk, rfl⟩ := (hX z).mp ⟨hz, hzd⟩
      exact Finset.mem_image_of_mem _ hk).trans (Finset.card_image_le.trans hK2)
  obtain ⟨P, hPic⟩ := exists_hasPictureVia_of_card_le_two hM hg A₀ hnd N hIn f hcard
  refine ⟨N, f, ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, P, hIn, hVia,
    regrow_inc_none.mpr ⟨hw, .inl rfl⟩, ?_, hPic, ?_, ?_⟩
  · ext s
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun h' ↦ Subtype.ext ((side_regrowVia_some L hM h hg hH φ hφ R hP s).mp h'.1).2,
      fun h' ↦ ?_⟩
    subst h'
    exact ⟨(side_regrowVia_some L hM h hg hH φ hφ R hP _).mpr ⟨haE, rfl⟩, haE⟩
  · rw [hPic.edgeData_eq_map K img himg hX lab fun k hk hh hkh ↦ hlab k hk N.labelling hVia hh hkh]
    refine Multiset.map_congr rfl fun k hk ↦ ?_
    have hkK : k ∈ K := hk
    congr 1
    refine (edgeIndex_mk (M₀ := regrowDatum R) (regrowNewEdge _ hw) k _).trans ?_
    congr 1
    ext j
    exact slot_rt_iff haE hc (hKA k hkK)
  · -- the edges of the picture at the vertex of `ε`: the cell `[some w₀, j]` above `u`
    intro ε j hε hj
    have hsV : some w ∈ V((T.contract {t.val}).regrow w {aE.val}) :=
      some_mem_vertexSet_regrow.mpr hw
    have hinc : ∀ k, k ∈ wClass M₀' hw i₀ → (N.datum.graph.Inc (img k).val
        ⟨⟨some w, hsV⟩, Quotient.mk _ j⟩ ↔ gU k = gU j) := fun k hk ↦ by
      rw [N.datum.graph_inc]
      constructor
      · rintro ⟨-, l, hl1, hl2⟩
        have h1 : R.rt l k := Quotient.exact hl1
        have h2 : R.ru l j := by
          have := Quotient.exact hl2
          change regrowVertexRel M₀' w {aE.val} R.ru R.rv ⟨some w, hsV⟩ l j at this
          rwa [regrowVertexRel_self] at this
        have h3 : R.ru k j := R.ru.trans (R.ru.symm (R.rt_le_u h1)) h2
        exact ((slot_ru_iff haE hc hk).mp h3).2
      · intro hkj
        refine ⟨regrow_inc_none.mpr ⟨hw, .inl rfl⟩, k, rfl, ?_⟩
        apply Quotient.sound
        change regrowVertexRel M₀' w {aE.val} R.ru R.rv ⟨some w, hsV⟩ k j
        rw [regrowVertexRel_self]
        exact (slot_ru_iff haE hc hk).mpr ⟨hj, hkj⟩
    rw [hPic.edgesAt_attach_eq_map ε
      (A := ⟨⟨⟨some w, hsV⟩, Quotient.mk _ j⟩, (regrowDatum R).mem_vertexSet_graph _⟩)
      (regrowVia_inc_edgeOver L hM h hg hH φ R hP ε.val hε haE (.inl ⟨rfl, rfl⟩) hsV)
      (regrowVia_contractsTo L hM h hg hH φ R hP hφA (.inr rfl) hsV hj)
      (K.filter fun k ↦ gU k = gU j) img (himg.mono (Finset.filter_subset _ _)) ?_ lab
      fun k hk hh hkh ↦ hlab k (Finset.mem_filter.mp hk).1 N.labelling hVia hh hkh]
    · refine Multiset.map_congr rfl fun k hk ↦ ?_
      have hkK : k ∈ K := (Finset.mem_filter.mp hk).1
      congr 1
      refine (edgeIndex_mk (M₀ := regrowDatum R) (regrowNewEdge _ hw) k _).trans ?_
      congr 1
      ext j'
      exact slot_rt_iff haE hc (hKA k hkK)
    · intro z
      constructor
      · rintro ⟨hz, hzd, hzA⟩
        obtain ⟨k, hk, rfl⟩ := (hX z).mp ⟨hz, hzd⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨hk, (hinc k (hKA k hk)).mp hzA⟩, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨hkK, hkj⟩ := Finset.mem_filter.mp hk
        obtain ⟨h1, h2⟩ := (hX (img k)).mpr ⟨k, hkK, rfl⟩
        exact ⟨h1, h2, (hinc k (hKA k hkK)).mpr hkj⟩

end SlotPicture

section WholeMember

open W3

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {hw : w ∈ V(T.contract {t.val})} {i₀ : Fin d}

/-- DV19, §6.7, Case {w2} (E), the member with `A₀` whole on both sides (Base II.1.M of
{w2-r2-nd3-M}, and `Ã` at the `α`-end in {w2-r1}): side `{α}`, one cell above each end, one new
edge `[t₁, A₀]` on the chain of the edge `[β, j_β]` (the cell above `v` is divalent in the core).
Its picture is `{(|A₀|, l)}`. -/
theorem exists_whole_member (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {aE bE : E(T.contract {t.val})} (hab : aE ≠ bE)
    (hI : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔ e = aE ∨ e = bE)
    (hdeg : (T.contract {t.val}).degree w = 2)
    (hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₀.toDTMorphism.IsChangeMinimalAt y)
    (hch₀ : M₀.toDTMorphism.change ⟨w, hw⟩ = 2)
    (hrout : ∀ i ∉ wClass M₀ hw i₀,
      M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ ≤ 1)
    (hu2 : 2 ≤ (Quotient.mk (M₀.edgeRel aE) '' wClass M₀ hw i₀).ncard)
    (hv1 : 2 ≤ (Quotient.mk (M₀.edgeRel bE) '' wClass M₀ hw i₀).ncard ∨ ∃ i ∉ wClass M₀ hw i₀,
      1 ≤ M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩)
    (hnd : ¬ M₀.graph.IsDanglingVertex ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    {ja jb : Fin d} (hja : ja ∈ wClass M₀ hw i₀)
    (hnda : ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ ja⟩)
    (hjb : jb ∈ wClass M₀ hw i₀) (hndb : ¬ M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ jb⟩)
    (hdiv : ∀ k ∈ wClass M₀ hw i₀, M₀.edgeRel bE jb k ∨
      M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ k⟩)
    {l : Fin m}
    (hlab : (∃ h₁ : E(combinatorialType M.graph),
        (⟨ofContractEdge bE, Quotient.mk _ jb⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val ∧
          L.source h₁ = l) ∨
      ((∀ k ∈ wClass M₀ hw i₀, M₀.edgeRel aE ja k ∨
          M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k⟩) ∧
        ∃ h₁ : E(combinatorialType M.graph),
          (⟨ofContractEdge aE, Quotient.mk _ ja⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val ∧
            L.source h₁ = l)) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
      (P : LocalPicture M₀ ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {aE} ∧
        N.HasPictureVia f ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ P ∧
        P.edgeData = {((wClass M₀ hw i₀).ncard, l)} := by
  classical
  have hi₀ : i₀ ∈ wClass M₀ hw i₀ := (M₀.vertexRel _).refl i₀
  have hvn : none ∈ V((T.contract {t.val}).regrow w {aE.val}) := by
    rw [vertexSet_regrow]; exact Set.mem_insert _ _
  have haw : (T.contract {t.val}).Inc aE.val w := (hI aE).mpr (.inl rfl)
  have hbw : (T.contract {t.val}).Inc bE.val w := (hI bE).mpr (.inr rfl)
  have hone : ∀ (X : Type) (x : X) (C : Set (Fin d)), C.Nonempty →
      ((fun _ ↦ x) '' C).ncard = 1 := fun X x C hC ↦ by
    rw [Set.Nonempty.image_const hC, Set.ncard_singleton]
  have hc : SlotConditions M₀ hw aE i₀ (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ()) :=
    { tu := fun _ _ _ _ _ ↦ rfl
      tv := fun _ _ _ _ _ ↦ rfl
      conn := fun i hi j hj ↦ Relation.EqvGen.rel i j ⟨hi, hj, Or.inl rfl⟩
      au := fun _ _ _ _ _ ↦ rfl
      bv := fun _ _ _ _ _ _ _ _ ↦ rfl
      rhv := fun i hi ↦ by
        rw [finsum_inc_ne_of_two hI hab, hdeg,
          hone Unit () {j | j ∈ wClass M₀ hw i₀ ∧ () = ()} ⟨i, hi, rfl⟩]
        have : 1 ≤ (Quotient.mk (M₀.edgeRel bE) '' {j | j ∈ wClass M₀ hw i₀ ∧ () = ()}).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, i, ⟨hi, rfl⟩, rfl⟩
        push_cast
        omega }
  have hcount : ((fun _ ↦ ()) '' wClass M₀ hw i₀).ncard + 1 =
      ((fun _ ↦ ()) '' wClass M₀ hw i₀).ncard +
      ((fun _ ↦ ()) '' wClass M₀ hw i₀).ncard := by
    rw [hone Unit () (wClass M₀ hw i₀) ⟨i₀, hi₀⟩]
  have hgen := genus_slot haw hc hcount
  have hCA : {j | j ∈ wClass M₀ hw i₀ ∧ () = ()} = wClass M₀ hw i₀ := by ext; simp
  have hcm : (regrowDatum (slotRegrowSetoids (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ()) haw
      hc)).toDTMorphism.IsChangeMinimal := by
    have hinc2 : (T.contract {t.val}).incidenceSet w = {aE.val, bE.val} := by
      ext e
      constructor
      · intro he
        rcases (hI ⟨e, he.edge_mem⟩).mp he with h' | h'
        · exact .inl (congrArg Subtype.val h')
        · exact .inr (congrArg Subtype.val h')
      · rintro (rfl | rfl)
        · exact haw
        · exact hbw
    have hab' : aE.val ≠ bE.val := fun h' ↦ hab (Subtype.ext h')
    refine isChangeMinimal_regrowDatum_of_le _ hcm₀ hgen (cu := 1) (cv := 1) (by rw [hch₀]; rfl)
      ?_ ?_ ?_ ?_
    · rw [degree_regrow_some_self hw, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr haw),
        Set.ncard_singleton]
      norm_num
    · have hd : (T.contract {t.val}).incidenceSet w \ {aE.val} = {bE.val} := by
        rw [hinc2]
        ext e
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, h'⟩
          · exact absurd rfl h'
          · rfl
        · rintro rfl
          exact ⟨.inr rfl, fun h' ↦ hab' h'.symm⟩
      rw [degree_regrow_none hw, hd, Set.ncard_singleton]
      norm_num
    · have h1 := r_slot_u haw hc hi₀
      have h2 : _ ≤ (regrowDatum (slotRegrowSetoids (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ())
          haw hc)).toDTMorphism.change ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ :=
        (regrowDatum (slotRegrowSetoids (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ()) haw
          hc)).toDTMorphism.r_le_change ⟨⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩,
            Quotient.mk _ i₀⟩, mem_vertexSet_graph _ _⟩
      rw [hCA, hone Unit () (wClass M₀ hw i₀) ⟨i₀, hi₀⟩] at h1
      omega
    · rcases hv1 with hv1 | ⟨i, hi, hri⟩
      · have h1 := r_slot_v haw hc hi₀
        have h2 : _ ≤ (regrowDatum (slotRegrowSetoids (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ())
            haw hc)).toDTMorphism.change
              ⟨none, hvn⟩ :=
          (regrowDatum (slotRegrowSetoids (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ()) haw
            hc)).toDTMorphism.r_le_change ⟨⟨⟨none, hvn⟩, Quotient.mk _ i₀⟩, mem_vertexSet_graph _ _⟩
        rw [hCA, hone Unit () (wClass M₀ hw i₀) ⟨i₀, hi₀⟩, finsum_inc_ne_of_two hI hab,
          hdeg] at h1
        push_cast at h1
        omega
      · have h1 := r_slot_v_of_not_mem haw hc hi
        have h2 : _ ≤ (regrowDatum (slotRegrowSetoids (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ())
            haw hc)).toDTMorphism.change
              ⟨none, hvn⟩ :=
          (regrowDatum (slotRegrowSetoids (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ()) haw
            hc)).toDTMorphism.r_le_change ⟨⟨⟨none, hvn⟩, Quotient.mk _ i⟩, mem_vertexSet_graph _ _⟩
        omega
  have hab'' : bE ≠ aE := Ne.symm hab
  have hS : ∀ k ∈ wClass M₀ hw i₀, () = () → ∀ e : E(T.contract {t.val}),
      (T.contract {t.val}).Inc e.val w →
      e ≠ aE → (e = bE ∧ M₀.edgeRel bE jb k) ∨ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ := by
    intro k hk _ e he hne
    rcases (hI e).mp he with rfl | rfl
    · exact absurd rfl hne
    · rcases hdiv k hk with h' | h'
      · exact .inl ⟨rfl, h'⟩
      · exact .inr h'
  have hlive : ∀ i ∈ wClass M₀ hw i₀,
      SlotLiveT M₀ hw aE i₀ (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ()) i :=
    fun i hi ↦ .inr ⟨jb, hjb, rfl, bE, hbw, hab'', hndb, hS, fun _ _ _ ↦ .inl rfl⟩
  obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD, -⟩ := exists_slot_member_pic (i₀ := i₀) L hM h
    hg hH (Iso.refl M₀) (fun _ ↦ rfl) ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ rfl
    hnd haw hc hrout hcount hcm (fun _ _ _ ↦ ⟨ja, hja, rfl, hnda⟩)
    (fun _ _ _ ↦ ⟨jb, hjb, rfl, bE, hbw, hab'', hndb⟩) (fun i hi ↦ .inl (hlive i hi)) {jb}
    (by simpa using hjb) (by simpa using hlive jb hjb) (fun k _ _ ↦ ⟨jb, by simp, rfl⟩)
    (fun k hk k' hk' _ ↦ by simp_all) (by simp) (fun _ ↦ l) (fun k hk L' hf hh hkh ↦ by
      obtain rfl : k = jb := by simpa using hk
      rcases hlab with ⟨h₁, h₁m, h₁l⟩ | ⟨hdu, h₁, h₁m, h₁l⟩
      · exact regrowVia_label_eq (Iso.refl M₀) (fun _ ↦ rfl) _ hf rfl h₁m h₁l
          (slot_mem_chain_v haw hc hgen hjb hjb rfl hbw hab'' hndb hS
            fun _ _ _ ↦ .inl rfl) hh hkh
      · have hkk : (⟨regrowNewEdge _ hw, Quotient.mk _ k⟩ : Σ s : E((T.contract {t.val}).regrow w
            {aE.val}), Quotient ((regrowDatum (slotRegrowSetoids (fun _ ↦ ()) (fun _ ↦ ())
              (fun _ ↦ ()) haw hc)).edgeRel s)) = ⟨regrowNewEdge _ hw, Quotient.mk _ ja⟩ :=
          congrArg (Sigma.mk _) (Quotient.sound ((slot_rt_iff haw hc hjb).mpr ⟨hja, rfl⟩))
        rw [hkk] at hkh
        exact regrowVia_label_eq (Iso.refl M₀) (fun _ ↦ rfl) _ hf rfl h₁m h₁l
          (slot_mem_chain_u haw hc hgen hja hja rfl hnda (fun k hk _ ↦ hdu k hk)
            fun _ _ _ ↦ .inl rfl) hh hkh)
  refine ⟨N, f, x, P, hIn, hVia, hx, hside, hP, ?_⟩
  rw [hD, hCA]
  rfl

/-- DV19, §6.7, Case {w2-r1} (E), the member with `Ã = A₀` whole above `u` (side `{α}`) and the
cells above `v` the classes of `∼β` in `A₀`: each non-dangling class `[β, k]` gives one new edge
`[t₁, k]` on its chain. With `K` a set of representatives of the non-dangling classes, the
picture is `{(|[β, k]|, lab k) : k ∈ K}`. -/
theorem exists_vsplit_member (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {aE bE : E(T.contract {t.val})} (hab : aE ≠ bE)
    (hI : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔ e = aE ∨ e = bE)
    (hdeg : (T.contract {t.val}).degree w = 2)
    (hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₀.toDTMorphism.IsChangeMinimalAt y)
    (hch₀ : M₀.toDTMorphism.change ⟨w, hw⟩ = 2) (hdng₀ : M₀.toDTMorphism.DanglingNoGlue)
    (hrout : ∀ i ∉ wClass M₀ hw i₀,
      M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ ≤ 1)
    (hu3 : 3 ≤ (Quotient.mk (M₀.edgeRel bE) '' wClass M₀ hw i₀).ncard +
      (Quotient.mk (M₀.edgeRel aE) '' wClass M₀ hw i₀).ncard)
    (hv1 : ∃ i ∉ wClass M₀ hw i₀,
      1 ≤ M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩)
    (hnd : ¬ M₀.graph.IsDanglingVertex ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    {ja : Fin d} (hja : ja ∈ wClass M₀ hw i₀)
    (hnda : ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ ja⟩)
    (K : Finset (Fin d)) (hKA : ∀ k ∈ K, k ∈ wClass M₀ hw i₀)
    (hKnd : ∀ k ∈ K, ¬ M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ k⟩)
    (hKcov : ∀ k ∈ wClass M₀ hw i₀, ¬ M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ k⟩ →
      ∃ k' ∈ K, M₀.edgeRel bE k k')
    (hKinj : ∀ k ∈ K, ∀ k' ∈ K, M₀.edgeRel bE k k' → k = k') (hK2 : K.card ≤ 2)
    (lab : Fin d → Fin m)
    (hlab : ∀ k ∈ K, ∃ h₁ : E(combinatorialType M.graph),
      (⟨ofContractEdge bE, Quotient.mk _ k⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val ∧
        L.source h₁ = lab k) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
      (P : LocalPicture M₀ ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {aE} ∧
        N.HasPictureVia f ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ P ∧
        P.edgeData = K.val.map fun k ↦ ({j | M₀.edgeRel bE k j}.ncard, lab k) := by
  classical
  have hi₀ : i₀ ∈ wClass M₀ hw i₀ := (M₀.vertexRel _).refl i₀
  have hvn : none ∈ V((T.contract {t.val}).regrow w {aE.val}) := by
    rw [vertexSet_regrow]; exact Set.mem_insert _ _
  have haw : (T.contract {t.val}).Inc aE.val w := (hI aE).mpr (.inl rfl)
  have hbw : (T.contract {t.val}).Inc bE.val w := (hI bE).mpr (.inr rfl)
  have hab'' : bE ≠ aE := Ne.symm hab
  set gB : Fin d → Quotient (M₀.edgeRel bE) := Quotient.mk (M₀.edgeRel bE) with hgB
  have hgB_iff : ∀ i k, gB i = gB k ↔ M₀.edgeRel bE i k := fun i k ↦ Quotient.eq
  have hBA : ∀ {i k}, i ∈ wClass M₀ hw i₀ → M₀.edgeRel bE i k → k ∈ wClass M₀ hw i₀ :=
    fun hi hik ↦ (mem_wClass_iff_of_rel (M₀.refinement ⟨w, hw⟩ bE hbw hik)).mp hi
  -- the cell above `v` of `i` is the class `[β, i]`
  have hCv : ∀ i ∈ wClass M₀ hw i₀, {j | j ∈ wClass M₀ hw i₀ ∧ gB i = gB j} =
      {j | M₀.edgeRel bE i j} := fun i hi ↦ Set.ext fun j ↦
    ⟨fun hj ↦ (hgB_iff i j).mp hj.2, fun hj ↦ ⟨hBA hi hj, (hgB_iff i j).mpr hj⟩⟩
  have hone : ∀ (X : Type) (x : X) (C : Set (Fin d)), C.Nonempty →
      ((fun _ ↦ x) '' C).ncard = 1 := fun X x C hC ↦ by
    rw [Set.Nonempty.image_const hC, Set.ncard_singleton]
  have hcl1 : ∀ i, (gB '' {j | M₀.edgeRel bE i j}).ncard = 1 := fun i ↦ by
    rw [Set.ncard_eq_one]
    refine ⟨gB i, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨i, (M₀.edgeRel bE).refl i, rfl⟩, ?_⟩⟩
    rintro _ ⟨j, hj, rfl⟩
    exact ((hgB_iff i j).mpr hj).symm
  have hc : SlotConditions M₀ hw aE i₀ (fun _ ↦ ()) gB gB :=
    { tu := fun _ _ _ _ _ ↦ rfl
      tv := fun _ _ _ _ h' ↦ h'
      conn := fun i hi j hj ↦ Relation.EqvGen.rel i j ⟨hi, hj, Or.inl rfl⟩
      au := fun _ _ _ _ _ ↦ rfl
      bv := fun e he hne i _ j _ hij ↦ by
        rcases (hI e).mp he with rfl | rfl
        · exact absurd rfl hne
        · exact (hgB_iff i j).mpr hij
      rhv := fun i hi ↦ by
        rw [finsum_inc_ne_of_two hI hab, hdeg, hCv i hi, hcl1 i]
        push_cast
        omega }
  have hcount : (gB '' wClass M₀ hw i₀).ncard + 1 =
      ((fun _ ↦ ()) '' wClass M₀ hw i₀).ncard + (gB '' wClass M₀ hw i₀).ncard := by
    rw [hone Unit () (wClass M₀ hw i₀) ⟨i₀, hi₀⟩]
    omega
  have hgen := genus_slot haw hc hcount
  have hCu : {j | j ∈ wClass M₀ hw i₀ ∧ () = ()} = wClass M₀ hw i₀ := by ext; simp
  have hcm : (regrowDatum (slotRegrowSetoids (fun _ ↦ ()) gB gB haw
      hc)).toDTMorphism.IsChangeMinimal := by
    have hab' : aE.val ≠ bE.val := fun h' ↦ hab (Subtype.ext h')
    have hinc2 : (T.contract {t.val}).incidenceSet w = {aE.val, bE.val} := by
      ext e
      constructor
      · intro he
        rcases (hI ⟨e, he.edge_mem⟩).mp he with h' | h'
        · exact .inl (congrArg Subtype.val h')
        · exact .inr (congrArg Subtype.val h')
      · rintro (rfl | rfl)
        · exact haw
        · exact hbw
    refine isChangeMinimal_regrowDatum_of_le _ hcm₀ hgen (cu := 1) (cv := 1) (by rw [hch₀]; rfl)
      ?_ ?_ ?_ ?_
    · rw [degree_regrow_some_self hw, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr haw),
        Set.ncard_singleton]
      norm_num
    · have hd : (T.contract {t.val}).incidenceSet w \ {aE.val} = {bE.val} := by
        rw [hinc2]
        ext e
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, h'⟩
          · exact absurd rfl h'
          · rfl
        · rintro rfl
          exact ⟨.inr rfl, fun h' ↦ hab' h'.symm⟩
      rw [degree_regrow_none hw, hd, Set.ncard_singleton]
      norm_num
    · have h1 := r_slot_u haw hc hi₀
      have h2 : _ ≤ (regrowDatum (slotRegrowSetoids (fun _ ↦ ()) gB gB haw
          hc)).toDTMorphism.change ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ :=
        (regrowDatum (slotRegrowSetoids (fun _ ↦ ()) gB gB haw hc)).toDTMorphism.r_le_change
          ⟨⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ i₀⟩, mem_vertexSet_graph _ _⟩
      rw [hCu] at h1
      omega
    · obtain ⟨i, hi, hri⟩ := hv1
      have h1 := r_slot_v_of_not_mem haw hc hi
      have h2 : _ ≤ (regrowDatum (slotRegrowSetoids (fun _ ↦ ()) gB gB haw
          hc)).toDTMorphism.change ⟨none, hvn⟩ :=
        (regrowDatum (slotRegrowSetoids (fun _ ↦ ()) gB gB haw hc)).toDTMorphism.r_le_change
          ⟨⟨⟨none, hvn⟩, Quotient.mk _ i⟩, mem_vertexSet_graph _ _⟩
      omega
  -- the new edges: live when `[β, i]` is non-dangling, dangling otherwise
  have hS : ∀ i ∈ wClass M₀ hw i₀, ∀ k ∈ wClass M₀ hw i₀, gB i = gB k →
      ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w → e ≠ aE →
        (e = bE ∧ M₀.edgeRel bE i k) ∨ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ := by
    intro i _ k _ hik e he hne
    rcases (hI e).mp he with rfl | rfl
    · exact absurd rfl hne
    · exact .inl ⟨rfl, (hgB_iff i k).mp hik⟩
  have hlive : ∀ i ∈ wClass M₀ hw i₀, ¬ M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ i⟩ →
      SlotLiveT M₀ hw aE i₀ (fun _ ↦ ()) gB gB i := fun i hi hndi ↦
    .inr ⟨i, hi, rfl, bE, hbw, hab'', hndi, hS i hi, fun _ _ h' ↦ .inl h'⟩
  have hdang : ∀ i ∈ wClass M₀ hw i₀, M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ i⟩ →
      SlotDanglingT M₀ hw aE i₀ (fun _ ↦ ()) gB gB i := by
    intro i _ hdi
    refine .inr fun k _ hik ↦ ⟨hik, fun e he hne ↦ ?_⟩
    rcases (hI e).mp he with rfl | rfl
    · exact absurd rfl hne
    · rw [show (Quotient.mk (M₀.edgeRel e) k : Quotient (M₀.edgeRel e)) = Quotient.mk _ i from
        hik.symm]
      exact hdi
  have hsize : ∀ i, M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ i⟩ →
      {j | M₀.edgeRel bE i j}.ncard = 1 := fun i hdi ↦ by
    by_contra hne
    have h2 : 2 ≤ {j | M₀.edgeRel bE i j}.ncard := by
      have : 1 ≤ {j | M₀.edgeRel bE i j}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, (M₀.edgeRel bE).refl i⟩
      omega
    exact not_isDanglingEdge_of_two_le hdng₀ bE i h2 hdi
  obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD, -⟩ := exists_slot_member_pic (i₀ := i₀) L hM h
    hg hH (Iso.refl M₀) (fun _ ↦ rfl) ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ rfl
    hnd haw hc hrout hcount hcm (fun _ _ _ ↦ ⟨ja, hja, rfl, hnda⟩)
    (fun i hi h2 ↦ by
      rw [hCv i hi] at h2
      exact ⟨i, hi, rfl, bE, hbw, hab'', not_isDanglingEdge_of_two_le hdng₀ bE i h2⟩)
    (fun i hi ↦ by
      by_cases hdi : M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ i⟩
      · exact .inr ⟨hdang i hi hdi, by rw [hCv i hi]; exact hsize i hdi⟩
      · exact .inl (hlive i hi hdi))
    K hKA (fun k hk ↦ hlive k (hKA k hk) (hKnd k hk))
    (fun k hk hl ↦ by
      have hndk : ¬ M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ k⟩ := fun hdk ↦
        ((SlotLiveT.spec haw hc hgen hk hl).1) ((hdang k hk hdk).isDanglingEdge haw hc hgen hk)
      obtain ⟨k', hk', hkk'⟩ := hKcov k hk hndk
      exact ⟨k', hk', (hgB_iff k k').mpr hkk'⟩)
    (fun k hk k' hk' h' ↦ hKinj k hk k' hk' ((hgB_iff k k').mp h')) hK2 lab
    (fun k hk L' hf hh hkh ↦ by
      obtain ⟨h₁, h₁m, h₁l⟩ := hlab k hk
      exact regrowVia_label_eq (Iso.refl M₀) (fun _ ↦ rfl) _ hf rfl h₁m h₁l
        (slot_mem_chain_v haw hc hgen (hKA k hk) (hKA k hk) rfl hbw hab'' (hKnd k hk)
          (hS k (hKA k hk)) fun _ _ h' ↦ .inl h') hh hkh)
  refine ⟨N, f, x, P, hIn, hVia, hx, hside, hP, ?_⟩
  rw [hD]
  refine Multiset.map_congr rfl fun k hk ↦ ?_
  rw [hCv k (hKA k hk)]

/-- DV19, §6.7, Case {w2-r2} (E), the members with `A₀` whole above `v` and split above `u` by a
labelling `g` coarser than `∼α` (Base II.1.P and II.2.P of {w2-r2-nd3-P}, Base II of
{w2-r2-nd2-P}). Each class of `g` is a cell above `u` and a new edge `[t₁, C]`: it lies on the chain
of the unique non-dangling class `[α, j]` of `C` (the cell `C` is divalent in the core), or on the
chain of `[β, j_β]` (the cell `A₀` above `v` is divalent in the core), or it is dangling with
`|C| = 1`. With `K` a set of representatives of the non-dangling new edges, the picture is
`{(|C_k|, lab k) : k ∈ K}`. -/
theorem exists_usplit_member {X : Type} [DecidableEq X] (L : M.Labelling m m) (hM : M.IsFD g)
    (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {aE bE : E(T.contract {t.val})} (hab : aE ≠ bE)
    (hI : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔ e = aE ∨ e = bE)
    (hdeg : (T.contract {t.val}).degree w = 2)
    (hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₀.toDTMorphism.IsChangeMinimalAt y)
    (hch₀ : M₀.toDTMorphism.change ⟨w, hw⟩ = 2)
    (hrout : ∀ i ∉ wClass M₀ hw i₀,
      M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ ≤ 1)
    (hnd : ¬ M₀.graph.IsDanglingVertex ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (gl : Fin d → X)
    (hga : ∀ i ∈ wClass M₀ hw i₀, ∀ j, M₀.edgeRel aE i j → gl i = gl j)
    (hv3 : 3 ≤ (gl '' wClass M₀ hw i₀).ncard +
      (Quotient.mk (M₀.edgeRel bE) '' wClass M₀ hw i₀).ncard)
    (hu2 : ∃ i ∈ wClass M₀ hw i₀,
      2 ≤ (Quotient.mk (M₀.edgeRel aE) '' {j | j ∈ wClass M₀ hw i₀ ∧ gl i = gl j}).ncard)
    (hAu : ∀ i ∈ wClass M₀ hw i₀, 2 ≤ {j | j ∈ wClass M₀ hw i₀ ∧ gl i = gl j}.ncard →
      ∃ j ∈ wClass M₀ hw i₀, gl i = gl j ∧ ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩)
    {jb : Fin d} (hjb : jb ∈ wClass M₀ hw i₀)
    (hndb : ¬ M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ jb⟩)
    (hcell : ∀ i ∈ wClass M₀ hw i₀,
      (∃ j ∈ wClass M₀ hw i₀, gl i = gl j ∧ ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩ ∧
        ∀ k ∈ wClass M₀ hw i₀, gl i = gl k →
          M₀.edgeRel aE j k ∨ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k⟩) ∨
      ((∀ k ∈ wClass M₀ hw i₀, M₀.edgeRel bE jb k ∨
          M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ k⟩) ∧
        ∀ k ∈ wClass M₀ hw i₀, gl i = gl k ∨ ∀ k' ∈ wClass M₀ hw i₀, gl k = gl k' →
          M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k'⟩) ∨
      ((∀ k ∈ wClass M₀ hw i₀, gl i = gl k → M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k⟩) ∧
        {j | j ∈ wClass M₀ hw i₀ ∧ gl i = gl j}.ncard = 1))
    (K : Finset (Fin d)) (hKA : ∀ k ∈ K, k ∈ wClass M₀ hw i₀)
    (hKcov : ∀ k ∈ wClass M₀ hw i₀, ¬ (∀ k' ∈ wClass M₀ hw i₀, gl k = gl k' →
      M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k'⟩) → ∃ k' ∈ K, gl k = gl k')
    (hKinj : ∀ k ∈ K, ∀ k' ∈ K, gl k = gl k' → k = k') (hK2 : K.card ≤ 2)
    (lab : Fin d → Fin m)
    (hlab : ∀ k ∈ K,
      (∃ j ∈ wClass M₀ hw i₀, gl k = gl j ∧ ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩ ∧
        (∀ k' ∈ wClass M₀ hw i₀, gl k = gl k' →
          M₀.edgeRel aE j k' ∨ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k'⟩) ∧
        ∃ h₁ : E(combinatorialType M.graph),
          (⟨ofContractEdge aE, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val ∧
            L.source h₁ = lab k) ∨
      ((∀ k' ∈ wClass M₀ hw i₀, M₀.edgeRel bE jb k' ∨
          M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ k'⟩) ∧
        (∀ k' ∈ wClass M₀ hw i₀, gl k = gl k' ∨ ∀ k'' ∈ wClass M₀ hw i₀, gl k' = gl k'' →
          M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k''⟩) ∧
        ∃ h₁ : E(combinatorialType M.graph),
          (⟨ofContractEdge bE, Quotient.mk _ jb⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val ∧
            L.source h₁ = lab k)) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
      (P : LocalPicture M₀ ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {aE} ∧
        N.HasPictureVia f ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ P ∧
        P.edgeData = K.val.map (fun k ↦ ({j | j ∈ wClass M₀ hw i₀ ∧ gl k = gl j}.ncard, lab k)) ∧
        ∀ (ε : M₀.graph.ndEdges (⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ :
            Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))) (j : Fin d),
          ε.val.val = ⟨aE, Quotient.mk _ j⟩ → j ∈ wClass M₀ hw i₀ →
          P.edgesAt (P.attach ε) = (K.filter fun k ↦ gl k = gl j).val.map
            fun k ↦ ({j' | j' ∈ wClass M₀ hw i₀ ∧ gl k = gl j'}.ncard, lab k) := by
  classical
  have hi₀ : i₀ ∈ wClass M₀ hw i₀ := (M₀.vertexRel _).refl i₀
  have hvn : none ∈ V((T.contract {t.val}).regrow w {aE.val}) := by
    rw [vertexSet_regrow]; exact Set.mem_insert _ _
  have haw : (T.contract {t.val}).Inc aE.val w := (hI aE).mpr (.inl rfl)
  have hbw : (T.contract {t.val}).Inc bE.val w := (hI bE).mpr (.inr rfl)
  have hab'' : bE ≠ aE := Ne.symm hab
  have hone : ∀ (Y : Type) (y : Y) (C : Set (Fin d)), C.Nonempty →
      ((fun _ ↦ y) '' C).ncard = 1 := fun Y y C hC ↦ by
    rw [Set.Nonempty.image_const hC, Set.ncard_singleton]
  have hCv : {j | j ∈ wClass M₀ hw i₀ ∧ () = ()} = wClass M₀ hw i₀ := by ext; simp
  have hc : SlotConditions M₀ hw aE i₀ gl (fun _ ↦ ()) gl :=
    { tu := fun _ _ _ _ h' ↦ h'
      tv := fun _ _ _ _ _ ↦ rfl
      conn := fun i hi j hj ↦ Relation.EqvGen.rel i j ⟨hi, hj, Or.inr rfl⟩
      au := fun i hi j _ hij ↦ hga i hi j hij
      bv := fun _ _ _ _ _ _ _ _ ↦ rfl
      rhv := fun i hi ↦ by
        rw [finsum_inc_ne_of_two hI hab, hdeg, hCv]
        push_cast
        omega }
  have hcount : (gl '' wClass M₀ hw i₀).ncard + 1 =
      (gl '' wClass M₀ hw i₀).ncard + ((fun _ ↦ ()) '' wClass M₀ hw i₀).ncard := by
    rw [hone Unit () (wClass M₀ hw i₀) ⟨i₀, hi₀⟩]
  have hgen := genus_slot haw hc hcount
  have hcm : (regrowDatum (slotRegrowSetoids gl (fun _ ↦ ()) gl haw
      hc)).toDTMorphism.IsChangeMinimal := by
    have hab' : aE.val ≠ bE.val := fun h' ↦ hab (Subtype.ext h')
    have hinc2 : (T.contract {t.val}).incidenceSet w = {aE.val, bE.val} := by
      ext e
      constructor
      · intro he
        rcases (hI ⟨e, he.edge_mem⟩).mp he with h' | h'
        · exact .inl (congrArg Subtype.val h')
        · exact .inr (congrArg Subtype.val h')
      · rintro (rfl | rfl)
        · exact haw
        · exact hbw
    refine isChangeMinimal_regrowDatum_of_le _ hcm₀ hgen (cu := 1) (cv := 1) (by rw [hch₀]; rfl)
      ?_ ?_ ?_ ?_
    · rw [degree_regrow_some_self hw, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr haw),
        Set.ncard_singleton]
      norm_num
    · have hd : (T.contract {t.val}).incidenceSet w \ {aE.val} = {bE.val} := by
        rw [hinc2]
        ext e
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, h'⟩
          · exact absurd rfl h'
          · rfl
        · rintro rfl
          exact ⟨.inr rfl, fun h' ↦ hab' h'.symm⟩
      rw [degree_regrow_none hw, hd, Set.ncard_singleton]
      norm_num
    · obtain ⟨i, hi, hi2⟩ := hu2
      have h1 := r_slot_u haw hc hi
      have h2 : _ ≤ (regrowDatum (slotRegrowSetoids gl (fun _ ↦ ()) gl haw
          hc)).toDTMorphism.change ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ :=
        (regrowDatum (slotRegrowSetoids gl (fun _ ↦ ()) gl haw hc)).toDTMorphism.r_le_change
          ⟨⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ i⟩, mem_vertexSet_graph _ _⟩
      have h3 : 1 ≤ (gl '' {j | j ∈ wClass M₀ hw i₀ ∧ gl i = gl j}).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, i, ⟨hi, rfl⟩, rfl⟩
      omega
    · have h1 := r_slot_v haw hc hi₀
      have h2 : _ ≤ (regrowDatum (slotRegrowSetoids gl (fun _ ↦ ()) gl haw
          hc)).toDTMorphism.change ⟨none, hvn⟩ :=
        (regrowDatum (slotRegrowSetoids gl (fun _ ↦ ()) gl haw hc)).toDTMorphism.r_le_change
          ⟨⟨⟨none, hvn⟩, Quotient.mk _ i₀⟩, mem_vertexSet_graph _ _⟩
      rw [hCv, finsum_inc_ne_of_two hI hab, hdeg] at h1
      push_cast at h1
      omega
  -- the cells
  have hdead : ∀ i ∈ wClass M₀ hw i₀, (∀ k ∈ wClass M₀ hw i₀, gl i = gl k →
      M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k⟩) → SlotDanglingT M₀ hw aE i₀ gl
        (fun _ ↦ ()) gl i := fun i _ hd ↦ .inl fun k hk hik ↦ ⟨hik, hd k hk hik⟩
  have hSv : ∀ i ∈ wClass M₀ hw i₀, (∀ k ∈ wClass M₀ hw i₀, M₀.edgeRel bE jb k ∨
      M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ k⟩) → ∀ k ∈ wClass M₀ hw i₀, () = () →
      ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w → e ≠ aE →
        (e = bE ∧ M₀.edgeRel bE jb k) ∨ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ := by
    intro i _ hdv k hk _ e he hne
    rcases (hI e).mp he with rfl | rfl
    · exact absurd rfl hne
    · rcases hdv k hk with h' | h'
      · exact .inl ⟨rfl, h'⟩
      · exact .inr h'
  have htv : ∀ i ∈ wClass M₀ hw i₀, (∀ k ∈ wClass M₀ hw i₀, gl i = gl k ∨
      ∀ k' ∈ wClass M₀ hw i₀, gl k = gl k' → M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k'⟩) →
      ∀ k ∈ wClass M₀ hw i₀, () = () → gl i = gl k ∨
        SlotDanglingT M₀ hw aE i₀ gl (fun _ ↦ ()) gl k := fun i _ hrest k hk _ ↦
    (hrest k hk).imp id fun hd ↦ hdead k hk hd
  have hcellT : ∀ i ∈ wClass M₀ hw i₀, SlotLiveT M₀ hw aE i₀ gl (fun _ ↦ ()) gl i ∨
      (SlotDanglingT M₀ hw aE i₀ gl (fun _ ↦ ()) gl i ∧
        {j | j ∈ wClass M₀ hw i₀ ∧ gl i = gl j}.ncard = 1) := by
    intro i hi
    rcases hcell i hi with ⟨j, hjA, hj, hndj, hS⟩ | ⟨hdv, hrest⟩ | ⟨hd, h1⟩
    · exact .inl (.inl ⟨j, hjA, hj, hndj, hS, fun _ _ h' ↦ .inl h'⟩)
    · exact .inl (.inr ⟨jb, hjb, rfl, bE, hbw, hab'', hndb, hSv i hi hdv, htv i hi hrest⟩)
    · exact .inr ⟨hdead i hi hd, h1⟩
  have hKlive : ∀ k ∈ K, SlotLiveT M₀ hw aE i₀ gl (fun _ ↦ ()) gl k := by
    intro k hk
    rcases hlab k hk with ⟨j, hjA, hj, hndj, hS, -⟩ | ⟨hdv, hrest, -⟩
    · exact .inl ⟨j, hjA, hj, hndj, hS, fun _ _ h' ↦ .inl h'⟩
    · exact .inr ⟨jb, hjb, rfl, bE, hbw, hab'', hndb, hSv k (hKA k hk) hdv,
        htv k (hKA k hk) hrest⟩
  obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD, hE⟩ := exists_slot_member_pic (i₀ := i₀) L hM h
    hg hH (Iso.refl M₀) (fun _ ↦ rfl) ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ rfl
    hnd haw hc hrout hcount hcm
    hAu
    (fun _ _ _ ↦ ⟨jb, hjb, rfl, bE, hbw, hab'', hndb⟩) hcellT K hKA hKlive
    (fun k hk hl ↦ hKcov k hk fun hd ↦
      ((SlotLiveT.spec haw hc hgen hk hl).1) ((hdead k hk hd).isDanglingEdge haw hc hgen hk))
    hKinj hK2 lab
    (fun k hk L' hf hh hkh ↦ by
      rcases hlab k hk with ⟨j, hjA, hj, hndj, hS, h₁, h₁m, h₁l⟩ | ⟨hdv, hrest, h₁, h₁m, h₁l⟩
      · have hkk : (⟨regrowNewEdge _ hw, Quotient.mk _ k⟩ : Σ s : E((T.contract {t.val}).regrow w
            {aE.val}), Quotient ((regrowDatum (slotRegrowSetoids gl (fun _ ↦ ()) gl
              haw hc)).edgeRel s)) = ⟨regrowNewEdge _ hw, Quotient.mk _ j⟩ :=
          congrArg (Sigma.mk _) (Quotient.sound ((slot_rt_iff haw hc (hKA k hk)).mpr ⟨hjA, hj⟩))
        rw [hkk] at hkh
        have hj' : j ∈ wClass M₀ hw i₀ := hjA
        exact regrowVia_label_eq (Iso.refl M₀) (fun _ ↦ rfl) _ hf rfl h₁m h₁l
          (slot_mem_chain_u haw hc hgen hj' hj' rfl hndj (fun k' hk' hjk' ↦ hS k' hk'
            (hj.trans hjk')) fun _ _ h' ↦ .inl h') hh hkh
      · exact regrowVia_label_eq (Iso.refl M₀) (fun _ ↦ rfl) _ hf rfl h₁m h₁l
          (slot_mem_chain_v haw hc hgen (hKA k hk) hjb rfl hbw hab'' hndb
            (hSv k (hKA k hk) hdv) (htv k (hKA k hk) hrest)) hh hkh)
  refine ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD, fun ε j hε hj ↦ hE ε j ?_ hj⟩
  rw [hε]
  rfl

/-- DV19, §6.7, Case {w2-r2-nd3-M} (E), Base II.2.1.M (and II.2.2.M with `e₁`, `e₂` swapped), in a
copy `M₀' ≅ M₀` where the dangling sheet `x₄` above `β` lies in `E₁`: side `{α}`, cells `E₁`, `E₂`
above `u` and `E₃`, `{x₄}` above `v`, new edges `E₁ ∖ {x₄}` (on the chain of `e₁`), `E₂` (on the
chain of `e₂`) and the dangling `{x₄}`. The picture is `{(k₁ - 1, l₁), (k₂, l₂)}`. -/
theorem exists_mm_member (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {M₀' : GluingDatum (T.contract {t.val}) d} (φ : M₀.Iso M₀')
    (hφ : ∀ s, φ.tree.edgeEquiv s = s) (A₀ : V(M₀.graph))
    (hφA : φ.graphVertex A₀.val = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val)
    {aE bE : E(T.contract {t.val})} (hab : aE ≠ bE)
    (hI : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔ e = aE ∨ e = bE)
    (hdeg : (T.contract {t.val}).degree w = 2)
    (hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₀'.toDTMorphism.IsChangeMinimalAt y)
    (hch₀ : M₀'.toDTMorphism.change ⟨w, hw⟩ = 2) (hdng₀ : M₀'.toDTMorphism.DanglingNoGlue)
    (hrout : ∀ i ∉ wClass M₀' hw i₀,
      M₀'.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀'.mem_vertexSet_graph _⟩ ≤ 1)
    {j₁ j₂ j₃ x₄ z : Fin d} (hj₁ : j₁ ∈ wClass M₀' hw i₀) (hj₂ : j₂ ∈ wClass M₀' hw i₀)
    (hj₃ : j₃ ∈ wClass M₀' hw i₀) (hx₄ : x₄ ∈ wClass M₀' hw i₀) (hz : z ∈ wClass M₀' hw i₀)
    (hnd₁ : ¬ M₀'.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j₁⟩)
    (hnd₂ : ¬ M₀'.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j₂⟩)
    (hnd₃ : ¬ M₀'.graph.IsDanglingEdge ⟨bE, Quotient.mk _ j₃⟩)
    (hd₄ : M₀'.graph.IsDanglingEdge ⟨bE, Quotient.mk _ x₄⟩)
    (h12 : ¬ M₀'.edgeRel aE j₁ j₂)
    (hcovA : ∀ k ∈ wClass M₀' hw i₀, M₀'.edgeRel aE j₁ k ∨ M₀'.edgeRel aE j₂ k)
    (hcovB : ∀ k ∈ wClass M₀' hw i₀, M₀'.edgeRel bE j₃ k ∨ k = x₄)
    (hx₄₁ : M₀'.edgeRel aE j₁ x₄) (hz₁ : M₀'.edgeRel aE j₁ z) (hzx : z ≠ x₄)
    {j₁' j₂' : Fin d} (hp₁ : φ.edgePerm aE j₁' = j₁) (hp₂ : φ.edgePerm aE j₂' = j₂)
    {l₁ l₂ : Fin m} (hl₁ : ∃ h₁ : E(combinatorialType M.graph),
      (⟨ofContractEdge aE, Quotient.mk _ j₁'⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val ∧
        L.source h₁ = l₁)
    (hl₂ : ∃ h₁ : E(combinatorialType M.graph),
      (⟨ofContractEdge aE, Quotient.mk _ j₂'⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val ∧
        L.source h₁ = l₂) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {aE} ∧ N.HasPictureVia f A₀ P ∧
        P.edgeData = {({k | M₀'.edgeRel aE j₁ k}.ncard - 1, l₁),
          ({k | M₀'.edgeRel aE j₂ k}.ncard, l₂)} ∧
        ∀ (ε : M₀.graph.ndEdges A₀.val) (j : Fin d),
          φ.graphEdge ε.val.val = ⟨aE, Quotient.mk _ j⟩ → M₀'.edgeRel aE j₂ j →
          P.edgesAt (P.attach ε) = {({k | M₀'.edgeRel aE j₂ k}.ncard, l₂)} := by
  classical
  set A := wClass M₀' hw i₀ with hAdef
  have hvn : none ∈ V((T.contract {t.val}).regrow w {aE.val}) := by
    rw [vertexSet_regrow]; exact Set.mem_insert _ _
  have haw : (T.contract {t.val}).Inc aE.val w := (hI aE).mpr (.inl rfl)
  have hbw : (T.contract {t.val}).Inc bE.val w := (hI bE).mpr (.inr rfl)
  have hab'' : bE ≠ aE := Ne.symm hab
  -- the class of `x₄` above `β` is `{x₄}`
  have hx₄b : ∀ j, M₀'.edgeRel bE x₄ j ↔ j = x₄ := by
    have h1 : {j | M₀'.edgeRel bE x₄ j}.ncard ≤ 1 := by
      by_contra h2
      exact not_isDanglingEdge_of_two_le hdng₀ bE x₄ (by omega) hd₄
    intro j
    refine ⟨fun hj ↦ ?_, fun hj ↦ hj ▸ (M₀'.edgeRel _).refl x₄⟩
    exact (Set.ncard_le_one (Set.toFinite _)).mp h1 j hj x₄ ((M₀'.edgeRel _).refl x₄)
  have h2x : ¬ M₀'.edgeRel aE j₂ x₄ := fun h' ↦
    h12 ((M₀'.edgeRel _).trans hx₄₁ ((M₀'.edgeRel _).symm h'))
  have h2z : ¬ M₀'.edgeRel aE j₂ z := fun h' ↦
    h12 ((M₀'.edgeRel _).trans hz₁ ((M₀'.edgeRel _).symm h'))
  have hj₂x : j₂ ≠ x₄ := fun h' ↦ h2x (h' ▸ (M₀'.edgeRel _).refl j₂)
  have hj₃x : j₃ ≠ x₄ := fun h' ↦ hnd₃ (h' ▸ hd₄)
  set gU : Fin d → Bool := fun k ↦ decide (M₀'.edgeRel aE j₂ k) with hgU
  set gV : Fin d → Bool := fun k ↦ decide (k = x₄) with hgV
  set gT : Fin d → Bool × Bool := fun k ↦ (gU k, gV k) with hgT
  have hgU_iff : ∀ i k, gU i = gU k ↔ (M₀'.edgeRel aE j₂ i ↔ M₀'.edgeRel aE j₂ k) := by
    intro i k
    simp only [hgU, decide_eq_decide]
  have hgV_iff : ∀ i k, gV i = gV k ↔ (i = x₄ ↔ k = x₄) := by
    intro i k
    simp only [hgV, decide_eq_decide]
  have hgT_iff : ∀ i k, gT i = gT k ↔ gU i = gU k ∧ gV i = gV k := fun i k ↦ Prod.ext_iff
  have hc : SlotConditions M₀' hw aE i₀ gU gV gT :=
    { tu := fun i _ j _ h' ↦ ((hgT_iff i j).mp h').1
      tv := fun i _ j _ h' ↦ ((hgT_iff i j).mp h').2
      conn := fun i hi j hj ↦ by
        have hub : ∀ k ∈ A, Relation.EqvGen (fun a b ↦ a ∈ A ∧ b ∈ A ∧ (gU a = gU b ∨
            gV a = gV b)) k z := fun k hk ↦ by
          by_cases hk2 : M₀'.edgeRel aE j₂ k
          · refine .rel _ _ ⟨hk, hz, .inr ((hgV_iff k z).mpr ?_)⟩
            exact ⟨fun h' ↦ absurd (h' ▸ hk2) h2x, fun h' ↦ absurd h' hzx⟩
          · exact .rel _ _ ⟨hk, hz, .inl ((hgU_iff k z).mpr
              ⟨fun h' ↦ absurd h' hk2, fun h' ↦ absurd h' h2z⟩)⟩
        exact .trans _ _ _ (hub i hi) (.symm _ _ (hub j hj))
      au := fun i _ j _ hij ↦ (hgU_iff i j).mpr ⟨fun h' ↦ (M₀'.edgeRel _).trans h' hij,
        fun h' ↦ (M₀'.edgeRel _).trans h' ((M₀'.edgeRel _).symm hij)⟩
      bv := fun e he hne i _ j _ hij ↦ by
        rcases (hI e).mp he with rfl | rfl
        · exact absurd rfl hne
        · refine (hgV_iff i j).mpr ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
          · subst h'
            exact (hx₄b j).mp hij
          · subst h'
            exact (hx₄b i).mp ((M₀'.edgeRel _).symm hij)
      rhv := fun i hi ↦ by
        rw [finsum_inc_ne_of_two hI hab, hdeg]
        have h1 : 1 ≤ (gT '' {j | j ∈ wClass M₀' hw i₀ ∧ gV i = gV j}).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, i, ⟨hi, rfl⟩, rfl⟩
        have h2 : 1 ≤ (Quotient.mk (M₀'.edgeRel bE) ''
            {j | j ∈ wClass M₀' hw i₀ ∧ gV i = gV j}).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, i, ⟨hi, rfl⟩, rfl⟩
        push_cast
        omega }
  have hEA : ∀ {j k}, j ∈ A → M₀'.edgeRel aE j k → k ∈ A := fun hj hjk ↦
    (mem_wClass_iff_of_rel (M₀'.refinement ⟨w, hw⟩ aE haw hjk)).mp hj
  have hgU1 : ∀ k, gU j₁ = gU k ↔ ¬ M₀'.edgeRel aE j₂ k := fun k ↦
    (hgU_iff j₁ k).trans ⟨fun h' h'' ↦ h12 ((M₀'.edgeRel _).symm (h'.mpr h'')),
      fun h' ↦ ⟨fun h'' ↦ absurd ((M₀'.edgeRel _).symm h'') h12, fun h'' ↦ absurd h'' h'⟩⟩
  have hgU2 : ∀ k, gU j₂ = gU k ↔ M₀'.edgeRel aE j₂ k := fun k ↦
    (hgU_iff j₂ k).trans ⟨fun h' ↦ h'.mp ((M₀'.edgeRel _).refl j₂),
      fun h' ↦ ⟨fun _ ↦ h', fun _ ↦ (M₀'.edgeRel _).refl j₂⟩⟩
  have hgVx : ∀ k, gV x₄ = gV k ↔ k = x₄ := fun k ↦
    (hgV_iff x₄ k).trans ⟨fun h' ↦ h'.mp rfl, fun h' ↦ ⟨fun _ ↦ h', fun _ ↦ rfl⟩⟩
  have hgVz : ∀ k, gV z = gV k ↔ k ≠ x₄ := fun k ↦
    (hgV_iff z k).trans ⟨fun h' h'' ↦ hzx (h'.mpr h''), fun h' ↦ ⟨fun h'' ↦ absurd h'' hzx,
      fun h'' ↦ absurd h'' h'⟩⟩
  -- the three kinds of sheets of `A₀`
  have hkind : ∀ k ∈ A, k = x₄ ∨ (M₀'.edgeRel aE j₂ k ∧ k ≠ x₄) ∨
      (M₀'.edgeRel aE j₁ k ∧ ¬ M₀'.edgeRel aE j₂ k ∧ k ≠ x₄) := fun k hk ↦ by
    by_cases hkx : k = x₄
    · exact .inl hkx
    · by_cases hk2 : M₀'.edgeRel aE j₂ k
      · exact .inr (.inl ⟨hk2, hkx⟩)
      · exact .inr (.inr ⟨(hcovA k hk).resolve_right hk2, hk2, hkx⟩)
  have hT4 : ∀ k, gT x₄ = gT k ↔ k = x₄ := fun k ↦
    ⟨fun h' ↦ (hgVx k).mp ((hgT_iff x₄ k).mp h').2, fun h' ↦ h' ▸ rfl⟩
  have hT2 : ∀ k, gT j₂ = gT k ↔ M₀'.edgeRel aE j₂ k ∧ k ≠ x₄ := fun k ↦
    ⟨fun h' ↦ ⟨(hgU2 k).mp ((hgT_iff j₂ k).mp h').1, fun h'' ↦ hj₂x
      (((hgV_iff j₂ k).mp ((hgT_iff j₂ k).mp h').2).mpr h'')⟩,
      fun ⟨h1, h2⟩ ↦ (hgT_iff j₂ k).mpr ⟨(hgU2 k).mpr h1, (hgV_iff j₂ k).mpr
        ⟨fun h'' ↦ absurd h'' hj₂x, fun h'' ↦ absurd h'' h2⟩⟩⟩
  have hTz : ∀ k, gT z = gT k ↔ ¬ M₀'.edgeRel aE j₂ k ∧ k ≠ x₄ := fun k ↦
    ⟨fun h' ↦ ⟨fun h'' ↦ h2z (((hgU_iff z k).mp ((hgT_iff z k).mp h').1).mpr h''),
      (hgVz k).mp ((hgT_iff z k).mp h').2⟩,
      fun ⟨h1, h2⟩ ↦ (hgT_iff z k).mpr ⟨(hgU_iff z k).mpr ⟨fun h'' ↦ absurd h'' h2z,
        fun h'' ↦ absurd h'' h1⟩, (hgVz k).mpr h2⟩⟩
  have hone : ∀ (Y : Type) (y y' : Y), y ≠ y' → ∀ (f : Fin d → Y) (C : Set (Fin d)),
      ∀ a ∈ C, ∀ b ∈ C, f a = y → f b = y' → 2 ≤ (f '' C).ncard := by
    intro Y y y' hyy f C a ha b hb hfa hfb
    have hsub : ({y, y'} : Set Y) ⊆ f '' C := by
      rintro _ (rfl | rfl)
      exacts [⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩]
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair hyy] at this
  have hgUz : gU z = false := by simp [hgU, h2z]
  have hgU2t : gU j₂ = true := by simp [hgU]
  have hgVz' : gV z = false := by simp [hgV, hzx]
  have hgVx' : gV x₄ = true := by simp [hgV]
  have hcount : (gT '' A).ncard + 1 = (gU '' A).ncard + (gV '' A).ncard := by
    have hU : (gU '' A).ncard = 2 := by
      refine le_antisymm ?_ (hone Bool false true (by decide) gU A z hz j₂ hj₂ hgUz hgU2t)
      exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)
    have hV : (gV '' A).ncard = 2 := by
      refine le_antisymm ?_ (hone Bool false true (by decide) gV A z hz x₄ hx₄ hgVz' hgVx')
      exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)
    have hT : gT '' A = {(false, false), (true, false), (false, true)} := by
      ext p
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases hkind k hk with rfl | ⟨h1, h2⟩ | ⟨-, h1, h2⟩
        · exact .inr (.inr (by simp [hgT, hgU, hgV, h2x]))
        · exact .inr (.inl (by simp [hgT, hgU, hgV, h1, h2]))
        · exact .inl (by simp [hgT, hgU, hgV, h1, h2])
      · rintro (rfl | rfl | rfl)
        · exact ⟨z, hz, by simp [hgT, hgUz, hgVz']⟩
        · exact ⟨j₂, hj₂, by simp [hgT, hgU2t, hgV, hj₂x]⟩
        · exact ⟨x₄, hx₄, by simp [hgT, hgU, hgV, h2x]⟩
    rw [hU, hV, hT, Set.ncard_eq_three.mpr ⟨_, _, _, by decide, by decide, by decide, rfl⟩]
  have hgen := genus_slot haw hc hcount
  have hcm : (regrowDatum (slotRegrowSetoids gU gV gT haw hc)).toDTMorphism.IsChangeMinimal := by
    have hab' : aE.val ≠ bE.val := fun h' ↦ hab (Subtype.ext h')
    have hinc2 : (T.contract {t.val}).incidenceSet w = {aE.val, bE.val} := by
      ext e
      constructor
      · intro he
        rcases (hI ⟨e, he.edge_mem⟩).mp he with h' | h'
        · exact .inl (congrArg Subtype.val h')
        · exact .inr (congrArg Subtype.val h')
      · rintro (rfl | rfl)
        · exact haw
        · exact hbw
    refine isChangeMinimal_regrowDatum_of_le _ hcm₀ hgen (cu := 1) (cv := 1) (by rw [hch₀]; rfl)
      ?_ ?_ ?_ ?_
    · rw [degree_regrow_some_self hw, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr haw),
        Set.ncard_singleton]
      norm_num
    · have hd : (T.contract {t.val}).incidenceSet w \ {aE.val} = {bE.val} := by
        rw [hinc2]
        ext e
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, h'⟩
          · exact absurd rfl h'
          · rfl
        · rintro rfl
          exact ⟨.inr rfl, fun h' ↦ hab' h'.symm⟩
      rw [degree_regrow_none hw, hd, Set.ncard_singleton]
      norm_num
    · have h1 := r_slot_u haw hc hz
      have h2 : _ ≤ (regrowDatum (slotRegrowSetoids gU gV gT haw
          hc)).toDTMorphism.change ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ :=
        (regrowDatum (slotRegrowSetoids gU gV gT haw hc)).toDTMorphism.r_le_change
          ⟨⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ z⟩, mem_vertexSet_graph _ _⟩
      have h3 : 2 ≤ (gT '' {j | j ∈ wClass M₀' hw i₀ ∧ gU z = gU j}).ncard :=
        hone _ (false, false) (false, true) (by decide) gT _ z ⟨hz, rfl⟩ x₄
          ⟨hx₄, by simp [hgU, h2x, h2z]⟩ (by simp [hgT, hgUz, hgVz'])
          (by simp [hgT, hgU, hgV, h2x])
      have h4 : 1 ≤ (Quotient.mk (M₀'.edgeRel aE) ''
          {j | j ∈ wClass M₀' hw i₀ ∧ gU z = gU j}).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, z, ⟨hz, rfl⟩, rfl⟩
      omega
    · have h1 := r_slot_v haw hc hz
      have h2 : _ ≤ (regrowDatum (slotRegrowSetoids gU gV gT haw
          hc)).toDTMorphism.change ⟨none, hvn⟩ :=
        (regrowDatum (slotRegrowSetoids gU gV gT haw hc)).toDTMorphism.r_le_change
          ⟨⟨⟨none, hvn⟩, Quotient.mk _ z⟩, mem_vertexSet_graph _ _⟩
      rw [finsum_inc_ne_of_two hI hab, hdeg] at h1
      have h3 : 2 ≤ (gT '' {j | j ∈ wClass M₀' hw i₀ ∧ gV z = gV j}).ncard :=
        hone _ (false, false) (true, false) (by decide) gT _ z ⟨hz, rfl⟩ j₂
          ⟨hj₂, by simp [hgV, hj₂x, hzx]⟩ (by simp [hgT, hgUz, hgVz'])
          (by simp [hgT, hgU2t, hgV, hj₂x])
      have h4 : 1 ≤ (Quotient.mk (M₀'.edgeRel bE) ''
          {j | j ∈ wClass M₀' hw i₀ ∧ gV z = gV j}).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, z, ⟨hz, rfl⟩, rfl⟩
      push_cast at h1
      omega
  -- the new edges
  have hdead : SlotDanglingT M₀' hw aE i₀ gU gV gT x₄ :=
    .inr fun k _ hk ↦ ⟨(hT4 k).mpr ((hgVx k).mp hk), fun e he hne ↦ by
      rcases (hI e).mp he with rfl | rfl
      · exact absurd rfl hne
      · rw [(hgVx k).mp hk]; exact hd₄⟩
  have hlive : ∀ i ∈ A, i ≠ x₄ → SlotLiveT M₀' hw aE i₀ gU gV gT i := by
    intro i hi hix
    by_cases hi2 : M₀'.edgeRel aE j₂ i
    · refine .inl ⟨j₂, hj₂, ((hgU2 i).mpr hi2).symm, hnd₂, fun k _ hik ↦ .inl ((hgU2 k).mp
        (((hgU2 i).mpr hi2).trans hik)), fun k _ hik ↦ .inl ?_⟩
      have hk2 := (hgU2 k).mp (((hgU2 i).mpr hi2).trans hik)
      have hkx : k ≠ x₄ := fun h' ↦ h2x (h' ▸ hk2)
      exact ((hT2 i).mpr ⟨hi2, hix⟩).symm.trans ((hT2 k).mpr ⟨hk2, hkx⟩)
    · refine .inl ⟨j₁, hj₁, ((hgU1 i).mpr hi2).symm, hnd₁, fun k hk hik ↦ .inl ?_,
        fun k hk hik ↦ ?_⟩
      · exact (hcovA k hk).resolve_right ((hgU1 k).mp (((hgU1 i).mpr hi2).trans hik))
      · by_cases hkx : k = x₄
        · exact .inr (hkx ▸ hdead)
        · exact .inl (((hTz i).mpr ⟨hi2, hix⟩).symm.trans ((hTz k).mpr
            ⟨(hgU1 k).mp (((hgU1 i).mpr hi2).trans hik), hkx⟩))
  have hcl4 : {j | j ∈ A ∧ gT x₄ = gT j} = {x₄} :=
    Set.ext fun k ↦ ⟨fun hk ↦ (hT4 k).mp hk.2, fun hk ↦ ⟨hk ▸ hx₄, (hT4 k).mpr hk⟩⟩
  have hS : ∀ i ∈ A, ∀ jw ∈ A, gU i = gU jw → (jw = j₁ ∨ jw = j₂) →
      ∀ k ∈ A, gU i = gU k → M₀'.edgeRel aE jw k ∨ M₀'.graph.IsDanglingEdge
        ⟨aE, Quotient.mk _ k⟩ := by
    intro i _ jw _ hij hjw k hk hik
    rcases hjw with rfl | rfl
    · exact .inl ((hcovA k hk).resolve_right ((hgU1 k).mp (hij.symm.trans hik)))
    · exact .inl ((hgU2 k).mp (hij.symm.trans hik))
  have ht : ∀ i ∈ A, i ≠ x₄ → ∀ k ∈ A, gU i = gU k → gT i = gT k ∨
      SlotDanglingT M₀' hw aE i₀ gU gV gT k := by
    intro i hi hix k hk hik
    by_cases hkx : k = x₄
    · exact .inr (hkx ▸ hdead)
    · exact .inl ((hgT_iff i k).mpr ⟨hik, (hgV_iff i k).mpr ⟨fun h' ↦ absurd h' hix,
        fun h' ↦ absurd h' hkx⟩⟩)
  let lab : Fin d → Fin m := fun k ↦ if k = z then l₁ else l₂
  have hzj₂ : z ≠ j₂ := fun h' ↦ h2z (h' ▸ (M₀'.edgeRel aE).refl j₂)
  obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD, hE⟩ := exists_slot_member_pic (i₀ := i₀) L hM h
    hg hH φ hφ A₀ hφA hnd haw hc hrout hcount hcm
    (fun i hi _ ↦ by
      by_cases hi2 : M₀'.edgeRel aE j₂ i
      · exact ⟨j₂, hj₂, ((hgU2 i).mpr hi2).symm, hnd₂⟩
      · exact ⟨j₁, hj₁, ((hgU1 i).mpr hi2).symm, hnd₁⟩)
    (fun i hi h2 ↦ by
      by_cases hix : i = x₄
      · subst hix
        have : {j | j ∈ wClass M₀' hw i₀ ∧ gV i = gV j} = {i} :=
          Set.ext fun k ↦ ⟨fun hk ↦ (hgVx k).mp hk.2, fun hk ↦ ⟨hk ▸ hx₄, (hgVx k).mpr hk⟩⟩
        rw [this, Set.ncard_singleton] at h2
        omega
      · exact ⟨j₃, hj₃, (hgV_iff i j₃).mpr ⟨fun h' ↦ absurd h' hix, fun h' ↦ absurd h' hj₃x⟩,
          bE, hbw, hab'', hnd₃⟩)
    (fun i hi ↦ by
      by_cases hix : i = x₄
      · subst hix
        exact .inr ⟨hdead, by rw [hcl4, Set.ncard_singleton]⟩
      · exact .inl (hlive i hi hix))
    {z, j₂}
    (fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      exacts [hz, hj₂])
    (fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      exacts [hlive k hz hzx, hlive k hj₂ hj₂x])
    (fun k hk hl ↦ by
      have hkx : k ≠ x₄ := fun h' ↦ (SlotLiveT.spec haw hc hgen hk hl).1
        (h' ▸ hdead.isDanglingEdge haw hc hgen hx₄)
      by_cases hk2 : M₀'.edgeRel aE j₂ k
      · exact ⟨j₂, by simp, ((hT2 k).mpr ⟨hk2, hkx⟩).symm⟩
      · exact ⟨z, by simp, ((hTz k).mpr ⟨hk2, hkx⟩).symm⟩)
    (fun k hk k' hk' hkk' ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk hk'
      rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
      · rfl
      · exact absurd ((hTz k').mp hkk').1 (not_not.mpr ((M₀'.edgeRel aE).refl k'))
      · exact absurd ((hTz k).mp hkk'.symm).1 (not_not.mpr ((M₀'.edgeRel aE).refl k))
      · rfl)
    Finset.card_le_two lab
    (fun k hk L' hf hh hkh ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · obtain ⟨h₁, h₁m, h₁l⟩ := hl₁
        exact regrowVia_label_eq φ hφ _ hf hp₁ h₁m (by simp [lab, h₁l])
          (slot_mem_chain_u haw hc hgen hz hj₁ ((hgU1 k).mpr h2z).symm hnd₁
            (hS k hz j₁ hj₁ ((hgU1 k).mpr h2z).symm (.inl rfl)) (ht k hz hzx)) hh hkh
      · obtain ⟨h₁, h₁m, h₁l⟩ := hl₂
        exact regrowVia_label_eq φ hφ _ hf hp₂ h₁m (by simp [lab, h₁l, Ne.symm hzj₂])
          (slot_mem_chain_u haw hc hgen hj₂ hj₂ rfl hnd₂
            (hS k hj₂ k hj₂ rfl (.inr rfl)) (ht k hj₂ hj₂x)) hh hkh)
  have h2 : {j | j ∈ wClass M₀' hw i₀ ∧ gT j₂ = gT j} = {k | M₀'.edgeRel aE j₂ k} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, hk'⟩
      exact ((hT2 k).mp hk').1
    · intro hk
      exact ⟨hEA hj₂ hk, (hT2 k).mpr ⟨hk, fun h' ↦ h2x (h' ▸ hk)⟩⟩
  refine ⟨N, f, x, P, hIn, hVia, hx, hside, hP, ?_, fun ε j hε hj ↦ ?_⟩
  swap
  · -- at the cell `E₂` above `u` the picture has the one edge `E₂`
    rw [hE ε j hε (hEA hj₂ hj)]
    have hfilt : (({z, j₂} : Finset (Fin d)).filter fun k ↦ gU k = gU j) = {j₂} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hk⟩
        · exact absurd hj ((hgU1 j).mp (((hgU1 k).mpr h2z).trans hk))
        · rfl
      · rintro rfl
        exact ⟨.inr rfl, (hgU2 j).mpr hj⟩
    rw [hfilt, Finset.singleton_val, Multiset.map_singleton, h2]
    simp [lab, Ne.symm hzj₂]
  rw [hD, Finset.insert_val_of_notMem (by simpa using hzj₂), Multiset.map_cons,
    Finset.singleton_val, Multiset.map_singleton]
  have h1 : {j | j ∈ wClass M₀' hw i₀ ∧ gT z = gT j} = {k | M₀'.edgeRel aE j₁ k} \ {x₄} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hk, hk'⟩
      obtain ⟨h1, h2⟩ := (hTz k).mp hk'
      exact ⟨(hcovA k hk).resolve_right h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hEA hj₁ h1, (hTz k).mpr ⟨fun h' ↦ h12 ((M₀'.edgeRel _).trans h1
        ((M₀'.edgeRel _).symm h')), h2⟩⟩
  rw [h1, h2, Set.ncard_sdiff_singleton_of_mem hx₄₁]
  simp [lab, Ne.symm hzj₂]

/-- DV19, §6.7, Case {w2-r2-nd3-M} (E), Base II.2.1.M, in `M₀` itself: the copy of
`exists_mm_member` is `M₀` relabelled beyond `β` by the transposition of the dangling sheet `x₄`
with `j₁ ∈ E₁` (`relabelBranch`). The picture is `{(k₁ - 1, l₁), (k₂, l₂)}`. -/
theorem exists_mm_member_of (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hAm : (⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ : Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) ∈
      V(M₀.graph))
    (hnd : ¬ M₀.graph.IsDanglingVertex ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    {aE bE : E(T.contract {t.val})} (hab : aE ≠ bE)
    (hI : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔ e = aE ∨ e = bE)
    (hdeg : (T.contract {t.val}).degree w = 2)
    (hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₀.toDTMorphism.IsChangeMinimalAt y)
    (hch₀ : M₀.toDTMorphism.change ⟨w, hw⟩ = 2) (hdng₀ : M₀.toDTMorphism.DanglingNoGlue)
    (hrout : ∀ i ∉ wClass M₀ hw i₀,
      M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ ≤ 1)
    {j₁ j₂ j₃ x₄ z : Fin d} (hj₁ : j₁ ∈ wClass M₀ hw i₀) (hj₂ : j₂ ∈ wClass M₀ hw i₀)
    (hj₃ : j₃ ∈ wClass M₀ hw i₀) (hx₄ : x₄ ∈ wClass M₀ hw i₀) (hz : z ∈ wClass M₀ hw i₀)
    (hnd₁ : ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j₁⟩)
    (hnd₂ : ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j₂⟩)
    (hnd₃ : ¬ M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ j₃⟩)
    (hd₄ : M₀.graph.IsDanglingEdge ⟨bE, Quotient.mk _ x₄⟩)
    (h12 : ¬ M₀.edgeRel aE j₁ j₂)
    (hcovA : ∀ k ∈ wClass M₀ hw i₀, M₀.edgeRel aE j₁ k ∨ M₀.edgeRel aE j₂ k)
    (hcovB : ∀ k ∈ wClass M₀ hw i₀, M₀.edgeRel bE j₃ k ∨ k = x₄)
    (hz₁ : M₀.edgeRel aE j₁ z) (hzj : z ≠ j₁)
    {l₁ l₂ : Fin m} (hl₁ : ∃ h₁ : E(combinatorialType M.graph),
      (⟨ofContractEdge aE, Quotient.mk _ j₁⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val ∧
        L.source h₁ = l₁)
    (hl₂ : ∃ h₁ : E(combinatorialType M.graph),
      (⟨ofContractEdge aE, Quotient.mk _ j₂⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val ∧
        L.source h₁ = l₂) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
      (P : LocalPicture M₀ ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, hAm⟩ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {aE} ∧
        N.HasPictureVia f ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, hAm⟩ P ∧
        P.edgeData = {({k | M₀.edgeRel aE j₁ k}.ncard - 1, l₁),
          ({k | M₀.edgeRel aE j₂ k}.ncard, l₂)} ∧
        ∀ (ε : M₀.graph.ndEdges (⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ :
            Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))) (j : Fin d),
          ε.val.val = ⟨aE, Quotient.mk _ j⟩ → M₀.edgeRel aE j₂ j →
          P.edgesAt (P.attach ε) = {({k | M₀.edgeRel aE j₂ k}.ncard, l₂)} := by
  classical
  have hbw : (T.contract {t.val}).Inc bE.val w := (hI bE).mpr (.inr rfl)
  have haw : (T.contract {t.val}).Inc aE.val w := (hI aE).mpr (.inl rfl)
  obtain ⟨yb, hyb⟩ := hbw
  set wv : V(T.contract {t.val}) := ⟨w, hw⟩ with hwvdef
  have hwyb : (T.contract {t.val}).IsLink bE.val wv.val
      (⟨yb, hyb.right_mem⟩ : V(T.contract {t.val})).val := hyb
  set σ : Equiv.Perm (Fin d) := Equiv.swap x₄ j₁ with hσdef
  have hσ : ∀ i, M₀.vertexRel wv i (σ i) := fun i ↦ by
    by_cases hi : i = x₄
    · rw [hi, hσdef, Equiv.swap_apply_left]
      exact rel_of_mem_wClass hx₄ hj₁
    · by_cases hi' : i = j₁
      · rw [hi', hσdef, Equiv.swap_apply_right]
        exact rel_of_mem_wClass hj₁ hx₄
      · rw [hσdef, Equiv.swap_apply_of_ne_of_ne hi hi']
  set M₁ := M₀.relabelBranch hwyb hσ with hM₁
  set φ : M₀.Iso M₁ := relabelBranchIso hwyb hσ with hφdef
  have hφe : ∀ s, φ.tree.edgeEquiv s = s := relabelBranchIso_tree_edgeEquiv hwyb hσ
  have hφv : ∀ y, φ.tree.vertexEquiv y = y := relabelBranchIso_tree_vertexEquiv hwyb hσ
  have hφA : φ.graphVertex ⟨wv, Quotient.mk _ i₀⟩ = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ :=
    relabelBranchIso_graphVertex_left hwyb hσ i₀
  have hA₁ : ∀ k, k ∈ wClass M₁ hw i₀ ↔ k ∈ wClass M₀ hw i₀ := fun k ↦ by
    change M₁.vertexRel wv i₀ k ↔ M₀.vertexRel wv i₀ k
    rw [hM₁, relabelBranch_vertexRel_left]
  have hRa : M₁.edgeRel aE = M₀.edgeRel aE := relabelBranch_edgeRel_of_inc hwyb hσ haw hab
  have hRb : ∀ i k, M₁.edgeRel bE i k ↔ M₀.edgeRel bE (σ.symm i) (σ.symm k) := fun i k ↦ by
    rw [hM₁, relabelBranch_edgeRel_self, Setoid.comap_rel]
  have hpa : ∀ j, φ.edgePerm aE j = j := fun j ↦ by
    rw [hφdef, relabelBranchIso_edgePerm_of_inc hwyb hσ haw hab]
    rfl
  have hpb : ∀ j, φ.edgePerm bE j = σ j := fun j ↦ by
    rw [hφdef, relabelBranchIso_edgePerm_self]
  -- dangling edges, `r` and the change carry over to the copy
  have hdang : ∀ (τ : E(T.contract {t.val})) (j : Fin d),
      M₁.graph.IsDanglingEdge ⟨τ, Quotient.mk _ (φ.edgePerm τ j)⟩ ↔
        M₀.graph.IsDanglingEdge ⟨τ, Quotient.mk _ j⟩ := fun τ j ↦ by
    have himg : φ.toGraphIso.edgeEquiv ⟨⟨τ, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩ =
        ⟨⟨τ, Quotient.mk _ (φ.edgePerm τ j)⟩, M₁.mem_edgeSet_graph' _⟩ :=
      Subtype.ext ((Iso.toGraphIso_edgeEquiv_apply φ _).trans (φ.graphEdge_mk_of_eq (hφe τ) j))
    have := φ.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph
      ⟨⟨τ, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩
    rw [himg] at this
    exact this
  have hr₁ : ∀ i, M₁.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ =
      M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ := fun i ↦ by
    have hv : φ.toGraphIso.vertexEquiv ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ =
        ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ :=
      Subtype.ext ((Iso.toGraphIso_vertexEquiv_apply φ _).trans
        (relabelBranchIso_graphVertex_left hwyb hσ i))
    rw [← hv, φ.r_toGraphIso]
  have hcm₁ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₁.toDTMorphism.IsChangeMinimalAt y := by
    intro y hy
    have h1 := φ.change_vertexEquiv y
    rw [hφv] at h1
    unfold DTMorphism.IsChangeMinimalAt
    rw [h1]
    exact hcm₀ y hy
  have hch₁ : M₁.toDTMorphism.change ⟨w, hw⟩ = 2 := by
    have h1 := φ.change_vertexEquiv ⟨w, hw⟩
    rw [hφv] at h1
    rw [h1]
    exact hch₀
  have hσx : σ x₄ = j₁ := by rw [hσdef, Equiv.swap_apply_left]
  have hσs : ∀ k, σ.symm k = σ k := fun k ↦ by rw [hσdef, Equiv.symm_swap]
  have hσA : ∀ k ∈ wClass M₀ hw i₀, σ k ∈ wClass M₀ hw i₀ := fun k hk ↦
    (mem_wClass_iff_of_rel (hσ k)).mp hk
  have hnd₃' : ¬ M₁.graph.IsDanglingEdge ⟨bE, Quotient.mk _ (σ j₃)⟩ := by
    rw [← hpb, hdang]; exact hnd₃
  have hd₄' : M₁.graph.IsDanglingEdge ⟨bE, Quotient.mk _ j₁⟩ := by
    rw [← hσx, ← hpb, hdang]; exact hd₄
  have hnd₁' : ¬ M₁.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j₁⟩ := by
    rw [← hpa j₁, hdang]; exact hnd₁
  have hnd₂' : ¬ M₁.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j₂⟩ := by
    rw [← hpa j₂, hdang]; exact hnd₂
  have hzx : z ≠ j₁ := hzj
  obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD⟩ := exists_mm_member (i₀ := i₀) L hM h hg hH
    φ hφe ⟨⟨wv, Quotient.mk _ i₀⟩, hAm⟩ hφA hnd hab hI hdeg hcm₁ hch₁
    (φ.danglingNoGlue hdng₀)
    (fun i hi ↦ by rw [hr₁]; exact hrout i fun h' ↦ hi ((hA₁ i).mpr h'))
    ((hA₁ j₁).mpr hj₁) ((hA₁ j₂).mpr hj₂) ((hA₁ _).mpr (hσA j₃ hj₃)) ((hA₁ j₁).mpr hj₁)
    ((hA₁ z).mpr hz) hnd₁' hnd₂' hnd₃' hd₄' (by rw [hRa]; exact h12)
    (fun k hk ↦ by rw [hRa]; exact hcovA k ((hA₁ k).mp hk))
    (fun k hk ↦ by
      rw [hRb, Equiv.symm_apply_apply, hσs]
      rcases hcovB (σ k) (hσA k ((hA₁ k).mp hk)) with h' | h'
      · exact .inl h'
      · right
        have := congrArg σ h'
        rwa [hσdef, Equiv.swap_apply_self, ← hσdef, hσx] at this)
    ((M₁.edgeRel aE).refl j₁) (by rw [hRa]; exact hz₁) hzx
    (hpa j₁) (hpa j₂) hl₁ hl₂
  refine ⟨N, f, x, P, hIn, hVia, hx, hside, hP, by rw [hD.1, hRa], fun ε j hε hj ↦ ?_⟩
  have hg : φ.graphEdge ε.val.val = ⟨aE, Quotient.mk _ j⟩ := by
    rw [hε, φ.graphEdge_mk_of_eq (hφe aE) j, hpa j]
  rw [hD.2 ε j hg (by rw [hRa]; exact hj), hRa]

end WholeMember

section R1Members

open W3

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

/-- DV19, §6.7, Case {w2-r1-nd3} (E, L4087–4155, Figure 37): both listed pictures occur, `Ã` at
the end of `e₁`, `e₂` (side `{φ₀(e₁)}`, picture `{(k₃, ℓ₃)}`) and at the end of `e₃` (side
`{φ₀(e₃)}`, picture `{(k₁, ℓ₁), (k₂, ℓ₂)}`); the other `r₀ = 1` vertex `B₀` stays above `v`. -/
theorem R1.Nd3.exists_member (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (τ : ℕ) (D : Multiset (ℕ × Fin m))
    (hτD : (τ = 1 ∧ D = {(M₀.edgeIndex e₃.val, ℓ e₃.val)})
      ∨ (τ = 1 ∧ D = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        (N.side f x ∩ W4.edgesAt t u).ncard = τ ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D := by
  classical
  have hcmM := hM.isChangeMinimal
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 2 := by
    have hC := h.change_add_degree huv hg hcmM
    rw [hw] at hC
    push_cast at hC
    omega
  have hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ (contractVertex {t.val} u).val →
      M₀.toDTMorphism.IsChangeMinimalAt y := fun y hy ↦
    h.isChangeMinimalAt_of_ne huv hcmM fun h' ↦ hy (congrArg Subtype.val h')
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₁.prop.2 (hd.2 _ e₁.prop.1)
  obtain ⟨⟨x, c⟩, hAm⟩ := A₀
  change x = contractVertex {t.val} u at hA₀
  subst hA₀
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  obtain ⟨⟨⟨τ₁, c₁⟩, hm₁⟩, hn₁⟩ := e₁
  obtain ⟨⟨⟨τ₂, c₂⟩, hm₂⟩, hn₂⟩ := e₂
  obtain ⟨⟨⟨τ₃, c₃⟩, hm₃⟩, hn₃⟩ := e₃
  obtain ⟨j₁, rfl⟩ := Quotient.exists_rep c₁
  obtain ⟨j₂, rfl⟩ := Quotient.exists_rep c₂
  obtain ⟨j₃, rfl⟩ := Quotient.exists_rep c₃
  change τ₁ = τ₂ ∧ τ₂ ≠ τ₃ at hφ
  obtain ⟨rfl, h13⟩ := hφ
  have h12 : ¬ M₀.edgeRel τ₁ j₁ j₂ := fun h' ↦ he.1 (Subtype.ext (Subtype.ext
    (congrArg (Sigma.mk τ₁) (Quotient.sound h'))))
  obtain ⟨hτ₁w, hj₁A⟩ := mem_wClass_of_graph_inc (hw := hwV) hn₁.1
  obtain ⟨-, hj₂A⟩ := mem_wClass_of_graph_inc (hw := hwV) hn₂.1
  obtain ⟨hτ₃w, hj₃A⟩ := mem_wClass_of_graph_inc (hw := hwV) hn₃.1
  have hj₁ : j₁ ∈ wClass M₀ hwV i₀ := hj₁A j₁ ((M₀.edgeRel _).refl j₁)
  have hj₂ : j₂ ∈ wClass M₀ hwV i₀ := hj₂A j₂ ((M₀.edgeRel _).refl j₂)
  have hj₃ : j₃ ∈ wClass M₀ hwV i₀ := hj₃A j₃ ((M₀.edgeRel _).refl j₃)
  have hF := mem_of_ndDegree_three (hw := hwV) hn₁ hn₂ hn₃ h12 h13 hnd
  have hI := inc_iff_of_degree_two hw hτ₁w hτ₃w h13
  have hrout : ∀ i ∉ wClass M₀ hwV i₀,
      M₀.toDTMorphism.r ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ ≤ 1 := by
    intro i hi
    have hne : (⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, hAm⟩ : V(M₀.graph)) ≠
        ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ := fun h' ↦
      hi (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).2))
    have := r_add_r_le_change M₀ hne rfl
    change _ + _ ≤ M₀.toDTMorphism.change (contractVertex {t.val} u) at this
    rw [hch₀, hr] at this
    omega
  have hv1 := exists_r_pos_of_change M₀ (hw := hwV) (i₀ := i₀) hch₀ hr
  obtain ⟨hne12, hne3, hset⟩ := ndEdges_eq_three (hw := hwV) hn₁ hn₂ hn₃ h12 h13 hnd
  have hr3 := DTMorphism.r_eq_of_ndEdges_eq_triple _ hdng₀
    (A := ⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, hAm⟩) hne12 (hne3 j₁ j₃) (hne3 j₂ j₃) hset
  rw [hr] at hr3
  change (1 : ℤ) = 1 + 2 * (M₀.vertexIndex ⟨_, hAm⟩ : ℤ) - M₀.edgeIndex ⟨_, hm₁⟩ -
    M₀.edgeIndex ⟨_, hm₂⟩ - M₀.edgeIndex ⟨_, hm₃⟩ at hr3
  rw [M₀.vertexIndex_mk, edgeIndex_mk, edgeIndex_mk, edgeIndex_mk] at hr3
  have hle12 := edgeIndex_add_le hτ₁w hj₁ hj₂ h12
  have hle3 : {k | M₀.edgeRel τ₃ j₃ k}.ncard ≤ (wClass M₀ hwV i₀).ncard :=
    Set.ncard_le_ncard (fun k hk ↦ hj₃A k hk) (Set.toFinite _)
  have hk3 : (wClass M₀ hwV i₀).ncard = M₀.edgeIndex ⟨⟨τ₃, Quotient.mk _ j₃⟩, hm₃⟩ := by
    rw [edgeIndex_mk]
    change (1 : ℤ) = 1 + 2 * ((wClass M₀ hwV i₀).ncard : ℤ) - _ - _ - _ at hr3
    omega
  have hcl2 : 2 ≤ (Quotient.mk (M₀.edgeRel τ₁) '' wClass M₀ hwV i₀).ncard := by
    have hsub : ({Quotient.mk _ j₁, Quotient.mk _ j₂} : Set (Quotient (M₀.edgeRel τ₁))) ⊆
        Quotient.mk (M₀.edgeRel τ₁) '' wClass M₀ hwV i₀ := by
      rintro _ (rfl | rfl)
      exacts [⟨j₁, hj₁, rfl⟩, ⟨j₂, hj₂, rfl⟩]
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair fun h' ↦ h12 (Quotient.exact h')] at this
  have hcl1 : 1 ≤ (Quotient.mk (M₀.edgeRel τ₃) '' wClass M₀ hwV i₀).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, j₃, hj₃, rfl⟩
  rcases hτD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `Ã` at the end of `e₁`, `e₂`: side `{φ₀(e₁)}`, `A₀` whole on both sides
    obtain ⟨h₁, h₁m, h₁l⟩ := hℓ _ hn₃ j₃ rfl
    obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD⟩ := exists_whole_member (i₀ := i₀) L hM h hg
      hH h13 hI hw hcm₀ hch₀ hrout hcl2 (.inr hv1) hndA hj₁ hn₁.2 hj₃ hn₃.2
      (fun k hk ↦ by
        by_cases hd : M₀.graph.IsDanglingEdge ⟨τ₃, Quotient.mk _ k⟩
        · exact .inr hd
        · rcases hF τ₃ k hτ₃w hk hd with ⟨h', -⟩ | ⟨-, h'⟩
          · exact absurd h'.symm h13
          · exact .inl h')
      (.inl ⟨h₁, h₁m, h₁l⟩)
    refine ⟨N, f, x, P, hIn, hVia, hx, ?_, hP, ?_⟩
    · change (N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w}).ncard = 1
      rw [hside, Set.ncard_singleton]
    · rw [hD, hk3]
  · -- `Ã` at the end of `e₃`: side `{φ₀(e₃)}`, the cells above `v` the classes of `∼φ₀(e₁)`
    have hI' : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔
        e = τ₃ ∨ e = τ₁ := fun e ↦ (hI e).trans or_comm
    have hj12 : j₁ ≠ j₂ := fun h' ↦ h12 (h' ▸ (M₀.edgeRel τ₁).refl j₁)
    obtain ⟨h₁, h₁m, h₁l⟩ := hℓ _ hn₁ j₁ rfl
    obtain ⟨h₂, h₂m, h₂l⟩ := hℓ _ hn₂ j₂ rfl
    set lab : Fin d → Fin m := fun k ↦ if k = j₁ then ℓ ⟨⟨τ₁, Quotient.mk _ j₁⟩, hm₁⟩
      else ℓ ⟨⟨τ₁, Quotient.mk _ j₂⟩, hm₂⟩ with hlab
    obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD⟩ := exists_vsplit_member (i₀ := i₀) L hM h
      hg hH (Ne.symm h13) hI' hw hcm₀ hch₀ hdng₀ hrout (by omega) hv1 hndA hj₃ hn₃.2 {j₁, j₂}
      (by simp [hj₁, hj₂]) (by simpa using ⟨hn₁.2, hn₂.2⟩)
      (fun k hk hkd ↦ by
        rcases hF τ₁ k hτ₁w hk hkd with ⟨-, h' | h'⟩ | ⟨h', -⟩
        · exact ⟨j₁, by simp, (M₀.edgeRel _).symm h'⟩
        · exact ⟨j₂, by simp, (M₀.edgeRel _).symm h'⟩
        · exact absurd h' h13)
      (fun k hk k' hk' hkk' ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk hk'
        rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
        · rfl
        · exact absurd hkk' h12
        · exact absurd ((M₀.edgeRel _).symm hkk') h12
        · rfl)
      (Finset.card_le_two) lab
      (fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact ⟨h₁, h₁m, by rw [h₁l, hlab]; simp⟩
        · exact ⟨h₂, h₂m, by rw [h₂l, hlab]; simp [Ne.symm hj12]⟩)
    refine ⟨N, f, x, P, hIn, hVia, hx, ?_, hP, ?_⟩
    · change (N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w}).ncard = 1
      rw [hside, Set.ncard_singleton]
    · rw [hD, Finset.insert_val_of_notMem (by simpa using hj12), Multiset.map_cons,
        Finset.singleton_val, Multiset.map_singleton, edgeIndex_mk, edgeIndex_mk]
      simp [hlab, Ne.symm hj12]

/-- DV19, §6.7, Case {w2-r1-nd2} (E, L4159–4226, Figure 38): both listed pictures occur, `Ã` at
the end of `e₂` (side `{φ₀(e₂)}`, picture `{(k₂ + 1, ℓ₂)}`) and at the end of `e₃` (side
`{φ₀(e₃)}`, picture `{(k₂, ℓ₂)}`); the other `r₀ = 1` vertex `B₀` stays above `v`. -/
theorem R1.Nd2.exists_member (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 2)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ : M₀.graph.ndEdges A₀.val)
    (hφ : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hk : M₀.edgeIndex e₃.val = M₀.edgeIndex e₂.val + 1)
    (τ : ℕ) (D : Multiset (ℕ × Fin m))
    (hτD : (τ = 1 ∧ D = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)})
      ∨ (τ = 1 ∧ D = {(M₀.edgeIndex e₂.val, ℓ e₂.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        (N.side f x ∩ W4.edgesAt t u).ncard = τ ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D := by
  classical
  have hcmM := hM.isChangeMinimal
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 2 := by
    have hC := h.change_add_degree huv hg hcmM
    rw [hw] at hC
    push_cast at hC
    omega
  have hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ (contractVertex {t.val} u).val →
      M₀.toDTMorphism.IsChangeMinimalAt y := fun y hy ↦
    h.isChangeMinimalAt_of_ne huv hcmM fun h' ↦ hy (congrArg Subtype.val h')
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₂.prop.2 (hd.2 _ e₂.prop.1)
  obtain ⟨⟨x, c⟩, hAm⟩ := A₀
  change x = contractVertex {t.val} u at hA₀
  subst hA₀
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  obtain ⟨⟨⟨τ₂, c₂⟩, hm₂⟩, hn₂⟩ := e₂
  obtain ⟨⟨⟨τ₃, c₃⟩, hm₃⟩, hn₃⟩ := e₃
  obtain ⟨j₂, rfl⟩ := Quotient.exists_rep c₂
  obtain ⟨j₃, rfl⟩ := Quotient.exists_rep c₃
  change τ₂ ≠ τ₃ at hφ
  obtain ⟨hτ₂w, hj₂A⟩ := mem_wClass_of_graph_inc (hw := hwV) hn₂.1
  obtain ⟨hτ₃w, hj₃A⟩ := mem_wClass_of_graph_inc (hw := hwV) hn₃.1
  have hj₂ : j₂ ∈ wClass M₀ hwV i₀ := hj₂A j₂ ((M₀.edgeRel _).refl j₂)
  have hj₃ : j₃ ∈ wClass M₀ hwV i₀ := hj₃A j₃ ((M₀.edgeRel _).refl j₃)
  obtain ⟨hne23, hset, hF⟩ := mem_of_ndDegree_two (hw := hwV) hn₂ hn₃ hφ hnd
  have hI := inc_iff_of_degree_two hw hτ₂w hτ₃w hφ
  have hrout : ∀ i ∉ wClass M₀ hwV i₀,
      M₀.toDTMorphism.r ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ ≤ 1 := by
    intro i hi
    have hne : (⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, hAm⟩ : V(M₀.graph)) ≠
        ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ := fun h' ↦
      hi (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).2))
    have := r_add_r_le_change M₀ hne rfl
    change _ + _ ≤ M₀.toDTMorphism.change (contractVertex {t.val} u) at this
    rw [hch₀, hr] at this
    omega
  have hv1 := exists_r_pos_of_change M₀ (hw := hwV) (i₀ := i₀) hch₀ hr
  -- sizes: `|A₀| = k₃ = k₂ + 1`, so `E₃ = A₀` and `A₀` has a sheet outside `E₂`
  have hr2 := DTMorphism.r_eq_of_ndEdges_eq_pair _ hdng₀
    (A := ⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, hAm⟩) hne23 hset
  rw [hr] at hr2
  change (1 : ℤ) = 2 * (M₀.vertexIndex ⟨_, hAm⟩ : ℤ) - M₀.edgeIndex ⟨_, hm₂⟩ -
    M₀.edgeIndex ⟨_, hm₃⟩ at hr2
  rw [M₀.vertexIndex_mk, edgeIndex_mk, edgeIndex_mk] at hr2
  rw [edgeIndex_mk, edgeIndex_mk] at hk
  rw [edgeIndex_mk] at hτD
  change (1 : ℤ) = 2 * ((wClass M₀ hwV i₀).ncard : ℤ) - _ - _ at hr2
  have hE₃ : {k | M₀.edgeRel τ₃ j₃ k} = wClass M₀ hwV i₀ := by
    refine Set.eq_of_subset_of_ncard_le (fun k hk ↦ hj₃A k hk) ?_ (Set.toFinite _)
    omega
  obtain ⟨x₁, hx₁A, hx₁⟩ : ∃ x₁ ∈ wClass M₀ hwV i₀, ¬ M₀.edgeRel τ₂ j₂ x₁ := by
    by_contra hno
    push Not at hno
    have : wClass M₀ hwV i₀ ⊆ {k | M₀.edgeRel τ₂ j₂ k} := hno
    have := Set.ncard_le_ncard this (Set.toFinite _)
    omega
  have hcl2 : 2 ≤ (Quotient.mk (M₀.edgeRel τ₂) '' wClass M₀ hwV i₀).ncard := by
    have hsub : ({Quotient.mk _ j₂, Quotient.mk _ x₁} : Set (Quotient (M₀.edgeRel τ₂))) ⊆
        Quotient.mk (M₀.edgeRel τ₂) '' wClass M₀ hwV i₀ := by
      rintro _ (rfl | rfl)
      exacts [⟨j₂, hj₂, rfl⟩, ⟨x₁, hx₁A, rfl⟩]
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair fun h' ↦ hx₁ (Quotient.exact h')] at this
  have hcl1 : 1 ≤ (Quotient.mk (M₀.edgeRel τ₃) '' wClass M₀ hwV i₀).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, j₃, hj₃, rfl⟩
  have hdu : ∀ k ∈ wClass M₀ hwV i₀, M₀.edgeRel τ₂ j₂ k ∨
      M₀.graph.IsDanglingEdge ⟨τ₂, Quotient.mk _ k⟩ := fun k hk ↦ by
    by_cases hd : M₀.graph.IsDanglingEdge ⟨τ₂, Quotient.mk _ k⟩
    · exact .inr hd
    · rcases hF τ₂ k hτ₂w hk hd with ⟨-, h'⟩ | ⟨h', -⟩
      · exact .inl h'
      · exact absurd h' hφ
  obtain ⟨h₁, h₁m, h₁l⟩ := hℓ _ hn₂ j₂ rfl
  rcases hτD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `Ã` at the end of `e₂`: side `{φ₀(e₂)}`, `A₀` whole on both sides
    obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD⟩ := exists_whole_member (i₀ := i₀) L hM h hg
      hH hφ hI hw hcm₀ hch₀ hrout hcl2 (.inr hv1) hndA hj₂ hn₂.2 hj₃ hn₃.2
      (fun k hk ↦ .inl (by rw [← hE₃] at hk; exact hk)) (.inr ⟨hdu, h₁, h₁m, h₁l⟩)
    refine ⟨N, f, x, P, hIn, hVia, hx, ?_, hP, ?_⟩
    · change (N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w}).ncard = 1
      rw [hside, Set.ncard_singleton]
    · rw [hD]
      congr 3
      omega
  · -- `Ã` at the end of `e₃`: side `{φ₀(e₃)}`, the cells above `v` the classes of `∼φ₀(e₂)`
    have hI' : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔
        e = τ₃ ∨ e = τ₂ := fun e ↦ (hI e).trans or_comm
    obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD⟩ := exists_vsplit_member (i₀ := i₀) L hM h
      hg hH (Ne.symm hφ) hI' hw hcm₀ hch₀ hdng₀ hrout (by omega) hv1 hndA hj₃ hn₃.2 {j₂}
      (by simpa using hj₂) (by simpa using hn₂.2)
      (fun k hk hkd ↦ by
        rcases hdu k hk with h' | h'
        · exact ⟨j₂, by simp, (M₀.edgeRel _).symm h'⟩
        · exact absurd h' hkd)
      (fun k hk k' hk' _ ↦ by rw [Finset.mem_singleton] at hk hk'; rw [hk, hk'])
      (by simp) (fun _ ↦ ℓ ⟨⟨τ₂, Quotient.mk _ j₂⟩, hm₂⟩)
      (fun k hk ↦ by
        obtain rfl : k = j₂ := by simpa using hk
        exact ⟨h₁, h₁m, h₁l⟩)
    refine ⟨N, f, x, P, hIn, hVia, hx, ?_, hP, ?_⟩
    · change (N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w}).ncard = 1
      rw [hside, Set.ncard_singleton]
    · rw [hD]
      rfl

end R1Members

section R2Members

open W3

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

/-- DV19, §6.7, Case {w2-r2-nd3-P} (E, L3922–4021, Figure 35), with the base selected by `sel` and
the edges at the full cell (that tell II.2.1.P from II.2.2.P when the labels agree, for the U row):
the three listed pictures occur,
Base II.2.1.P (`Ã` above `v`, cells `E₁ ⊔ E₄` and `E₂` above `u`), Base II.2.2.P (cells `E₁` and
`E₂ ⊔ E₄`) and Base II.1.P (cells `E₁ ⊔ E₂` and the dangling `E₄`), all with side
`{φ₀(e₁)}`. -/
theorem R2.P.exists_member_sel (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hP' : M₀.edgeIndex e₃.val = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val + 1)
    (sel : Fin 3) (τ : ℕ) (D : Multiset (ℕ × Fin m))
    (hτD : (sel = 0 ∧ τ = 1 ∧
        D = {(M₀.edgeIndex e₁.val + 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)})
      ∨ (sel = 1 ∧ τ = 1 ∧
        D = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val + 1, ℓ e₂.val)})
      ∨ (sel = 2 ∧ τ = 1 ∧ D = {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        (N.side f x ∩ W4.edgesAt t u).ncard = τ ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D ∧
        (sel = 0 → P.edgesAt (P.attach e₂) = {(M₀.edgeIndex e₂.val, ℓ e₂.val)}) ∧
        (sel = 1 → P.edgesAt (P.attach e₁) = {(M₀.edgeIndex e₁.val, ℓ e₁.val)}) := by
  classical
  have hcmM := hM.isChangeMinimal
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 2 := by
    have hC := h.change_add_degree huv hg hcmM
    rw [hw] at hC
    push_cast at hC
    omega
  have hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ (contractVertex {t.val} u).val →
      M₀.toDTMorphism.IsChangeMinimalAt y := fun y hy ↦
    h.isChangeMinimalAt_of_ne huv hcmM fun h' ↦ hy (congrArg Subtype.val h')
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₁.prop.2 (hd.2 _ e₁.prop.1)
  obtain ⟨⟨x, c⟩, hAm⟩ := A₀
  change x = contractVertex {t.val} u at hA₀
  subst hA₀
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  obtain ⟨⟨⟨τ₁, c₁⟩, hm₁⟩, hn₁⟩ := e₁
  obtain ⟨⟨⟨τ₂, c₂⟩, hm₂⟩, hn₂⟩ := e₂
  obtain ⟨⟨⟨τ₃, c₃⟩, hm₃⟩, hn₃⟩ := e₃
  obtain ⟨j₁, rfl⟩ := Quotient.exists_rep c₁
  obtain ⟨j₂, rfl⟩ := Quotient.exists_rep c₂
  obtain ⟨j₃, rfl⟩ := Quotient.exists_rep c₃
  change τ₁ = τ₂ ∧ τ₂ ≠ τ₃ at hφ
  obtain ⟨rfl, h13⟩ := hφ
  have h12 : ¬ M₀.edgeRel τ₁ j₁ j₂ := fun h' ↦ he.1 (Subtype.ext (Subtype.ext
    (congrArg (Sigma.mk τ₁) (Quotient.sound h'))))
  obtain ⟨hτ₁w, hj₁A⟩ := mem_wClass_of_graph_inc (hw := hwV) hn₁.1
  obtain ⟨-, hj₂A⟩ := mem_wClass_of_graph_inc (hw := hwV) hn₂.1
  obtain ⟨hτ₃w, hj₃A⟩ := mem_wClass_of_graph_inc (hw := hwV) hn₃.1
  have hj₁ : j₁ ∈ wClass M₀ hwV i₀ := hj₁A j₁ ((M₀.edgeRel _).refl j₁)
  have hj₂ : j₂ ∈ wClass M₀ hwV i₀ := hj₂A j₂ ((M₀.edgeRel _).refl j₂)
  have hj₃ : j₃ ∈ wClass M₀ hwV i₀ := hj₃A j₃ ((M₀.edgeRel _).refl j₃)
  have hF := mem_of_ndDegree_three (hw := hwV) hn₁ hn₂ hn₃ h12 h13 hnd
  have hI := inc_iff_of_degree_two hw hτ₁w hτ₃w h13
  have hrout : ∀ i ∉ wClass M₀ hwV i₀,
      M₀.toDTMorphism.r ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ ≤ 1 := by
    intro i hi
    have hne : (⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, hAm⟩ : V(M₀.graph)) ≠
        ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ := fun h' ↦
      hi (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).2))
    have := r_add_r_le_change M₀ hne rfl
    change _ + _ ≤ M₀.toDTMorphism.change (contractVertex {t.val} u) at this
    rw [hch₀, hr] at this
    omega
  -- sizes: `|A₀| = k₃ = k₁ + k₂ + 1`
  obtain ⟨hne12, hne3, hset⟩ := ndEdges_eq_three (hw := hwV) hn₁ hn₂ hn₃ h12 h13 hnd
  have hr3 := DTMorphism.r_eq_of_ndEdges_eq_triple _ hdng₀
    (A := ⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, hAm⟩) hne12 (hne3 j₁ j₃) (hne3 j₂ j₃) hset
  rw [hr] at hr3
  change (2 : ℤ) = 1 + 2 * (M₀.vertexIndex ⟨_, hAm⟩ : ℤ) - M₀.edgeIndex ⟨_, hm₁⟩ -
    M₀.edgeIndex ⟨_, hm₂⟩ - M₀.edgeIndex ⟨_, hm₃⟩ at hr3
  rw [M₀.vertexIndex_mk, edgeIndex_mk, edgeIndex_mk, edgeIndex_mk] at hr3
  change (2 : ℤ) = 1 + 2 * ((wClass M₀ hwV i₀).ncard : ℤ) - _ - _ - _ at hr3
  rw [edgeIndex_mk, edgeIndex_mk, edgeIndex_mk] at hP'
  rw [edgeIndex_mk, edgeIndex_mk] at hτD
  set A := wClass M₀ hwV i₀ with hAdef
  set k₁ := {k | M₀.edgeRel τ₁ j₁ k}.ncard with hk₁
  set k₂ := {k | M₀.edgeRel τ₁ j₂ k}.ncard with hk₂
  have hA3 : A.ncard = {k | M₀.edgeRel τ₃ j₃ k}.ncard := by omega
  have hE₃ : {k | M₀.edgeRel τ₃ j₃ k} = A :=
    Set.eq_of_subset_of_ncard_le (fun k hk ↦ hj₃A k hk) hA3.le (Set.toFinite _)
  have hE₁A : ∀ k, M₀.edgeRel τ₁ j₁ k → k ∈ A := fun k hk ↦ hj₁A k hk
  have hE₂A : ∀ k, M₀.edgeRel τ₁ j₂ k → k ∈ A := fun k hk ↦ hj₂A k hk
  have hsep1 : {k | k ∈ A ∧ M₀.edgeRel τ₁ j₁ k} = {k | M₀.edgeRel τ₁ j₁ k} :=
    Set.ext fun k ↦ ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hE₁A k h', h'⟩⟩
  have hsep2 : {k | k ∈ A ∧ M₀.edgeRel τ₁ j₂ k} = {k | M₀.edgeRel τ₁ j₂ k} :=
    Set.ext fun k ↦ ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hE₂A k h', h'⟩⟩
  have hdisj : ∀ k, M₀.edgeRel τ₁ j₁ k → ¬ M₀.edgeRel τ₁ j₂ k := fun k h1 h2 ↦
    h12 ((M₀.edgeRel _).trans h1 ((M₀.edgeRel _).symm h2))
  have hsep12 : {k | k ∈ A ∧ (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)}.ncard = k₁ + k₂ := by
    rw [show {k | k ∈ A ∧ (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)} =
        {k | M₀.edgeRel τ₁ j₁ k} ∪ {k | M₀.edgeRel τ₁ j₂ k} from Set.ext fun k ↦
      ⟨fun h' ↦ h'.2, fun h' ↦ h'.elim (fun h1 ↦ ⟨hE₁A k h1, .inl h1⟩)
        fun h2 ↦ ⟨hE₂A k h2, .inr h2⟩⟩]
    exact Set.ncard_union_eq (Set.disjoint_left.mpr fun k h1 h2 ↦ hdisj k h1 h2)
      (Set.toFinite _) (Set.toFinite _)
  have hc1 := ncard_sep_add_ncard_sep_not A (fun k ↦ M₀.edgeRel τ₁ j₁ k)
  have hc2 := ncard_sep_add_ncard_sep_not A (fun k ↦ M₀.edgeRel τ₁ j₂ k)
  have hc12 := ncard_sep_add_ncard_sep_not A (fun k ↦ M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)
  rw [hsep1] at hc1
  rw [hsep2] at hc2
  rw [hsep12] at hc12
  -- the dangling sheet `x₄ ∈ E₄`
  obtain ⟨x₄, hx₄A, hx₄⟩ : ∃ x₄ ∈ A, ¬ (M₀.edgeRel τ₁ j₁ x₄ ∨ M₀.edgeRel τ₁ j₂ x₄) := by
    by_contra hno
    push Not at hno
    have : {k | k ∈ A ∧ ¬ (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k hk ↦ hk.2 (hno k hk.1)
    rw [this, Set.ncard_empty] at hc12
    omega
  have hdang : ∀ k ∈ A, ¬ (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k) →
      M₀.graph.IsDanglingEdge ⟨τ₁, Quotient.mk _ k⟩ := fun k hk hk12 ↦ by
    by_contra hd
    rcases hF τ₁ k hτ₁w hk hd with ⟨-, h'⟩ | ⟨h', -⟩
    · exact hk12 h'
    · exact h13 h'
  have hcl1 : 1 ≤ (Quotient.mk (M₀.edgeRel τ₃) '' A).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, j₃, hj₃, rfl⟩
  have hdivb : ∀ k ∈ A, M₀.edgeRel τ₃ j₃ k ∨ M₀.graph.IsDanglingEdge ⟨τ₃, Quotient.mk _ k⟩ :=
    fun k hk ↦ .inl (by rw [← hE₃] at hk; exact hk)
  have hbool2 : ∀ (p : Fin d → Prop) [DecidablePred p] (a b : Fin d), a ∈ A → b ∈ A → p a →
      ¬ p b → 2 ≤ ((fun k ↦ decide (p k)) '' A).ncard := fun p _ a b ha hb hpa hpb ↦ by
    have hsub : ({true, false} : Set Bool) ⊆ (fun k ↦ decide (p k)) '' A := by
      rintro _ (rfl | rfl)
      · exact ⟨a, ha, by simp [hpa]⟩
      · exact ⟨b, hb, by simp [hpb]⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair (by decide)] at this
  have hside1 : ∀ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {τ₁} →
      (N.side f x ∩ W4.edgesAt t u).ncard = 1 := fun N f x hs ↦ by
    change (N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w}).ncard = 1
    rw [hs, Set.ncard_singleton]
  obtain ⟨h₁, h₁m, h₁l⟩ := hℓ _ hn₁ j₁ rfl
  obtain ⟨h₂, h₂m, h₂l⟩ := hℓ _ hn₂ j₂ rfl
  obtain ⟨h₃, h₃m, h₃l⟩ := hℓ _ hn₃ j₃ rfl
  have hj12 : j₁ ≠ j₂ := fun h' ↦ h12 (h' ▸ (M₀.edgeRel τ₁).refl j₁)
  -- Base II.2.P, for either order of `e₁`, `e₂`: cells `E_x ⊔ E₄` and `E_y` above `u`
  have key : ∀ jx jy : Fin d, jx ∈ A → jy ∈ A → ¬ M₀.edgeRel τ₁ jx jy →
      ¬ M₀.graph.IsDanglingEdge ⟨τ₁, Quotient.mk _ jx⟩ →
      ¬ M₀.graph.IsDanglingEdge ⟨τ₁, Quotient.mk _ jy⟩ →
      ¬ M₀.edgeRel τ₁ jx x₄ → ¬ M₀.edgeRel τ₁ jy x₄ →
      (∀ k ∈ A, ¬ M₀.graph.IsDanglingEdge ⟨τ₁, Quotient.mk _ k⟩ →
        M₀.edgeRel τ₁ jx k ∨ M₀.edgeRel τ₁ jy k) →
      ∀ lx ly : Fin m, (∃ h₁ : E(combinatorialType M.graph),
        (⟨ofContractEdge τ₁, Quotient.mk _ jx⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val ∧
          L.source h₁ = lx) → (∃ h₁ : E(combinatorialType M.graph),
        (⟨ofContractEdge τ₁, Quotient.mk _ jy⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h₁.val ∧
          L.source h₁ = ly) →
      ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
        (P : LocalPicture M₀ ⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, hAm⟩ m),
        N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
          N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {τ₁} ∧
          N.HasPictureVia f ⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, hAm⟩ P ∧
          P.edgeData = {({k | k ∈ A ∧ ¬ M₀.edgeRel τ₁ jy k}.ncard, lx),
            ({k | M₀.edgeRel τ₁ jy k}.ncard, ly)} ∧
          ∀ (ε : M₀.graph.ndEdges (⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩ :
              Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))) (j : Fin d),
            ε.val.val = ⟨τ₁, Quotient.mk _ j⟩ → M₀.edgeRel τ₁ jy j →
            P.edgesAt (P.attach ε) = {({k | M₀.edgeRel τ₁ jy k}.ncard, ly)} := by
    intro jx jy hjx hjy hxy hndx hndy hx4 hy4 hcov lx ly hlx hly
    have hjxy : jx ≠ jy := fun h' ↦ hxy (h' ▸ (M₀.edgeRel τ₁).refl jx)
    have hyA : ∀ k, M₀.edgeRel τ₁ jy k → k ∈ A := fun k hk ↦
      (mem_wClass_iff_of_rel (M₀.refinement ⟨w, hwV⟩ τ₁ hτ₁w hk)).mp hjy
    set gl : Fin d → Bool := fun k ↦ decide (M₀.edgeRel τ₁ jy k) with hgl
    have hgl_iff : ∀ i k, gl i = gl k ↔ (M₀.edgeRel τ₁ jy i ↔ M₀.edgeRel τ₁ jy k) := by
      intro i k
      simp only [hgl, decide_eq_decide]
    have hgy : ∀ k, gl jy = gl k ↔ M₀.edgeRel τ₁ jy k := fun k ↦
      (hgl_iff jy k).trans ⟨fun h' ↦ h'.mp ((M₀.edgeRel _).refl jy),
        fun h' ↦ ⟨fun _ ↦ h', fun _ ↦ (M₀.edgeRel _).refl jy⟩⟩
    have hgx : ∀ k, gl jx = gl k ↔ ¬ M₀.edgeRel τ₁ jy k := fun k ↦
      (hgl_iff jx k).trans ⟨fun h' h'' ↦ hxy ((M₀.edgeRel _).symm (h'.mpr h'')),
        fun h' ↦ ⟨fun h'' ↦ absurd ((M₀.edgeRel _).symm h'') hxy, fun h'' ↦ absurd h'' h'⟩⟩
    have hcls : ∀ i, gl i = gl jy ∨ gl i = gl jx := fun i ↦ by
      by_cases hi : M₀.edgeRel τ₁ jy i
      · exact .inl ((hgy i).mpr hi).symm
      · exact .inr ((hgx i).mpr hi).symm
    let lab : Fin d → Fin m := fun k ↦ if k = jx then lx else ly
    obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD, hE⟩ := exists_usplit_member (i₀ := i₀) L hM
      h hg hH h13 hI hw hcm₀ hch₀ hrout hndA gl
      (fun i _ j hij ↦ (hgl_iff i j).mpr ⟨fun h' ↦ (M₀.edgeRel _).trans h' hij,
        fun h' ↦ (M₀.edgeRel _).trans h' ((M₀.edgeRel _).symm hij)⟩)
      (by
        have : 2 ≤ (gl '' A).ncard := hbool2 (fun k ↦ M₀.edgeRel τ₁ jy k) jy jx hjy hjx
          ((M₀.edgeRel _).refl jy) fun h' ↦ hxy ((M₀.edgeRel _).symm h')
        change 3 ≤ (gl '' A).ncard + (Quotient.mk (M₀.edgeRel τ₃) '' A).ncard
        omega)
      ⟨jx, hjx, by
        have hsub : ({Quotient.mk _ jx, Quotient.mk _ x₄} : Set (Quotient (M₀.edgeRel τ₁))) ⊆
            Quotient.mk (M₀.edgeRel τ₁) '' {j | j ∈ A ∧ gl jx = gl j} := by
          rintro _ (rfl | rfl)
          · exact ⟨jx, ⟨hjx, rfl⟩, rfl⟩
          · exact ⟨x₄, ⟨hx₄A, (hgx x₄).mpr hy4⟩, rfl⟩
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rwa [Set.ncard_pair fun h' ↦ hx4 (Quotient.exact h')] at this⟩
      (fun i hi _ ↦ by
        rcases hcls i with h' | h'
        · exact ⟨jy, hjy, h', hndy⟩
        · exact ⟨jx, hjx, h', hndx⟩)
      hj₃ hn₃.2
      (fun i hi ↦ by
        rcases hcls i with h' | h'
        · refine .inl ⟨jy, hjy, h', hndy, fun k _ hik ↦ .inl ((hgy k).mp (h'.symm.trans hik))⟩
        · refine .inl ⟨jx, hjx, h', hndx, fun k hk hik ↦ ?_⟩
          by_cases hd : M₀.graph.IsDanglingEdge ⟨τ₁, Quotient.mk _ k⟩
          · exact .inr hd
          · rcases hcov k hk hd with h'' | h''
            · exact .inl h''
            · exact absurd h'' ((hgx k).mp (h'.symm.trans hik)))
      {jx, jy} (fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        exacts [hjx, hjy])
      (fun k _ _ ↦ by
        rcases hcls k with h' | h'
        · exact ⟨jy, by simp, h'⟩
        · exact ⟨jx, by simp, h'⟩)
      (fun k hk k' hk' hkk' ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk hk'
        rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
        · rfl
        · exact absurd ((hgy k).mp hkk'.symm) fun h' ↦ hxy ((M₀.edgeRel _).symm h')
        · exact absurd ((hgy k').mp hkk') fun h' ↦ hxy ((M₀.edgeRel _).symm h')
        · rfl)
      Finset.card_le_two lab
      (fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · obtain ⟨h₁, h₁m, h₁l⟩ := hlx
          refine .inl ⟨k, hjx, rfl, hndx, fun k' hk' hkk' ↦ ?_, h₁, h₁m, by simp [lab, h₁l]⟩
          by_cases hd : M₀.graph.IsDanglingEdge ⟨τ₁, Quotient.mk _ k'⟩
          · exact .inr hd
          · rcases hcov k' hk' hd with h'' | h''
            · exact .inl h''
            · exact absurd h'' ((hgx k').mp hkk')
        · obtain ⟨h₁, h₁m, h₁l⟩ := hly
          exact .inl ⟨k, hjy, rfl, hndy, fun k' _ hkk' ↦ .inl ((hgy k').mp hkk'), h₁, h₁m,
            by simp [lab, h₁l, Ne.symm hjxy]⟩)
    have h1 : {j | j ∈ A ∧ gl jx = gl j} = {k | k ∈ A ∧ ¬ M₀.edgeRel τ₁ jy k} :=
      Set.ext fun k ↦ and_congr_right fun _ ↦ hgx k
    have h2 : {j | j ∈ A ∧ gl jy = gl j} = {k | M₀.edgeRel τ₁ jy k} :=
      Set.ext fun k ↦ ⟨fun h' ↦ (hgy k).mp h'.2, fun h' ↦ ⟨hyA k h', (hgy k).mpr h'⟩⟩
    refine ⟨N, f, x, P, hIn, hVia, hx, hside, hP, ?_, fun ε j hε hj ↦ ?_⟩
    · rw [hD, Finset.insert_val_of_notMem (by simpa using hjxy), Multiset.map_cons,
        Finset.singleton_val, Multiset.map_singleton]
      rw [h1, h2]
      simp [lab, Ne.symm hjxy]
    · -- at the cell `E_y` above `u` the picture has the one edge `E_y`
      rw [hE ε j hε (hyA j hj)]
      have hfilt : (({jx, jy} : Finset (Fin d)).filter fun k ↦ gl k = gl j) = {jy} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hk⟩
          · exact absurd hj ((hgx j).mp hk)
          · rfl
        · rintro rfl
          exact ⟨.inr rfl, (hgy j).mpr hj⟩
      rw [hfilt, Finset.singleton_val, Multiset.map_singleton, h2]
      simp [lab, Ne.symm hjxy]
  have hnd₁₂ : ∀ k ∈ A, ¬ M₀.graph.IsDanglingEdge ⟨τ₁, Quotient.mk _ k⟩ →
      M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k := fun k hk hd ↦ by
    rcases hF τ₁ k hτ₁w hk hd with ⟨-, h'⟩ | ⟨h', -⟩
    · exact h'
    · exact absurd h' h13
  rcases hτD with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- Base II.2.1.P
    obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD⟩ := key j₁ j₂ hj₁ hj₂ h12 hn₁.2 hn₂.2
      (fun h' ↦ hx₄ (.inl h')) (fun h' ↦ hx₄ (.inr h')) hnd₁₂ _ _ ⟨h₁, h₁m, h₁l⟩ ⟨h₂, h₂m, h₂l⟩
    refine ⟨N, f, x, P, hIn, hVia, hx, hside1 N f x hside, hP, ?_, fun _ ↦ ?_,
      fun h ↦ absurd h (by decide)⟩
    · rw [hD.1]
      congr 3
      omega
    · have hE := hD.2 ⟨⟨⟨τ₁, Quotient.mk _ j₂⟩, hm₂⟩, hn₂⟩ j₂ rfl ((M₀.edgeRel _).refl j₂)
      rw [edgeIndex_mk]
      exact hE
  · -- Base II.2.2.P
    obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD⟩ := key j₂ j₁ hj₂ hj₁
      (fun h' ↦ h12 ((M₀.edgeRel _).symm h')) hn₂.2 hn₁.2 (fun h' ↦ hx₄ (.inr h'))
      (fun h' ↦ hx₄ (.inl h')) (fun k hk hd ↦ (hnd₁₂ k hk hd).symm) _ _ ⟨h₂, h₂m, h₂l⟩
      ⟨h₁, h₁m, h₁l⟩
    refine ⟨N, f, x, P, hIn, hVia, hx, hside1 N f x hside, hP, ?_,
      fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
    · rw [hD.1, Multiset.pair_comm]
      congr 3
      omega
    · have hE := hD.2 ⟨⟨⟨τ₁, Quotient.mk _ j₁⟩, hm₁⟩, hn₁⟩ j₁ rfl ((M₀.edgeRel _).refl j₁)
      rw [edgeIndex_mk]
      exact hE
  · -- Base II.1.P: cells `E₁ ⊔ E₂` and the dangling `E₄` above `u`, `Ã = A₀` above `v`
    set gl : Fin d → Bool := fun k ↦ decide (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k) with hgl
    have hgl_iff : ∀ i k, gl i = gl k ↔ ((M₀.edgeRel τ₁ j₁ i ∨ M₀.edgeRel τ₁ j₂ i) ↔
        (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)) := by
      intro i k
      simp only [hgl, decide_eq_decide]
    have hg1 : ∀ k, gl j₁ = gl k ↔ (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k) := fun k ↦
      (hgl_iff j₁ k).trans ⟨fun h' ↦ h'.mp (.inl ((M₀.edgeRel _).refl j₁)),
        fun h' ↦ ⟨fun _ ↦ h', fun _ ↦ .inl ((M₀.edgeRel _).refl j₁)⟩⟩
    have hg4 : ∀ k, gl x₄ = gl k ↔ ¬ (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k) := fun k ↦
      (hgl_iff x₄ k).trans ⟨fun h' h'' ↦ hx₄ (h'.mpr h''), fun h' ↦ ⟨fun h'' ↦ absurd h'' hx₄,
        fun h'' ↦ absurd h'' h'⟩⟩
    have hdead : ∀ k ∈ A, gl x₄ = gl k → ∀ k' ∈ A, gl k = gl k' →
        M₀.graph.IsDanglingEdge ⟨τ₁, Quotient.mk _ k'⟩ := fun k _ h4k k' hk' hkk' ↦
      hdang k' hk' ((hg4 k').mp (h4k.trans hkk'))
    obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD, -⟩ := exists_usplit_member (i₀ := i₀) L hM
      h hg hH h13 hI hw hcm₀ hch₀ hrout hndA gl
      (fun i _ j hij ↦ (hgl_iff i j).mpr ⟨fun h' ↦ h'.imp (fun h'' ↦ (M₀.edgeRel _).trans h'' hij)
        fun h'' ↦ (M₀.edgeRel _).trans h'' hij, fun h' ↦ h'.imp
          (fun h'' ↦ (M₀.edgeRel _).trans h'' ((M₀.edgeRel _).symm hij))
          fun h'' ↦ (M₀.edgeRel _).trans h'' ((M₀.edgeRel _).symm hij)⟩)
      (by
        have : 2 ≤ (gl '' A).ncard := hbool2 (fun k ↦ M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)
          j₁ x₄ hj₁ hx₄A (.inl ((M₀.edgeRel _).refl j₁)) hx₄
        change 3 ≤ (gl '' A).ncard + (Quotient.mk (M₀.edgeRel τ₃) '' A).ncard
        omega)
      ⟨j₁, hj₁, by
        have hsub : ({Quotient.mk _ j₁, Quotient.mk _ j₂} : Set (Quotient (M₀.edgeRel τ₁))) ⊆
            Quotient.mk (M₀.edgeRel τ₁) '' {j | j ∈ A ∧ gl j₁ = gl j} := by
          rintro _ (rfl | rfl)
          · exact ⟨j₁, ⟨hj₁, rfl⟩, rfl⟩
          · exact ⟨j₂, ⟨hj₂, (hg1 j₂).mpr (.inr ((M₀.edgeRel _).refl j₂))⟩, rfl⟩
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rwa [Set.ncard_pair fun h' ↦ h12 (Quotient.exact h')] at this⟩
      (fun i hi h2 ↦ by
        by_cases hi12 : M₀.edgeRel τ₁ j₁ i ∨ M₀.edgeRel τ₁ j₂ i
        · exact ⟨j₁, hj₁, ((hg1 i).mpr hi12).symm, hn₁.2⟩
        · have h1 : {j | j ∈ A ∧ gl i = gl j} = {k | k ∈ A ∧
              ¬ (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)} := Set.ext fun k ↦
            and_congr_right fun _ ↦ (show gl i = gl x₄ from
              ((hg4 i).mpr hi12).symm) ▸ hg4 k
          rw [h1] at h2
          omega)
      hj₃ hn₃.2
      (fun i hi ↦ by
        by_cases hi12 : M₀.edgeRel τ₁ j₁ i ∨ M₀.edgeRel τ₁ j₂ i
        · refine .inr (.inl ⟨hdivb, fun k hk ↦ ?_⟩)
          by_cases hk12 : M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k
          · exact .inl (((hg1 i).mpr hi12).symm.trans ((hg1 k).mpr hk12))
          · exact .inr (hdead k hk ((hg4 k).mpr hk12))
        · refine .inr (.inr ⟨fun k hk hik ↦ hdead i hi ((hg4 i).mpr hi12) k hk hik, ?_⟩)
          have h1 : {j | j ∈ A ∧ gl i = gl j} = {k | k ∈ A ∧
              ¬ (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)} := Set.ext fun k ↦
            and_congr_right fun _ ↦ (show gl i = gl x₄ from
              ((hg4 i).mpr hi12).symm) ▸ hg4 k
          rw [h1]
          omega)
      {j₁} (by simpa using hj₁)
      (fun k hk hnd' ↦ by
        by_cases hk12 : M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k
        · exact ⟨j₁, by simp, ((hg1 k).mpr hk12).symm⟩
        · exact absurd (hdead k hk ((hg4 k).mpr hk12)) hnd')
      (fun k hk k' hk' _ ↦ by rw [Finset.mem_singleton] at hk hk'; rw [hk, hk'])
      (by simp) (fun _ ↦ ℓ ⟨⟨τ₃, Quotient.mk _ j₃⟩, hm₃⟩)
      (fun k hk ↦ by
        rw [Finset.mem_singleton] at hk
        rw [hk]
        refine .inr ⟨hdivb, fun k' hk' ↦ ?_, h₃, h₃m, h₃l⟩
        by_cases hk12 : M₀.edgeRel τ₁ j₁ k' ∨ M₀.edgeRel τ₁ j₂ k'
        · exact .inl ((hg1 k').mpr hk12)
        · exact .inr (hdead k' hk' ((hg4 k').mpr hk12)))
    refine ⟨N, f, x, P, hIn, hVia, hx, hside1 N f x hside, hP, ?_,
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    rw [hD]
    have h1 : {j | j ∈ A ∧ gl j₁ = gl j} = {k | k ∈ A ∧
        (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)} :=
      Set.ext fun k ↦ and_congr_right fun _ ↦ hg1 k
    simp only [Finset.singleton_val, Multiset.map_singleton]
    change {(({j | j ∈ A ∧ gl j₁ = gl j}).ncard, ℓ ⟨⟨τ₃, Quotient.mk _ j₃⟩, hm₃⟩)} = _
    rw [h1, hsep12]

/-- DV19, §6.7, Case {w2-r2-nd3-P} (E, L3922–4021, Figure 35): the three listed pictures occur,
Base II.2.1.P (`Ã` above `v`, cells `E₁ ⊔ E₄` and `E₂` above `u`), Base II.2.2.P (cells `E₁` and
`E₂ ⊔ E₄`) and Base II.1.P (cells `E₁ ⊔ E₂` and the dangling `E₄`), all with side
`{φ₀(e₁)}`. -/
theorem R2.P.exists_member (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hP' : M₀.edgeIndex e₃.val = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val + 1)
    (τ : ℕ) (D : Multiset (ℕ × Fin m))
    (hτD : (τ = 1 ∧ D = {(M₀.edgeIndex e₁.val + 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)})
      ∨ (τ = 1 ∧ D = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val + 1, ℓ e₂.val)})
      ∨ (τ = 1 ∧ D = {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        (N.side f x ∩ W4.edgesAt t u).ncard = τ ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D := by
  rcases hτD with h' | h' | h'
  · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.P.exists_member_sel h huv hM hg hH hw A₀
      hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hP' 0 τ D (.inl ⟨rfl, h'⟩)
    exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.P.exists_member_sel h huv hM hg hH hw A₀
      hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hP' 1 τ D (.inr (.inl ⟨rfl, h'⟩))
    exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.P.exists_member_sel h huv hM hg hH hw A₀
      hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hP' 2 τ D (.inr (.inr ⟨rfl, h'⟩))
    exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6⟩

/-- DV19, §6.7, Case {w2-r2-nd2-P} (E, L4034–4082, Figure 36): the listed picture occurs, Base II
with side `{φ₀(e₂)}`, cells `A₀ ∖ {x₄}` and `{x₄}` above `u` (`x₄` a sheet of a dangling edge
above `φ₀(e₂)`) and `A₀` above `v`; the picture is `{(k₂ + 1, ℓ₂)}`. -/
theorem R2.Nd2P.exists_member (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 2)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ : M₀.graph.ndEdges A₀.val)
    (hφ : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hk : M₀.edgeIndex e₃.val = M₀.edgeIndex e₂.val + 2)
    (τ : ℕ) (D : Multiset (ℕ × Fin m))
    (hτD : (τ = 1 ∧ D = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        (N.side f x ∩ W4.edgesAt t u).ncard = τ ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D := by
  classical
  have hcmM := hM.isChangeMinimal
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 2 := by
    have hC := h.change_add_degree huv hg hcmM
    rw [hw] at hC
    push_cast at hC
    omega
  have hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ (contractVertex {t.val} u).val →
      M₀.toDTMorphism.IsChangeMinimalAt y := fun y hy ↦
    h.isChangeMinimalAt_of_ne huv hcmM fun h' ↦ hy (congrArg Subtype.val h')
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₂.prop.2 (hd.2 _ e₂.prop.1)
  obtain ⟨⟨x, c⟩, hAm⟩ := A₀
  change x = contractVertex {t.val} u at hA₀
  subst hA₀
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  obtain ⟨⟨⟨τ₂, c₂⟩, hm₂⟩, hn₂⟩ := e₂
  obtain ⟨⟨⟨τ₃, c₃⟩, hm₃⟩, hn₃⟩ := e₃
  obtain ⟨j₂, rfl⟩ := Quotient.exists_rep c₂
  obtain ⟨j₃, rfl⟩ := Quotient.exists_rep c₃
  change τ₂ ≠ τ₃ at hφ
  obtain ⟨hτ₂w, hj₂A⟩ := mem_wClass_of_graph_inc (hw := hwV) hn₂.1
  obtain ⟨hτ₃w, hj₃A⟩ := mem_wClass_of_graph_inc (hw := hwV) hn₃.1
  have hj₂ : j₂ ∈ wClass M₀ hwV i₀ := hj₂A j₂ ((M₀.edgeRel _).refl j₂)
  have hj₃ : j₃ ∈ wClass M₀ hwV i₀ := hj₃A j₃ ((M₀.edgeRel _).refl j₃)
  obtain ⟨hne23, hset, hF⟩ := mem_of_ndDegree_two (hw := hwV) hn₂ hn₃ hφ hnd
  have hI := inc_iff_of_degree_two hw hτ₂w hτ₃w hφ
  have hrout : ∀ i ∉ wClass M₀ hwV i₀,
      M₀.toDTMorphism.r ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ ≤ 1 := by
    intro i hi
    have hne : (⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, hAm⟩ : V(M₀.graph)) ≠
        ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ := fun h' ↦
      hi (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).2))
    have := r_add_r_le_change M₀ hne rfl
    change _ + _ ≤ M₀.toDTMorphism.change (contractVertex {t.val} u) at this
    rw [hch₀, hr] at this
    omega
  -- sizes: `|A₀| = k₃ = k₂ + 2`
  have hr2 := DTMorphism.r_eq_of_ndEdges_eq_pair _ hdng₀
    (A := ⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, hAm⟩) hne23 hset
  rw [hr] at hr2
  change (2 : ℤ) = 2 * (M₀.vertexIndex ⟨_, hAm⟩ : ℤ) - M₀.edgeIndex ⟨_, hm₂⟩ -
    M₀.edgeIndex ⟨_, hm₃⟩ at hr2
  rw [M₀.vertexIndex_mk, edgeIndex_mk, edgeIndex_mk] at hr2
  rw [edgeIndex_mk, edgeIndex_mk] at hk
  rw [edgeIndex_mk] at hτD
  change (2 : ℤ) = 2 * ((wClass M₀ hwV i₀).ncard : ℤ) - _ - _ at hr2
  set A := wClass M₀ hwV i₀ with hAdef
  have hA3 : A.ncard = {k | M₀.edgeRel τ₃ j₃ k}.ncard := by omega
  have hE₃ : {k | M₀.edgeRel τ₃ j₃ k} = A :=
    Set.eq_of_subset_of_ncard_le (fun k hk ↦ hj₃A k hk) hA3.le (Set.toFinite _)
  have hsep2 : {k | k ∈ A ∧ M₀.edgeRel τ₂ j₂ k} = {k | M₀.edgeRel τ₂ j₂ k} :=
    Set.ext fun k ↦ ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hj₂A k h', h'⟩⟩
  have hc2 := ncard_sep_add_ncard_sep_not A (fun k ↦ M₀.edgeRel τ₂ j₂ k)
  rw [hsep2] at hc2
  -- the dangling sheet `x₄` outside `E₂`
  obtain ⟨x₄, hx₄A, hx₄⟩ : ∃ x₄ ∈ A, ¬ M₀.edgeRel τ₂ j₂ x₄ := by
    by_contra hno
    push Not at hno
    have : {k | k ∈ A ∧ ¬ M₀.edgeRel τ₂ j₂ k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k hk ↦ hk.2 (hno k hk.1)
    rw [this, Set.ncard_empty] at hc2
    omega
  have hdang : ∀ k ∈ A, ¬ M₀.edgeRel τ₂ j₂ k →
      M₀.graph.IsDanglingEdge ⟨τ₂, Quotient.mk _ k⟩ := fun k hk hk2 ↦ by
    by_contra hd
    rcases hF τ₂ k hτ₂w hk hd with ⟨-, h'⟩ | ⟨h', -⟩
    · exact hk2 h'
    · exact hφ h'
  have hx₄1 : ∀ j, M₀.edgeRel τ₂ x₄ j ↔ j = x₄ := by
    have h1 : {j | M₀.edgeRel τ₂ x₄ j}.ncard ≤ 1 := by
      by_contra h2
      exact not_isDanglingEdge_of_two_le hdng₀ τ₂ x₄ (by omega) (hdang x₄ hx₄A hx₄)
    intro j
    refine ⟨fun hj ↦ ?_, fun hj ↦ hj ▸ (M₀.edgeRel _).refl x₄⟩
    exact (Set.ncard_le_one (Set.toFinite _)).mp h1 j hj x₄ ((M₀.edgeRel _).refl x₄)
  obtain ⟨x₁, hx₁A, hx₁, hx₁4⟩ : ∃ x₁ ∈ A, ¬ M₀.edgeRel τ₂ j₂ x₁ ∧ x₁ ≠ x₄ := by
    by_contra hno
    push Not at hno
    have hsub : {k | k ∈ A ∧ ¬ M₀.edgeRel τ₂ j₂ k} ⊆ {x₄} := fun k hk ↦ hno k hk.1 hk.2
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_singleton] at this
    omega
  have hj24 : j₂ ≠ x₄ := fun h' ↦ hx₄ (h' ▸ (M₀.edgeRel _).refl j₂)
  set gl : Fin d → Bool := fun k ↦ decide (k = x₄) with hgl
  have hgl_iff : ∀ i k, gl i = gl k ↔ (i = x₄ ↔ k = x₄) := by
    intro i k
    simp only [hgl, decide_eq_decide]
  have hg2 : ∀ k, gl j₂ = gl k ↔ k ≠ x₄ := fun k ↦
    (hgl_iff j₂ k).trans ⟨fun h' h'' ↦ hj24 (h'.mpr h''), fun h' ↦ ⟨fun h'' ↦ absurd h'' hj24,
      fun h'' ↦ absurd h'' h'⟩⟩
  have hg4 : ∀ k, gl x₄ = gl k ↔ k = x₄ := fun k ↦
    (hgl_iff x₄ k).trans ⟨fun h' ↦ h'.mp rfl, fun h' ↦ ⟨fun _ ↦ h', fun _ ↦ rfl⟩⟩
  have hcls : ∀ i, gl i = gl j₂ ∨ gl i = gl x₄ := fun i ↦ by
    by_cases hi : i = x₄
    · exact .inr ((hg4 i).mpr hi).symm
    · exact .inl ((hg2 i).mpr hi).symm
  have hcl1 : 1 ≤ (Quotient.mk (M₀.edgeRel τ₃) '' A).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, j₃, hj₃, rfl⟩
  have hbool : 2 ≤ (gl '' A).ncard := by
    have hsub : ({true, false} : Set Bool) ⊆ gl '' A := by
      rintro _ (rfl | rfl)
      · exact ⟨x₄, hx₄A, by simp [hgl]⟩
      · exact ⟨j₂, hj₂, by simp [hgl, hj24]⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair (by decide)] at this
  have hsep4 : {k | k ∈ A ∧ k = x₄} = {x₄} :=
    Set.ext fun k ↦ ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h' ▸ hx₄A, h'⟩⟩
  have hc4 := ncard_sep_add_ncard_sep_not A (fun k ↦ k = x₄)
  rw [hsep4, Set.ncard_singleton] at hc4
  obtain ⟨h₁, h₁m, h₁l⟩ := hℓ _ hn₂ j₂ rfl
  obtain ⟨rfl, rfl⟩ := hτD
  obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD, -⟩ := exists_usplit_member (i₀ := i₀) L hM
    h hg hH hφ hI hw hcm₀ hch₀ hrout hndA gl
    (fun i _ j hij ↦ (hgl_iff i j).mpr ⟨fun h' ↦ ((hx₄1 j).mp (h' ▸ hij)),
      fun h' ↦ ((hx₄1 i).mp (h' ▸ (M₀.edgeRel _).symm hij))⟩)
    (by
      change 3 ≤ (gl '' A).ncard + (Quotient.mk (M₀.edgeRel τ₃) '' A).ncard
      omega)
    ⟨j₂, hj₂, by
      have hsub : ({Quotient.mk _ j₂, Quotient.mk _ x₁} : Set (Quotient (M₀.edgeRel τ₂))) ⊆
          Quotient.mk (M₀.edgeRel τ₂) '' {j | j ∈ A ∧ gl j₂ = gl j} := by
        rintro _ (rfl | rfl)
        · exact ⟨j₂, ⟨hj₂, rfl⟩, rfl⟩
        · exact ⟨x₁, ⟨hx₁A, (hg2 x₁).mpr hx₁4⟩, rfl⟩
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_pair fun h' ↦ hx₁ (Quotient.exact h')] at this⟩
    (fun i hi h2 ↦ by
      rcases hcls i with h' | h'
      · exact ⟨j₂, hj₂, h', hn₂.2⟩
      · have h1 : {j | j ∈ A ∧ gl i = gl j} = {x₄} := Set.ext fun k ↦
          ⟨fun hk ↦ (hg4 k).mp (h'.symm.trans hk.2), fun hk ↦ ⟨hk ▸ hx₄A,
            h'.trans ((hg4 k).mpr hk)⟩⟩
        change 2 ≤ {j | j ∈ A ∧ gl i = gl j}.ncard at h2
        rw [h1, Set.ncard_singleton] at h2
        omega)
    hj₃ hn₃.2
    (fun i hi ↦ by
      rcases hcls i with h' | h'
      · refine .inl ⟨j₂, hj₂, h', hn₂.2, fun k hk hik ↦ ?_⟩
        by_cases hk2 : M₀.edgeRel τ₂ j₂ k
        · exact .inl hk2
        · exact .inr (hdang k hk hk2)
      · refine .inr (.inr ⟨fun k hk hik ↦ ?_, ?_⟩)
        · have := (hg4 k).mp (h'.symm.trans hik)
          subst this
          exact hdang k hk hx₄
        · have h1 : {j | j ∈ A ∧ gl i = gl j} = {x₄} := Set.ext fun k ↦
            ⟨fun hk ↦ (hg4 k).mp (h'.symm.trans hk.2), fun hk ↦ ⟨hk ▸ hx₄A,
              h'.trans ((hg4 k).mpr hk)⟩⟩
          change {j | j ∈ A ∧ gl i = gl j}.ncard = 1
          rw [h1, Set.ncard_singleton])
    {j₂} (by simpa using hj₂)
    (fun k hk hnd' ↦ by
      rcases hcls k with h' | h'
      · exact ⟨j₂, by simp, h'⟩
      · refine absurd (fun k' hk' hkk' ↦ ?_) hnd'
        have := (hg4 k').mp (h'.symm.trans hkk')
        subst this
        exact hdang k' hk' hx₄)
    (fun k hk k' hk' _ ↦ by rw [Finset.mem_singleton] at hk hk'; rw [hk, hk'])
    (by simp) (fun _ ↦ ℓ ⟨⟨τ₂, Quotient.mk _ j₂⟩, hm₂⟩)
    (fun k hk ↦ by
      rw [Finset.mem_singleton] at hk
      rw [hk]
      refine .inl ⟨j₂, hj₂, rfl, hn₂.2, fun k' hk' _ ↦ ?_, h₁, h₁m, h₁l⟩
      by_cases hk2 : M₀.edgeRel τ₂ j₂ k'
      · exact .inl hk2
      · exact .inr (hdang k' hk' hk2))
  refine ⟨N, f, x, P, hIn, hVia, hx, ?_, hP, ?_⟩
  · change (N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w}).ncard = 1
    rw [hside, Set.ncard_singleton]
  · rw [hD]
    simp only [Finset.singleton_val, Multiset.map_singleton]
    have h1 : {j | j ∈ A ∧ gl j₂ = gl j} = {k | k ∈ A ∧ ¬ k = x₄} :=
      Set.ext fun k ↦ and_congr_right fun _ ↦ hg2 k
    change {(({j | j ∈ A ∧ gl j₂ = gl j}).ncard, ℓ ⟨⟨τ₂, Quotient.mk _ j₂⟩, hm₂⟩)} = _
    rw [h1]
    congr 3
    omega

/-- DV19, §6.7, Case {w2-r2-nd3-M} (E), with the base selected by `sel` and the facts of the
picture that tell I.a from I.b and II.2.1.M from II.2.2.M when the labels agree (for the U row): the
members of Base I, on `T_∅` with side `∅`: I.a if
`k₁ = 1` (picture `{(1, ℓ₁), (1, ℓ₁)}`) and I.b if `k₂ = 1` (`{(1, ℓ₂), (1, ℓ₂)}`); and of Base II,
on `T₂` with side `{φ₀(e₁)}`: II.1.M (`{(k₁ + k₂, ℓ₃)}`), II.2.1.M if `k₁ ≥ 2`
(`{(k₁ - 1, ℓ₁), (k₂, ℓ₂)}`) and II.2.2.M if `k₂ ≥ 2` (`{(k₁, ℓ₁), (k₂ - 1, ℓ₂)}`). -/
theorem R2.M.exists_member_sel (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (sel : Fin 5) (τ : ℕ) (D : Multiset (ℕ × Fin m))
    (hD : (sel = 0 ∧ τ = 0 ∧ M₀.edgeIndex e₁.val = 1 ∧ D = {(1, ℓ e₁.val), (1, ℓ e₁.val)}) ∨
      (sel = 1 ∧ τ = 0 ∧ M₀.edgeIndex e₂.val = 1 ∧ D = {(1, ℓ e₂.val), (1, ℓ e₂.val)}) ∨
      (sel = 2 ∧ τ = 1 ∧ D = {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}) ∨
      (sel = 3 ∧ τ = 1 ∧ 2 ≤ M₀.edgeIndex e₁.val ∧
        D = {(M₀.edgeIndex e₁.val - 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)}) ∨
      (sel = 4 ∧ τ = 1 ∧ 2 ≤ M₀.edgeIndex e₂.val ∧
        D = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        (N.side f x ∩ W4.edgesAt t u).ncard = τ ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D ∧
        (sel = 0 → P.attach e₁ ≠ P.attach e₃) ∧ (sel = 1 → P.attach e₂ ≠ P.attach e₃) ∧
        (sel = 3 → P.edgesAt (P.attach e₂) = {(M₀.edgeIndex e₂.val, ℓ e₂.val)}) ∧
        (sel = 4 → P.edgesAt (P.attach e₁) = {(M₀.edgeIndex e₁.val, ℓ e₁.val)}) := by
  classical
  have hcmM := hM.isChangeMinimal
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 2 := by
    have hC := h.change_add_degree huv hg hcmM
    rw [hw] at hC
    push_cast at hC
    omega
  have hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ (contractVertex {t.val} u).val →
      M₀.toDTMorphism.IsChangeMinimalAt y := fun y hy ↦
    h.isChangeMinimalAt_of_ne huv hcmM fun h' ↦ hy (congrArg Subtype.val h')
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₁.prop.2 (hd.2 _ e₁.prop.1)
  obtain ⟨⟨x, c⟩, hAm⟩ := A₀
  change x = contractVertex {t.val} u at hA₀
  subst hA₀
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  obtain ⟨⟨⟨τ₁, c₁⟩, hm₁⟩, hn₁⟩ := e₁
  obtain ⟨⟨⟨τ₂, c₂⟩, hm₂⟩, hn₂⟩ := e₂
  obtain ⟨⟨⟨τ₃, c₃⟩, hm₃⟩, hn₃⟩ := e₃
  obtain ⟨j₁, rfl⟩ := Quotient.exists_rep c₁
  obtain ⟨j₂, rfl⟩ := Quotient.exists_rep c₂
  obtain ⟨j₃, rfl⟩ := Quotient.exists_rep c₃
  change τ₁ = τ₂ ∧ τ₂ ≠ τ₃ at hφ
  obtain ⟨rfl, h13⟩ := hφ
  have h12 : ¬ M₀.edgeRel τ₁ j₁ j₂ := fun h' ↦ he.1 (Subtype.ext (Subtype.ext
    (congrArg (Sigma.mk τ₁) (Quotient.sound h'))))
  obtain ⟨hτ₁w, hj₁A⟩ := mem_wClass_of_graph_inc (hw := hwV) hn₁.1
  obtain ⟨-, hj₂A⟩ := mem_wClass_of_graph_inc (hw := hwV) hn₂.1
  obtain ⟨hτ₃w, hj₃A⟩ := mem_wClass_of_graph_inc (hw := hwV) hn₃.1
  have hj₁ : j₁ ∈ wClass M₀ hwV i₀ := hj₁A j₁ ((M₀.edgeRel _).refl j₁)
  have hj₂ : j₂ ∈ wClass M₀ hwV i₀ := hj₂A j₂ ((M₀.edgeRel _).refl j₂)
  have hj₃ : j₃ ∈ wClass M₀ hwV i₀ := hj₃A j₃ ((M₀.edgeRel _).refl j₃)
  have hF := mem_of_ndDegree_three (hw := hwV) hn₁ hn₂ hn₃ h12 h13 hnd
  have hI := inc_iff_of_degree_two hw hτ₁w hτ₃w h13
  have hrout : ∀ i ∉ wClass M₀ hwV i₀,
      M₀.toDTMorphism.r ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ ≤ 1 := by
    intro i hi
    have hne : (⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, hAm⟩ : V(M₀.graph)) ≠
        ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ := fun h' ↦
      hi (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).2))
    have := r_add_r_le_change M₀ hne rfl
    change _ + _ ≤ M₀.toDTMorphism.change (contractVertex {t.val} u) at this
    rw [hch₀, hr] at this
    omega
  -- sizes: `|A₀| = k₁ + k₂ = k₃ + 1`
  obtain ⟨hne12, hne3, hset⟩ := ndEdges_eq_three (hw := hwV) hn₁ hn₂ hn₃ h12 h13 hnd
  have hr3 := DTMorphism.r_eq_of_ndEdges_eq_triple _ hdng₀
    (A := ⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, hAm⟩) hne12 (hne3 j₁ j₃) (hne3 j₂ j₃) hset
  rw [hr] at hr3
  change (2 : ℤ) = 1 + 2 * (M₀.vertexIndex ⟨_, hAm⟩ : ℤ) - M₀.edgeIndex ⟨_, hm₁⟩ -
    M₀.edgeIndex ⟨_, hm₂⟩ - M₀.edgeIndex ⟨_, hm₃⟩ at hr3
  rw [M₀.vertexIndex_mk, edgeIndex_mk, edgeIndex_mk, edgeIndex_mk] at hr3
  change (2 : ℤ) = 1 + 2 * ((wClass M₀ hwV i₀).ncard : ℤ) - _ - _ - _ at hr3
  rw [edgeIndex_mk, edgeIndex_mk, edgeIndex_mk] at hM'
  rw [edgeIndex_mk, edgeIndex_mk] at hD
  set A := wClass M₀ hwV i₀ with hAdef
  set k₁ := {k | M₀.edgeRel τ₁ j₁ k}.ncard with hk₁
  set k₂ := {k | M₀.edgeRel τ₁ j₂ k}.ncard with hk₂
  have hE₁A : ∀ k, M₀.edgeRel τ₁ j₁ k → k ∈ A := fun k hk ↦ hj₁A k hk
  have hE₂A : ∀ k, M₀.edgeRel τ₁ j₂ k → k ∈ A := fun k hk ↦ hj₂A k hk
  have hdisj : ∀ k, M₀.edgeRel τ₁ j₁ k → ¬ M₀.edgeRel τ₁ j₂ k := fun k h1 h2 ↦
    h12 ((M₀.edgeRel _).trans h1 ((M₀.edgeRel _).symm h2))
  have hsep12 : {k | k ∈ A ∧ (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)}.ncard = k₁ + k₂ := by
    rw [show {k | k ∈ A ∧ (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)} =
        {k | M₀.edgeRel τ₁ j₁ k} ∪ {k | M₀.edgeRel τ₁ j₂ k} from Set.ext fun k ↦
      ⟨fun h' ↦ h'.2, fun h' ↦ h'.elim (fun h1 ↦ ⟨hE₁A k h1, .inl h1⟩)
        fun h2 ↦ ⟨hE₂A k h2, .inr h2⟩⟩]
    exact Set.ncard_union_eq (Set.disjoint_left.mpr fun k h1 h2 ↦ hdisj k h1 h2)
      (Set.toFinite _) (Set.toFinite _)
  have hc12 := ncard_sep_add_ncard_sep_not A (fun k ↦ M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)
  rw [hsep12] at hc12
  have hcovA : ∀ k ∈ A, M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k := by
    have h0 : {k | k ∈ A ∧ ¬ (M₀.edgeRel τ₁ j₁ k ∨ M₀.edgeRel τ₁ j₂ k)}.ncard = 0 := by omega
    rw [Set.ncard_eq_zero (Set.toFinite _)] at h0
    intro k hk
    by_contra hk'
    exact (Set.eq_empty_iff_forall_notMem.mp h0) k ⟨hk, hk'⟩
  have hsep3 : {k | k ∈ A ∧ M₀.edgeRel τ₃ j₃ k} = {k | M₀.edgeRel τ₃ j₃ k} :=
    Set.ext fun k ↦ ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hj₃A k h', h'⟩⟩
  have hc3 := ncard_sep_add_ncard_sep_not A (fun k ↦ M₀.edgeRel τ₃ j₃ k)
  rw [hsep3] at hc3
  obtain ⟨x₄, hx₄⟩ : ∃ x₄, {k | k ∈ A ∧ ¬ M₀.edgeRel τ₃ j₃ k} = {x₄} :=
    Set.ncard_eq_one.mp (by omega)
  have hx₄A : x₄ ∈ A := ((Set.ext_iff.mp hx₄ x₄).mpr rfl).1
  have hx₄3 : ¬ M₀.edgeRel τ₃ j₃ x₄ := ((Set.ext_iff.mp hx₄ x₄).mpr rfl).2
  have hcovB : ∀ k ∈ A, M₀.edgeRel τ₃ j₃ k ∨ k = x₄ := fun k hk ↦ by
    by_cases hk3 : M₀.edgeRel τ₃ j₃ k
    · exact .inl hk3
    · exact .inr ((Set.ext_iff.mp hx₄ k).mp ⟨hk, hk3⟩)
  have hd₄ : M₀.graph.IsDanglingEdge ⟨τ₃, Quotient.mk _ x₄⟩ := by
    by_contra hd
    rcases hF τ₃ x₄ hτ₃w hx₄A hd with ⟨h', -⟩ | ⟨-, h'⟩
    · exact h13 h'.symm
    · exact hx₄3 h'
  have hside1 : ∀ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {τ₁} →
      (N.side f x ∩ W4.edgesAt t u).ncard = 1 := fun N f x hs ↦ by
    change (N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w}).ncard = 1
    rw [hs, Set.ncard_singleton]
  obtain ⟨h₁, h₁m, h₁l⟩ := hℓ _ hn₁ j₁ rfl
  obtain ⟨h₂, h₂m, h₂l⟩ := hℓ _ hn₂ j₂ rfl
  obtain ⟨h₃, h₃m, h₃l⟩ := hℓ _ hn₃ j₃ rfl
  -- a second sheet in `E₁` (resp. `E₂`) when `k₁ ≥ 2` (resp. `k₂ ≥ 2`)
  have hsecond : ∀ j : Fin d, 2 ≤ {k | M₀.edgeRel τ₁ j k}.ncard → ∃ z, M₀.edgeRel τ₁ j z ∧ z ≠ j :=
    fun j h2 ↦ by
      by_contra hno
      push Not at hno
      have : {k | M₀.edgeRel τ₁ j k} ⊆ {j} := fun k hk ↦ hno k hk
      have := Set.ncard_le_ncard this (Set.toFinite _)
      rw [Set.ncard_singleton] at this
      omega
  have hside0 : ∀ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = ∅ →
      (N.side f x ∩ W4.edgesAt t u).ncard = 0 := fun N f x hs ↦ by
    change (N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w}).ncard = 0
    rw [hs, Set.ncard_empty]
  have hsingle : ∀ j : Fin d, {k | M₀.edgeRel τ₁ j k}.ncard = 1 → ∀ k, M₀.edgeRel τ₁ j k → k = j :=
    fun j h1 k hk ↦ (Set.ncard_le_one (Set.toFinite _)).mp h1.le k hk j ((M₀.edgeRel _).refl j)
  have hj3x : j₃ ≠ x₄ := fun h' ↦ hx₄3 (h' ▸ (M₀.edgeRel _).refl j₃)
  rcases hD with ⟨rfl, rfl, hk1, rfl⟩ | ⟨rfl, rfl, hk2, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, h2, rfl⟩ | ⟨rfl, rfl, h2, rfl⟩
  · -- Base I.a: side `∅`, the cell `{j₂, j₁}` above `u`
    obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD⟩ := exists_leaf_member_of (i₀ := i₀) L hM h
      hg hH hAm hndA h13 hI hw hcm₀ hch₀ hdng₀ hrout hj₂ hj₁ hx₄A
      (fun h' ↦ h12 ((M₀.edgeRel _).symm h'))
      (fun k hk ↦ (hcovA k hk).symm.imp id fun h' ↦ hsingle j₁ hk1 k h') hn₂.2 hn₁.2 hd₄
      ⟨h₁, h₁m, h₁l⟩
    refine ⟨N, f, x, P, hIn, hVia, hx, hside0 N f x hside, hP, hD.1, fun _ h' ↦ ?_,
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    exact ((hD.2 _ _ τ₁ τ₃ j₁ j₃ rfl rfl hτ₁w hτ₃w hj₁ hj₃).mp h' |>.mp (.inl ⟨rfl, rfl⟩)).elim
      (fun h'' ↦ h13 h''.1.symm) fun h'' ↦ hj3x h''.2
  · -- Base I.b: side `∅`, the cell `{j₁, j₂}` above `u`
    obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD⟩ := exists_leaf_member_of (i₀ := i₀) L hM h
      hg hH hAm hndA h13 hI hw hcm₀ hch₀ hdng₀ hrout hj₁ hj₂ hx₄A h12
      (fun k hk ↦ (hcovA k hk).imp id fun h' ↦ hsingle j₂ hk2 k h') hn₁.2 hn₂.2 hd₄
      ⟨h₂, h₂m, h₂l⟩
    refine ⟨N, f, x, P, hIn, hVia, hx, hside0 N f x hside, hP, hD.1,
      fun h ↦ absurd h (by decide), fun _ h' ↦ ?_, fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide)⟩
    exact ((hD.2 _ _ τ₁ τ₃ j₂ j₃ rfl rfl hτ₁w hτ₃w hj₂ hj₃).mp h' |>.mp (.inl ⟨rfl, rfl⟩)).elim
      (fun h'' ↦ h13 h''.1.symm) fun h'' ↦ hj3x h''.2
  · -- Base II.1.M: `A₀` whole on both sides
    have hcl2 : 2 ≤ (Quotient.mk (M₀.edgeRel τ₁) '' A).ncard := by
      have hsub : ({Quotient.mk _ j₁, Quotient.mk _ j₂} : Set (Quotient (M₀.edgeRel τ₁))) ⊆
          Quotient.mk (M₀.edgeRel τ₁) '' A := by
        rintro _ (rfl | rfl)
        exacts [⟨j₁, hj₁, rfl⟩, ⟨j₂, hj₂, rfl⟩]
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_pair fun h' ↦ h12 (Quotient.exact h')] at this
    have hcl2b : 2 ≤ (Quotient.mk (M₀.edgeRel τ₃) '' A).ncard := by
      have hsub : ({Quotient.mk _ j₃, Quotient.mk _ x₄} : Set (Quotient (M₀.edgeRel τ₃))) ⊆
          Quotient.mk (M₀.edgeRel τ₃) '' A := by
        rintro _ (rfl | rfl)
        exacts [⟨j₃, hj₃, rfl⟩, ⟨x₄, hx₄A, rfl⟩]
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_pair fun h' ↦ hx₄3 (Quotient.exact h')] at this
    obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD⟩ := exists_whole_member (i₀ := i₀) L hM h hg
      hH h13 hI hw hcm₀ hch₀ hrout hcl2 (.inl hcl2b) hndA hj₁ hn₁.2 hj₃ hn₃.2
      (fun k hk ↦ (hcovB k hk).imp id fun h' ↦ by rw [h']; exact hd₄) (.inl ⟨h₃, h₃m, h₃l⟩)
    refine ⟨N, f, x, P, hIn, hVia, hx, hside1 N f x hside, hP, ?_,
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide)⟩
    rw [hD]
    congr 3
    change A.ncard = k₁ + k₂
    omega
  · -- Base II.2.1.M
    obtain ⟨z, hz₁, hzj⟩ := hsecond j₁ h2
    obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD⟩ := exists_mm_member_of (i₀ := i₀) L hM h
      hg hH hAm hndA h13 hI hw hcm₀ hch₀ hdng₀ hrout hj₁ hj₂ hj₃ hx₄A (hE₁A z hz₁) hn₁.2 hn₂.2
      hn₃.2 hd₄ h12 hcovA hcovB hz₁ hzj ⟨h₁, h₁m, h₁l⟩ ⟨h₂, h₂m, h₂l⟩
    refine ⟨N, f, x, P, hIn, hVia, hx, hside1 N f x hside, hP, hD.1,
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ ?_,
      fun h ↦ absurd h (by decide)⟩
    have hE := hD.2 ⟨⟨⟨τ₁, Quotient.mk _ j₂⟩, hm₂⟩, hn₂⟩ j₂ rfl ((M₀.edgeRel _).refl j₂)
    rw [edgeIndex_mk]
    exact hE
  · -- Base II.2.2.M
    obtain ⟨z, hz₂, hzj⟩ := hsecond j₂ h2
    obtain ⟨N, f, x, P, hIn, hVia, hx, hside, hP, hD⟩ := exists_mm_member_of (i₀ := i₀) L hM h
      hg hH hAm hndA h13 hI hw hcm₀ hch₀ hdng₀ hrout hj₂ hj₁ hj₃ hx₄A (hE₂A z hz₂) hn₂.2 hn₁.2
      hn₃.2 hd₄ (fun h' ↦ h12 ((M₀.edgeRel _).symm h')) (fun k hk ↦ (hcovA k hk).symm) hcovB
      hz₂ hzj ⟨h₂, h₂m, h₂l⟩ ⟨h₁, h₁m, h₁l⟩
    refine ⟨N, f, x, P, hIn, hVia, hx, hside1 N f x hside, hP,
      hD.1.trans (Multiset.pair_comm _ _), fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
    have hE := hD.2 ⟨⟨⟨τ₁, Quotient.mk _ j₁⟩, hm₁⟩, hn₁⟩ j₁ rfl ((M₀.edgeRel _).refl j₁)
    rw [edgeIndex_mk]
    exact hE

/-- DV19, §6.7, Case {w2-r2-nd3-M} (E): the members of Base I, on `T_∅` with side `∅`: I.a if
`k₁ = 1` (picture `{(1, ℓ₁), (1, ℓ₁)}`) and I.b if `k₂ = 1` (`{(1, ℓ₂), (1, ℓ₂)}`); and of Base II,
on `T₂` with side `{φ₀(e₁)}`: II.1.M (`{(k₁ + k₂, ℓ₃)}`), II.2.1.M if `k₁ ≥ 2`
(`{(k₁ - 1, ℓ₁), (k₂, ℓ₂)}`) and II.2.2.M if `k₂ ≥ 2` (`{(k₁, ℓ₁), (k₂ - 1, ℓ₂)}`). -/
theorem R2.M.exists_member (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (τ : ℕ) (D : Multiset (ℕ × Fin m))
    (hD : (τ = 0 ∧ M₀.edgeIndex e₁.val = 1 ∧ D = {(1, ℓ e₁.val), (1, ℓ e₁.val)}) ∨
      (τ = 0 ∧ M₀.edgeIndex e₂.val = 1 ∧ D = {(1, ℓ e₂.val), (1, ℓ e₂.val)}) ∨
      (τ = 1 ∧ D = {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}) ∨
      (τ = 1 ∧ 2 ≤ M₀.edgeIndex e₁.val ∧
        D = {(M₀.edgeIndex e₁.val - 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)}) ∨
      (τ = 1 ∧ 2 ≤ M₀.edgeIndex e₂.val ∧
        D = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        (N.side f x ∩ W4.edgesAt t u).ncard = τ ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D := by
  rcases hD with h' | h' | h' | h' | h'
  · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.M.exists_member_sel h huv hM hg hH hw A₀
      hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 0 τ D (.inl ⟨rfl, h'⟩)
    exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.M.exists_member_sel h huv hM hg hH hw A₀
      hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 1 τ D (.inr (.inl ⟨rfl, h'⟩))
    exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.M.exists_member_sel h huv hM hg hH hw A₀
      hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 2 τ D (.inr (.inr (.inl ⟨rfl, h'⟩)))
    exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.M.exists_member_sel h huv hM hg hH hw A₀
      hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 3 τ D (.inr (.inr (.inr (.inl ⟨rfl, h'⟩))))
    exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.M.exists_member_sel h huv hM hg hH hw A₀
      hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 4 τ D (.inr (.inr (.inr (.inr ⟨rfl, h'⟩))))
    exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6⟩

/-- DV19, §6.7, Case {w2-r2-nd3-M-kk} (E, L3812–3917, Figure 34): the three listed pictures occur,
Base II.2.1.M, II.2.2.M and II.1.M (`R2.M.exists_member`). -/
theorem R2.Mkk.exists_member (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : 2 ≤ M₀.edgeIndex e₁.val ∧ 2 ≤ M₀.edgeIndex e₂.val)
    (τ : ℕ) (D : Multiset (ℕ × Fin m))
    (hτD : (τ = 1 ∧ D = {(M₀.edgeIndex e₁.val - 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)})
      ∨ (τ = 1 ∧ D = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)})
      ∨ (τ = 1 ∧ D = {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        (N.side f x ∩ W4.edgesAt t u).ncard = τ ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D := by
  rcases hτD with ⟨hτ, hD⟩ | ⟨hτ, hD⟩ | ⟨hτ, hD⟩
  · exact R2.M.exists_member h huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' τ D
      (.inr (.inr (.inr (.inl ⟨hτ, hk.1, hD⟩))))
  · exact R2.M.exists_member h huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' τ D
      (.inr (.inr (.inr (.inr ⟨hτ, hk.2, hD⟩))))
  · exact R2.M.exists_member h huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' τ D
      (.inr (.inr (.inl ⟨hτ, hD⟩)))

/-- DV19, §6.7, Case {w2-r2-nd3-M-11} (E, L3617–3709, Figure 32): the three listed pictures occur,
Base I.a, I.b (side `∅`) and II.1.M (`R2.M.exists_member`). -/
theorem R2.M11.exists_member (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : M₀.edgeIndex e₁.val = 1 ∧ M₀.edgeIndex e₂.val = 1)
    (τ : ℕ) (D : Multiset (ℕ × Fin m))
    (hτD : (τ = 0 ∧ D = {(1, ℓ e₁.val), (1, ℓ e₁.val)})
      ∨ (τ = 0 ∧ D = {(1, ℓ e₂.val), (1, ℓ e₂.val)})
      ∨ (τ = 1 ∧ D = {(2, ℓ e₃.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        (N.side f x ∩ W4.edgesAt t u).ncard = τ ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D := by
  refine R2.M.exists_member h huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' τ D ?_
  rcases hτD with ⟨hτ, hD⟩ | ⟨hτ, hD⟩ | ⟨hτ, hD⟩
  · exact .inl ⟨hτ, hk.1, hD⟩
  · exact .inr (.inl ⟨hτ, hk.2, hD⟩)
  · refine .inr (.inr (.inl ⟨hτ, ?_⟩))
    rw [hD, hk.1, hk.2]

/-- DV19, §6.7, Case {w2-r2-nd3-M-1k} (E, L3714–3807, Figure 33): the three listed pictures occur,
Base I.a (side `∅`), II.2.2.M and II.1.M (`R2.M.exists_member`). -/
theorem R2.M1k.exists_member (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : M₀.edgeIndex e₁.val = 1 ∧ 2 ≤ M₀.edgeIndex e₂.val)
    (τ : ℕ) (D : Multiset (ℕ × Fin m))
    (hτD : (τ = 0 ∧ D = {(1, ℓ e₁.val), (1, ℓ e₁.val)})
      ∨ (τ = 1 ∧ D = {(1, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)})
      ∨ (τ = 1 ∧ D = {(M₀.edgeIndex e₂.val + 1, ℓ e₃.val)})) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        (N.side f x ∩ W4.edgesAt t u).ncard = τ ∧ N.HasPictureVia f A₀ P ∧ P.edgeData = D := by
  refine R2.M.exists_member h huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' τ D ?_
  rcases hτD with ⟨hτ, hD⟩ | ⟨hτ, hD⟩ | ⟨hτ, hD⟩
  · exact .inl ⟨hτ, hk.1, hD⟩
  · refine .inr (.inr (.inr (.inr ⟨hτ, hk.2, ?_⟩)))
    rw [hD, hk.1]
  · refine .inr (.inr (.inl ⟨hτ, ?_⟩))
    rw [hD, hk.1, add_comm]

end R2Members

end W2

section Examples

/-- `leafMerge` sends `jy` to `jx`. -/
example : W2.leafMerge (3 : Fin 5) 1 1 = 3 := by decide

/-- `leafMerge` fixes the other sheets. -/
example : W2.leafMerge (3 : Fin 5) 1 4 = 4 := by decide

/-- Degenerate: `leafMerge j j` is the identity. -/
example (j k : Fin 4) : W2.leafMerge j j k = k := by
  unfold W2.leafMerge
  split_ifs with h
  · exact h.symm
  · rfl

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} {w : α}
  {hw : w ∈ V(T₀)} {i₀ : Fin d} [T₀.Loopless] [Finite E(T₀)] {aE bE : E(T₀)} {hab : aE ≠ bE}
  {hI : ∀ e : E(T₀), T₀.Inc e.val w ↔ e = aE ∨ e = bE} {hdeg : T₀.degree w = 2} {jx jy : Fin d}
  {hjx : jx ∈ W3.wClass M₀ hw i₀} {hxy : jx ≠ jy}
  {hsing : ∀ e : E(T₀), T₀.Inc e.val w → ∀ k, M₀.edgeRel e jy k → k = jy}

/-- `leafRegrowSetoids`: above `u` the sheets `jx`, `jy` form one cell. -/
example (hjy : jy ∈ W3.wClass M₀ hw i₀) :
    (W2.leafRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hxy hsing).ru jx jy :=
  (W2.leaf_ru_iff hjy).mpr (.inr (.inl ⟨rfl, rfl⟩))

/-- `leafRegrowSetoids`: above `t₁` two different sheets are never glued. -/
example {i k : Fin d} (hik : i ≠ k) :
    ¬ (W2.leafRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hxy hsing).rt i k :=
  fun h ↦ hik (W2.leaf_rt_iff.mp h)

end Examples

end GluingDatum

end DV19
