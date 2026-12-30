/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.UniqueBuilder
public import DV19.PartII.PictureUnique

/-!
# Equal pictures at the vertices with `r₀ = 0` (Var26, §5)

Above a non-dangling vertex `c` of `G₀` over `w₀` with `r₀(c) = 0` and `nd(c) ≤ 3`, the picture of
a member is fixed by its side at `w₀` ({aux-r0}, `DV19.GluingDatum.IsLimit.aux_r0_nd2`,
`DV19.GluingDatum.IsLimit.aux_r0_nd3`), up to the direction in which the path is read. So two
members with the same side have one picture there
(`DV19.GluingDatum.CompatibleMember.exists_hasPictureVia_of_side_eq`): what the uniqueness of
members (`DV19.GluingDatum.CompatibleMember.sameBranchVia_of_pictures`) needs off the 4-valent
vertex.

## Main statements

* `DV19.GluingDatum.CompatibleMember.HasPictureVia.reverse`.
* `DV19.GluingDatum.LocalPicture.eq_or_eq_reverse_of_length_eq_one`,
  `DV19.GluingDatum.LocalPicture.eq_of_length_eq_zero`.
* `DV19.GluingDatum.CompatibleMember.attach_eq_attach_iff`: in a picture with one edge, two edges
  of `G₀` share a vertex exactly when they share a side.
* `DV19.GluingDatum.CompatibleMember.exists_hasPictureVia_of_side_eq`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {m : ℕ}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A₀ : V(M₀.graph)}

namespace LocalPicture

/-- Two pictures with one edge whose attachments agree, directly or reversed, and whose sizes and
labels agree, are equal or reverses of each other. -/
theorem eq_or_eq_reverse_of_length_eq_one {P P' : LocalPicture M₀ A₀ m} (h1 : P.length = 1)
    (h1' : P'.length = 1)
    (hatt : (∀ z, (P'.attach z).val = (P.attach z).val) ∨
      ∀ z, (P'.attach z).val = 1 - (P.attach z).val)
    (hvs : ∀ z, P'.vertexSize (P'.attach z) = P.vertexSize (P.attach z))
    (hsurj : ∀ k, ∃ z, P.attach z = k)
    (hes : ∀ i i', P'.edgeSize i' = P.edgeSize i)
    (hel : ∀ i i', P'.edgeLabel i' = P.edgeLabel i) : P' = P ∨ P' = P.reverse := by
  obtain ⟨n, vs, es, el, att⟩ := P
  obtain ⟨n', vs', es', el', att'⟩ := P'
  simp only at h1 h1'
  subst h1 h1'
  simp only at hatt hvs hsurj hes hel
  rcases hatt with hatt | hatt
  · left
    simp only [LocalPicture.mk.injEq, heq_eq_eq, true_and]
    refine ⟨funext fun k ↦ ?_, funext fun i ↦ hes i i, funext fun i ↦ hel i i,
      funext fun z ↦ Fin.ext (hatt z)⟩
    obtain ⟨z, rfl⟩ := hsurj k
    rw [← hvs z, show att' z = att z from Fin.ext (hatt z)]
  · right
    simp only [reverse, LocalPicture.mk.injEq, heq_eq_eq, true_and]
    refine ⟨funext fun k ↦ ?_, funext fun i ↦ hes _ i, funext fun i ↦ hel _ i,
      funext fun z ↦ Fin.ext ?_⟩
    · obtain ⟨z, hz⟩ := hsurj k.rev
      have hk : att' z = k := by
        refine Fin.ext ?_
        rw [hatt z, hz, Fin.val_rev]
        omega
      rw [← hk, hvs z, hz, hk]
    · rw [hatt z, Fin.val_rev]
      omega

/-- Two pictures with no edge and the same size of their vertex are equal. -/
theorem eq_of_length_eq_zero {P P' : LocalPicture M₀ A₀ m} (h0 : P.length = 0)
    (h0' : P'.length = 0) (hvs : P'.vertexSize ⟨0, by omega⟩ = P.vertexSize ⟨0, by omega⟩) :
    P' = P := by
  obtain ⟨n, vs, es, el, att⟩ := P
  obtain ⟨n', vs', es', el', att'⟩ := P'
  simp only at h0 h0'
  subst h0 h0'
  simp only [LocalPicture.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun k ↦ ?_, funext fun i ↦ i.elim0, funext fun i ↦ i.elim0,
    funext fun z ↦ Fin.ext (by omega)⟩
  rw [show k = ⟨0, by omega⟩ from Fin.ext (by omega)]
  exact hvs

end LocalPicture

/-- Two functions to `{0, 1}` with the same fibres agree or are complementary. -/
theorem eq_or_eq_one_sub_of_iff {X : Type*} (a a' : X → ℕ) (ha : ∀ z, a z < 2)
    (ha' : ∀ z, a' z < 2) (z₀ : X) (h : ∀ z, a z = a z₀ ↔ a' z = a' z₀) :
    (∀ z, a' z = a z) ∨ ∀ z, a' z = 1 - a z := by
  by_cases h₀ : a' z₀ = a z₀
  · refine .inl fun z ↦ ?_
    have := ha z; have := ha' z; have := ha z₀; have := ha' z₀
    by_cases hz : a z = a z₀
    · have := (h z).mp hz; omega
    · have : a' z ≠ a' z₀ := fun h' ↦ hz ((h z).mpr h'); omega
  · refine .inr fun z ↦ ?_
    have := ha z; have := ha' z; have := ha z₀; have := ha' z₀
    by_cases hz : a z = a z₀
    · have := (h z).mp hz; omega
    · have : a' z ≠ a' z₀ := fun h' ↦ hz ((h z).mpr h'); omega

namespace CompatibleMember

variable {M : GluingDatum T d} {L : M.Labelling m m}

/-- A picture read backwards is a picture: list the vertices and edges in the other order. -/
theorem HasPictureVia.reverse {N : CompatibleMember L M₀} {f : M₀.Iso N.limit}
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    N.HasPictureVia f A₀ P.reverse := by
  obtain ⟨B, e, hB, he, hBr, her, hl, hvs, hes, hlab, hatt⟩ := hP
  refine ⟨fun i ↦ B i.rev, fun i ↦ e i.rev, hB.comp Fin.rev_injective,
    he.comp Fin.rev_injective, fun A ↦ ?_, fun z ↦ ?_, fun i ↦ ?_, fun i ↦ hvs i.rev,
    fun i ↦ hes i.rev, fun i ↦ hlab i.rev, fun x s j hsj ↦ ?_⟩
  · rw [← hBr]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦
      ⟨i.rev, (congrArg B (Fin.rev_rev (n := P.length + 1) i)).trans hi⟩⟩
  · rw [← her]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦
      ⟨i.rev, (congrArg e (Fin.rev_rev (n := P.length) i)).trans hi⟩⟩
  · change N.datum.graph.IsLink (e i.rev).val (B i.castSucc.rev).val (B i.succ.rev).val
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact (hl i.rev).symm
  · have := hatt x s j hsj
    change N.datum.graph.Inc _ (B (P.attach x).rev.rev).val
    rwa [Fin.rev_rev]

section Sides

variable [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] {g : ℤ}

omit [Fintype E(T)] in
/-- In a picture with one edge above `A₀` over `w₀`, an edge `z` of `G₀` at `A₀` is attached to the
first vertex exactly when the first vertex lies over `x` as `z`'s side does. -/
theorem attach_eq_castSucc_iff (h : M₀.IsLimit M) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hg : M₀.graph.genus = M.graph.genus)
    (hcm : M.toDTMorphism.IsChangeMinimal) {N : CompatibleMember L M₀}
    (hcmN : N.datum.toDTMorphism.IsChangeMinimal) {f : M₀.Iso N.limit} {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    {P : LocalPicture M₀ A₀ m} {B : Fin (P.length + 1) → V(N.datum.graph)}
    {e : Fin P.length → E(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (her : ∀ z, z ∈ Set.range e ↔ z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge z.val)
    (hl : ∀ i, N.datum.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hatt : ∀ (z : M₀.graph.ndEdges A₀.val) (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
      f.graphEdge z.val.val = ⟨s, Quotient.mk _ j⟩ →
      N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ (B (P.attach z)).val)
    (i₀ : Fin P.length) (h1 : P.length = 1) (z : M₀.graph.ndEdges A₀.val) :
    P.attach z = i₀.castSucc ↔
      ((B i₀.castSucc).val.1 = x ↔ M₀.toDTMorphism.edgeMap z.val ∈ N.side f x) := by
  have hz := W4.fst_eq_iff_mem_side h huv hg hcm N hcmN f hxy hA₀
    ((hBr _).mp ⟨P.attach z, rfl⟩).1 z.prop.1 (hatt z)
  have hsucc := fst_succ_eq_iff hxy her hl i₀
  have hcases : P.attach z = i₀.castSucc ∨ P.attach z = i₀.succ := by
    have := (P.attach z).isLt
    rcases Nat.lt_succ_iff_lt_or_eq.mp this with h' | h'
    · left; exact Fin.ext (by simp; omega)
    · right; exact Fin.ext (by simp; omega)
  have hne : i₀.succ ≠ i₀.castSucc := fun h' ↦ by
    have := congrArg Fin.val h'
    simp at this
  rcases hcases with h' | h'
  · rw [h'] at hz
    exact iff_of_true h' hz
  · rw [h'] at hz
    refine iff_of_false (fun h'' ↦ hne (h'.symm.trans h'')) ?_
    rw [← hz, hsucc]
    tauto

omit [Fintype E(T)] in
/-- In a picture with one edge, two edges of `G₀` at `A₀` are attached to one vertex exactly when
they lie on one side. -/
theorem attach_eq_attach_iff (h : M₀.IsLimit M) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hg : M₀.graph.genus = M.graph.genus)
    (hcm : M.toDTMorphism.IsChangeMinimal) {N : CompatibleMember L M₀}
    (hcmN : N.datum.toDTMorphism.IsChangeMinimal) {f : M₀.Iso N.limit} {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    {P : LocalPicture M₀ A₀ m} {B : Fin (P.length + 1) → V(N.datum.graph)}
    {e : Fin P.length → E(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (her : ∀ z, z ∈ Set.range e ↔ z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge z.val)
    (hl : ∀ i, N.datum.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hatt : ∀ (z : M₀.graph.ndEdges A₀.val) (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
      f.graphEdge z.val.val = ⟨s, Quotient.mk _ j⟩ →
      N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ (B (P.attach z)).val)
    (h1 : P.length = 1) (a b : M₀.graph.ndEdges A₀.val) :
    P.attach a = P.attach b ↔ (M₀.toDTMorphism.edgeMap a.val ∈ N.side f x ↔
      M₀.toDTMorphism.edgeMap b.val ∈ N.side f x) := by
  set i₀ : Fin P.length := ⟨0, by omega⟩
  have ha := attach_eq_castSucc_iff h huv hg hcm hcmN hxy hA₀ hBr her hl hatt i₀ h1 a
  have hb := attach_eq_castSucc_iff h huv hg hcm hcmN hxy hA₀ hBr her hl hatt i₀ h1 b
  have hcases : ∀ z, P.attach z = i₀.castSucc ∨ P.attach z = i₀.succ := fun z ↦ by
    have := (P.attach z).isLt
    rcases Nat.lt_succ_iff_lt_or_eq.mp this with h' | h'
    · left; exact Fin.ext (by rw [Fin.val_castSucc]; change _ = 0; omega)
    · right; exact Fin.ext (by rw [Fin.val_succ]; change _ = 0 + 1; omega)
  have hne : i₀.succ ≠ i₀.castSucc := fun h' ↦ by
    have := congrArg Fin.val h'
    simp at this
  rcases hcases a with h₁ | h₁ <;> rcases hcases b with h₂ | h₂
  · rw [h₁, h₂]
    have := ha.mp h₁; have := hb.mp h₂
    tauto
  · rw [h₁, h₂]
    have := ha.mp h₁
    have : ¬ _ := fun h' ↦ hne (h₂.symm.trans (hb.mpr h'))
    refine ⟨fun h' ↦ absurd h' hne.symm, fun h' ↦ ?_⟩
    tauto
  · rw [h₁, h₂]
    have := hb.mp h₂
    have : ¬ _ := fun h' ↦ hne (h₁.symm.trans (ha.mpr h'))
    refine ⟨fun h' ↦ absurd h' hne, fun h' ↦ ?_⟩
    tauto
  · rw [h₁, h₂]
    have : ¬ _ := fun h' ↦ hne (h₁.symm.trans (ha.mpr h'))
    have : ¬ _ := fun h' ↦ hne (h₂.symm.trans (hb.mpr h'))
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    tauto

/-- Var26, §5 (DV19, {aux-r0}): above a non-dangling vertex `c` over `w₀` with `r₀(c) = 0` and
`nd(c) ≤ 3`, two members with the same side have one picture. It has at most one edge
(`aux_r0_nd2`, `aux_r0_nd3`), its sizes and label are read off `G₀` and `H(M)`, and the side puts
each edge of `G₀` at `c` at one end; the two pictures agree up to the direction of the path. -/
theorem exists_hasPictureVia_of_side_eq (h : M₀.IsLimit M) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    {N N' : CompatibleMember L M₀} (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (f' : M₀.Iso N'.limit) (hf : CompatibleVia L N.labelling f)
    (hf' : CompatibleVia L N'.labelling f')
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    {x' y' : V(N'.tree)} (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val)
    (hS : N.side f x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u)
    {c : V(M₀.graph)} (hcW : M₀.toDTMorphism.vertexMap c = contractVertex {t.val} u)
    (hnd : ¬ M₀.graph.IsDanglingVertex c.val) (hr : M₀.toDTMorphism.r c = 0)
    (hnd₃ : M₀.graph.ndDegree c.val ≤ 3) :
    ∃ P : LocalPicture M₀ c m, N.HasPictureVia f c P ∧ N'.HasPictureVia f' c P := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hcmN := hN.1.2.2.1
  have hcmN' := hN'.1.2.2.1
  obtain ⟨P, hP⟩ := exists_hasPictureVia hM hg c hnd N hN f
  obtain ⟨P', hP'⟩ := exists_hasPictureVia hM hg c hnd N' hN' f'
  suffices key : P' = P ∨ P' = P.reverse by
    rcases key with hk | hk
    · exact ⟨P, hP, hk ▸ hP'⟩
    · refine ⟨P, hP, ?_⟩
      have := hP'.reverse
      rwa [hk, LocalPicture.reverse_reverse] at this
  -- the sides of the edges at `c` agree
  have hW : ∀ z : M₀.graph.ndEdges c.val,
      M₀.toDTMorphism.edgeMap z.val ∈ W4.edgesAt t u := fun z ↦ by
    have := M₀.toDTMorphism.map_inc (x := c) z.prop.1
    rw [hcW] at this
    exact this
  have hin : ∀ z : M₀.graph.ndEdges c.val, M₀.toDTMorphism.edgeMap z.val ∈ N.side f x ↔
      M₀.toDTMorphism.edgeMap z.val ∈ N'.side f' x' := fun z ↦
    ⟨fun hm ↦ (show _ ∈ N'.side f' x' ∩ W4.edgesAt t u from hS ▸ ⟨hm, hW z⟩).1,
      fun hm ↦ (show _ ∈ N.side f x ∩ W4.edgesAt t u from hS.symm ▸ ⟨hm, hW z⟩).1⟩
  have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph c.prop hnd
  obtain ⟨z₀, hz₀⟩ : (M₀.graph.ndEdges c.val).Nonempty := by
    rw [ndDegree_eq_ncard_ndEdges] at h2
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  -- the pictures of one edge: attachments agree up to the direction
  obtain ⟨B, e, -, -, hBr, her, hl, -, -, -, hatt⟩ := id hP
  obtain ⟨B', e', -, -, hBr', her', hl', -, -, -, hatt'⟩ := id hP'
  have hor : P.length = 1 → P'.length = 1 → (∀ z, (P'.attach z).val = (P.attach z).val) ∨
      ∀ z, (P'.attach z).val = 1 - (P.attach z).val := fun h1 h1' ↦
    eq_or_eq_one_sub_of_iff (fun z ↦ (P.attach z).val) (fun z ↦ (P'.attach z).val)
      (fun z ↦ by have := (P.attach z).isLt; omega)
      (fun z ↦ by have := (P'.attach z).isLt; omega) ⟨z₀, hz₀⟩ fun z ↦ by
        simp only [Fin.val_inj]
        rw [attach_eq_attach_iff h huv hg hcmM hcmN hxy hcW hBr her hl hatt h1,
          attach_eq_attach_iff h huv hg hcmM hcmN' hxy' hcW hBr' her' hl' hatt' h1', hin, hin]
  -- the labels: the edge of `H(M)` of an edge at `c`
  have hlab_eq : ∀ (h₁ h₂ : E(combinatorialType M.graph)) (ε : Σ s : E(T), Quotient (M.edgeRel s)),
      ε ∈ h₁.val → ε ∈ h₂.val → h₁ = h₂ := fun h₁ h₂ ε e1 e2 ↦
    Subtype.ext ((val_eq_chain_of_mem e1).trans (val_eq_chain_of_mem e2).symm)
  have htwo : ∀ (n : ℕ) (_ : n = 1) (a b k : Fin (n + 1)), a ≠ b → k = a ∨ k = b := by
    intro n hn a b k hab
    have := k.isLt; have := a.isLt; have := b.isLt
    have hab' : a.val ≠ b.val := fun h' ↦ hab (Fin.ext h')
    rcases (show k.val = a.val ∨ k.val = b.val by omega) with h' | h'
    · exact .inl (Fin.ext h')
    · exact .inr (Fin.ext h')
  obtain ⟨j₀, hj₀⟩ := Quotient.exists_rep z₀.val.2
  rcases (show M₀.graph.ndDegree c.val = 2 ∨ M₀.graph.ndDegree c.val = 3 by omega) with hd2 | hd3
  · -- {aux-r0-nd2}
    obtain ⟨hle1, hlen0, hvs, hes, hlab⟩ :=
      IsLimit.aux_r0_nd2 h huv hM hg c hcW hr hd2 N hN f hf hP
    obtain ⟨hle1', hlen0', hvs', hes', hlab'⟩ :=
      IsLimit.aux_r0_nd2 h huv hM hg c hcW hr hd2 N' hN' f' hf' hP'
    have hone : ∀ (N₁ : CompatibleMember L M₀) (_ : N₁.datum.toDTMorphism.IsChangeMinimal)
        (f₁ : M₀.Iso N₁.limit) {x₁ y₁ : V(N₁.tree)},
        N₁.tree.IsLink N₁.edge.val x₁.val y₁.val →
        ((∃ z : V(N₁.tree), N₁.tree.Inc N₁.edge.val z.val ∧
          ∀ e ∈ M₀.graph.ndEdges c.val, M₀.toDTMorphism.edgeMap e ∈ N₁.side f₁ z) ↔
        ((∀ z : M₀.graph.ndEdges c.val, M₀.toDTMorphism.edgeMap z.val ∈ N₁.side f₁ x₁) ∨
          ∀ z : M₀.graph.ndEdges c.val, M₀.toDTMorphism.edgeMap z.val ∉ N₁.side f₁ x₁)) := by
      intro N₁ hN₁ f₁ x₁ y₁ hl₁
      constructor
      · rintro ⟨z, hz, hall⟩
        rcases hz.eq_or_eq_of_isLink hl₁ with hzx | hzy
        · obtain rfl : z = x₁ := Subtype.ext hzx
          exact .inl fun e ↦ hall e.val e.prop
        · obtain rfl : z = y₁ := Subtype.ext hzy
          exact .inr fun e ↦ (N₁.mem_side_iff_not_mem_side h huv hg hcmM hN₁ f₁ hl₁
            (hW e)).mp (hall e.val e.prop)
      · rintro (hall | hall)
        · exact ⟨x₁, hl₁.inc_left, fun e he ↦ hall ⟨e, he⟩⟩
        · exact ⟨y₁, hl₁.inc_right, fun e he ↦ (N₁.mem_side_iff_not_mem_side h huv hg hcmM hN₁
            f₁ hl₁ (hW ⟨e, he⟩)).mpr (hall ⟨e, he⟩)⟩
    have hlen : P.length = 0 ↔ P'.length = 0 := by
      rw [hlen0, hlen0', hone N hcmN f hxy, hone N' hcmN' f' hxy']
      simp only [hin]
    by_cases h0 : P.length = 0
    · exact .inl (LocalPicture.eq_of_length_eq_zero h0 (hlen.mp h0) (by rw [hvs, hvs']))
    · have h1 : P.length = 1 := by omega
      have h1' : P'.length = 1 := by
        have := hlen.not.mp h0
        omega
      have hdiff : ∃ z₁ z₂ : M₀.graph.ndEdges c.val,
          M₀.toDTMorphism.edgeMap z₁.val ∈ N.side f x ∧
            M₀.toDTMorphism.edgeMap z₂.val ∉ N.side f x := by
        have h' := (hone N hcmN f hxy).not.mp fun h'' ↦ h0 (hlen0.mpr h'')
        push Not at h'
        obtain ⟨⟨z₂, hz₂⟩, ⟨z₁, hz₁⟩⟩ := h'
        exact ⟨z₁, z₂, hz₁, hz₂⟩
      refine LocalPicture.eq_or_eq_reverse_of_length_eq_one h1 h1' (hor h1 h1')
        (fun z ↦ by rw [hvs, hvs']) (fun k ↦ ?_) (fun i i' ↦ by rw [hes, hes']) (fun i i' ↦ ?_)
      · obtain ⟨z₁, z₂, hz₁, hz₂⟩ := hdiff
        have hne : P.attach z₁ ≠ P.attach z₂ := fun h' ↦
          hz₂ (((attach_eq_attach_iff h huv hg hcmM hcmN hxy hcW hBr her hl hatt h1 z₁ z₂).mp
            h').mp hz₁)
        rcases htwo _ h1 _ _ k hne with hk | hk
        · exact ⟨z₁, hk.symm⟩
        · exact ⟨z₂, hk.symm⟩
      · obtain ⟨h₁, hm₁, hl₁⟩ := hlab i z₀ hz₀ j₀ hj₀
        obtain ⟨h₂, hm₂, hl₂⟩ := hlab' i' z₀ hz₀ j₀ hj₀
        rw [← hl₁, ← hl₂, hlab_eq h₁ h₂ _ hm₁ hm₂]
  · -- {aux-r0-nd3}
    obtain ⟨eα, -, h1, hne, -, hes, hvsα, hvso, hlab⟩ :=
      IsLimit.aux_r0_nd3 h huv hM hg c hcW hr hd3 N hN f hf hP
    obtain ⟨eα', -, h1', hne', -, hes', hvsα', hvso', hlab'⟩ :=
      IsLimit.aux_r0_nd3 h huv hM hg c hcW hr hd3 N' hN' f' hf' hP'
    have hsA := attach_eq_attach_iff h huv hg hcmM hcmN hxy hcW hBr her hl hatt h1
    have hsA' := attach_eq_attach_iff h huv hg hcmM hcmN' hxy' hcW hBr' her' hl' hatt' h1'
    have hnc : (M₀.graph.ndEdges c.val).ncard = 3 := by rw [← ndDegree_eq_ncard_ndEdges, hd3]
    -- the lone edge is the same for both
    have hαα : eα' = eα := by
      by_contra hne₀
      obtain ⟨e₃, he₃α, he₃α'⟩ : ∃ e₃ : M₀.graph.ndEdges c.val, e₃ ≠ eα ∧ e₃ ≠ eα' := by
        by_contra hno
        push Not at hno
        have hsub : M₀.graph.ndEdges c.val ⊆ {eα.val, eα'.val} := fun z hz ↦ by
          by_cases h' : (⟨z, hz⟩ : M₀.graph.ndEdges c.val) = eα
          · exact .inl (congrArg Subtype.val h')
          · exact .inr (Set.mem_singleton_iff.mpr (congrArg Subtype.val (hno _ h')))
        have h3 := Set.ncard_le_ncard hsub (Set.toFinite _)
        have h4 : ({eα.val, eα'.val} : Set E(M₀.graph)).ncard ≤ 2 :=
          (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
        omega
      have a1 := hne eα' hne₀
      have a2 := hne e₃ he₃α
      have a3 := hne' e₃ he₃α'
      rw [Ne, hsA] at a1 a2
      rw [Ne, hsA', ← hin, ← hin] at a3
      tauto
    subst hαα
    obtain ⟨e₂, he₂, hne₂⟩ := Set.exists_ne_of_one_lt_ncard
      (show 1 < (M₀.graph.ndEdges c.val).ncard by omega) eα'.val
    refine LocalPicture.eq_or_eq_reverse_of_length_eq_one h1 h1' (hor h1 h1') (fun z ↦ ?_)
      (fun k ↦ ?_) (fun i i' ↦ by rw [hes, hes']) (fun i i' ↦ ?_)
    · by_cases hz : z = eα'
      · rw [hz, hvsα, hvsα']
      · rw [hvso z hz, hvso' z hz]
    · have hne₂' : (⟨e₂, he₂⟩ : M₀.graph.ndEdges c.val) ≠ eα' := fun h' ↦
        hne₂ (congrArg Subtype.val h')
      rcases htwo _ h1 _ _ k (hne _ hne₂') with hk | hk
      · exact ⟨_, hk.symm⟩
      · exact ⟨_, hk.symm⟩
    · obtain ⟨j₁, hj₁⟩ := Quotient.exists_rep eα'.val.val.2
      obtain ⟨h₁, hm₁, hl₁⟩ := hlab i j₁ hj₁
      obtain ⟨h₂, hm₂, hl₂⟩ := hlab' i' j₁ hj₁
      rw [← hl₁, ← hl₂, hlab_eq h₁ h₂ _ hm₁ hm₂]

end Sides

end CompatibleMember

end GluingDatum

end DV19
