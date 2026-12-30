/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.V3
public import DV19.PartII.PictureR
public import DV19.PartII.MultEq
public import DV19.PartII.FibrePath

/-!
# Part II, Case {v3-nd4}: the C row (Var26, §5.3)

The C row of `PartII/V3`: every member has a listed datum. Moved verbatim from `PartII/V3`
(statement). The E row, which needs the regrowing machinery, is
`DV19.GluingDatum.V3.exists_member_of_listed` in `PartII/V3Slot`.

## Main statements

* `DV19.GluingDatum.V3.exists_listed_of_hasPictureVia`: the member side of the C row (a picture
  of a member, read in one direction, is listed), with `listed_of_sizes_two` (the arithmetic on
  `T_α`) and `eq_picture_none`, `eq_picture_some`.
* `DV19.GluingDatum.V3.members_complete` (C).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace V3

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A : V(M₀.graph)}

/-- The indices other than `3` (the paper's `5`) are those of the three distinct edges of `T₀`. -/
theorem mem_of_ne_three {a : Fin 4} (h : a ≠ 3) : a ∈ ({0, 1, 2} : Set (Fin 4)) := by
  fin_cases a <;> simp_all

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A picture with one edge with the sizes, label and attachments of the member on `T₂` is
`DV19.GluingDatum.V3.picture e none ℓ₁ ℓ`. -/
theorem eq_picture_none {e : Fin 4 ≃ M₀.graph.ndEdges A.val} {ℓ₁ : Fin m} {ℓ : Fin 4 → Fin m}
    {vs : Fin 2 → ℕ} {es : Fin 1 → ℕ} {el : Fin 1 → Fin m}
    {att : M₀.graph.ndEdges A.val → Fin 2}
    (h₀ : vs 0 = M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 3).val) (h₁ : vs 1 = M₀.vertexIndex A)
    (hc : es 0 = M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 3).val) (hl : el 0 = ℓ₁)
    (hatt : ∀ x, att x = 0 ↔ (e.symm x = 0 ∨ e.symm x = 3)) :
    (⟨1, vs, es, el, att⟩ : LocalPicture M₀ A m) = picture e none ℓ₁ ℓ := by
  unfold picture
  congr 1
  · funext i
    fin_cases i
    · exact h₀
    · exact h₁
  · funext i
    fin_cases i
    exact hc
  · funext i
    fin_cases i
    exact hl
  · funext x
    split_ifs with hx
    · exact (hatt x).mpr hx
    · have hne := (hatt x).not.mpr hx
      revert hne
      generalize att x = z
      fin_cases z <;> simp

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A picture with two edges with the sizes, labels and attachments of the member with datum
`(α, δ)` is `DV19.GluingDatum.V3.picture e (some (α, δ)) ℓ₁ ℓ`. -/
theorem eq_picture_some {e : Fin 4 ≃ M₀.graph.ndEdges A.val} {ℓ₁ : Fin m} {ℓ : Fin 4 → Fin m}
    {α δ : Fin 4} {vs : Fin 3 → ℕ} {es : Fin 2 → ℕ} {el : Fin 2 → Fin m}
    {att : M₀.graph.ndEdges A.val → Fin 3}
    (h₀ : vs 0 = M₀.edgeIndex (e δ).val) (h₁ : vs 1 = M₀.edgeIndex (e α).val)
    (h₂ : vs 2 = M₀.vertexIndex A - M₀.edgeIndex (e δ).val)
    (hc₀ : es 0 = M₀.edgeIndex (e δ).val)
    (hc₁ : es 1 = M₀.edgeIndex (e α).val - M₀.edgeIndex (e δ).val)
    (hl₀ : el 0 = ℓ δ) (hl₁ : el 1 = ℓ₁)
    (hatt : ∀ x, (att x = 0 ↔ e.symm x = δ) ∧ (att x = 1 ↔ e.symm x = α)) :
    (⟨2, vs, es, el, att⟩ : LocalPicture M₀ A m) = picture e (some (α, δ)) ℓ₁ ℓ := by
  unfold picture
  congr 1
  · funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · funext i
    fin_cases i
    · exact hc₀
    · exact hc₁
  · funext i
    fin_cases i
    · exact hl₀
    · exact hl₁
  · funext x
    obtain ⟨h0, h1⟩ := hatt x
    split_ifs with hx hx'
    · exact h0.mpr hx
    · exact h1.mpr hx'
    · have := h0.not.mpr hx
      have := h1.not.mpr hx'
      revert this
      revert this
      generalize att x = z
      fin_cases z <;> simp

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Var26, §5.3 (L1500–1517), the arithmetic of the C row on `T_α`. A picture `A′ – A_u – A_v`
(or its reverse) with `e_α` at `A_u`, `e_δ` at the divalent end and the other two at the third
vertex, with `|A_u| = k_α = |e′| + |e₁|`, `|A′| = |e′| = k_δ`, `r = 0` at `A_v` and each edge
at most as large as its ends, is the listed picture of `(α, δ)`. -/
theorem listed_of_sizes_two (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ₁ : Fin m) (ℓ : Fin 4 → Fin m)
    {vs : Fin 3 → ℕ} {es : Fin 2 → ℕ} {el : Fin 2 → Fin m} {att : M₀.graph.ndEdges A.val → Fin 3}
    {iα iδ : Fin 4} (hα12 : iα = 1 ∨ iα = 2) (hδ03 : iδ = 0 ∨ iδ = 3) {b b' : Fin 3}
    {jb jb' : Fin 2}
    (hb : (b = 0 ∧ b' = 2 ∧ jb = 0 ∧ jb' = 1) ∨ (b = 2 ∧ b' = 0 ∧ jb = 1 ∧ jb' = 0))
    (hatt1 : ∀ i, att (e i) = 1 ↔ i = iα) (hattb : ∀ i, att (e i) = b ↔ i = iδ)
    (hattb' : ∀ i, i ≠ iα → i ≠ iδ → att (e i) = b')
    (hsum : M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 1).val + M₀.edgeIndex (e 2).val +
      M₀.edgeIndex (e 3).val = 2 * M₀.vertexIndex A + 1)
    (h₁ : vs 1 = M₀.edgeIndex (e iα).val) (h₁' : es 0 + es 1 = M₀.edgeIndex (e iα).val)
    (hjb : es jb = vs b) (hδb : M₀.edgeIndex (e iδ).val = vs b)
    (hvb' : 2 * vs b' + 1 = es jb' + ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = b'),
      M₀.edgeIndex (e i).val)
    (hkb' : ∀ i, att (e i) = b' → M₀.edgeIndex (e i).val ≤ vs b')
    (hlδ : el jb = ℓ iδ) (hl₁ : el jb' = ℓ₁) :
    some (iα, iδ) ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A) ∧
      ((⟨2, vs, es, el, att⟩ : LocalPicture M₀ A m) = picture e (some (iα, iδ)) ℓ₁ ℓ ∨
        (⟨2, vs, es, el, att⟩ : LocalPicture M₀ A m).reverse =
          picture e (some (iα, iδ)) ℓ₁ ℓ) := by
  have r0 : (0 : Fin 4).rev = 3 := rfl
  have r3 : (3 : Fin 4).rev = 0 := rfl
  have hval : ∀ i, att (e i) = if i = iα then 1 else if i = iδ then b else b' := fun i ↦ by
    split_ifs with h1 h2
    · exact (hatt1 i).mpr h1
    · exact (hattb i).mpr h2
    · exact hattb' i h1 h2
  have hatt'' : ∀ x, (att x = 1 ↔ e.symm x = iα) ∧ (att x = b ↔ e.symm x = iδ) := fun x ↦ by
    obtain ⟨i, rfl⟩ := e.surjective x
    rw [Equiv.symm_apply_apply]
    exact ⟨hatt1 i, hattb i⟩
  have k0 := hkb' 0
  have k1 := hkb' 1
  have k2 := hkb' 2
  have k3 := hkb' 3
  rw [Finset.sum_filter, Fin.sum_univ_four] at hvb'
  rcases hα12 with rfl | rfl <;> rcases hδ03 with rfl | rfl <;>
    rcases hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · simp only [hval, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add,
      IsEmpty.forall_iff, forall_const] at hvb' k0 k1 k2 k3
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨by decide, by simp only [r0, r3]; omega⟩)), ?_⟩
    first
    | exact .inl (eq_picture_some hδb.symm h₁ (by omega) (by omega) (by omega) hlδ hl₁
        fun x ↦ ⟨(hatt'' x).2, (hatt'' x).1⟩)
    | refine .inr (eq_picture_some (vs := fun i ↦ vs i.rev) (es := fun i ↦ es i.rev)
        (el := fun i ↦ el i.rev) (att := fun x ↦ (att x).rev) hδb.symm h₁ (by
          change vs 0 = _; omega) (by change es 1 = _; omega) (by change es 0 = _; omega)
          hlδ hl₁ fun x ↦ ?_)
      obtain ⟨h1, h2⟩ := hatt'' x
      rw [← h1, ← h2]
      constructor <;>
      · generalize att x = z
        fin_cases z <;> decide

section Statements

variable {u v : V(T)}

set_option maxHeartbeats 1000000 in
-- The case analysis (two shapes of path, each with its sizes, labels and sides) is one long
-- proof over a large context (the picture, its witnesses and the edges over the `e i`).
/-- Var26, §5.3 (L1491–1526), the member side of the C row: a picture of a member of `P*(M₀)` at
the 4-valent vertex `A`, read in one of its two directions, is listed. Its vertices have `r ≤ 1`
with `r₀(A) = 1` shared out among them (Prop. 64), so the path has one or two edges. With one
edge, `r = 1` at one end (`∑ k` is odd, (⊞)), whose two edges lie above one edge of `T₀`
(Prop. 57 (r1-nd3)): they are `e₂, e₅`, and the sizes are those on `T₂`. With two edges, the
middle vertex `A_u` has `r = 1` and one edge `e_α`, the end with one edge `e_δ` is divalent with
`r = 0`, and the other end has `e_β, e_γ` above distinct edges: `α ∈ {3, 4}`, `δ ∈ {2, 5}`. -/
theorem exists_listed_of_hasPictureVia (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (he₂₅ : (e 0).val.val.1 = (e 3).val.val.1)
    (he : Set.InjOn (fun i ↦ (e i).val.val.1) {0, 1, 2}) (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (ℓ : Fin 4 → Fin m)
    (hℓ : ∀ i, ∃ hh : E(combinatorialType M.graph), h.edgeOver (e i).val.val ∈ hh.val ∧
      L.source hh = ℓ i) (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) {P : LocalPicture M₀ A m}
    (hP : N.HasPictureVia f A P) :
    ∃ D ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A),
      ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = {(e (indexAtU D)).val.val.1} ∧
        (P = picture e D (L.source h₁) ℓ ∨ P.reverse = picture e D (L.source h₁) ℓ) := by
  classical
  -- `A` is the vertex of Lemma 5.1: above `w₀`, with `r₀(A) = 4 - val w₀ = 1`
  obtain ⟨A₁, hAW, -, hA₁r, hA₁B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A₁ := by
    by_contra hne
    have := (hA₁B A hne).1
    omega
  have hrA : M₀.toDTMorphism.r A = 1 := by rw [hw] at hA₁r; push_cast at hA₁r; omega
  have hsum := sum_edgeIndex huv hM h hg hH hw hA e
  have hrng := range_edge huv hM h hg hH hw hA e
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  obtain ⟨-, hcmN, hdngN, -, h3N⟩ := CompatibleMember.localFacts hM h hg hH N hN
  have hgN := N.genus_limit hM hg hN f
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  obtain ⟨x, y, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  set A' := f.toGraphIso.vertexEquiv A with hA'def
  have hA' : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hAW, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r A' = 1 := by rw [f.r_toGraphIso]; exact hrA
  obtain ⟨n, vs, es, el, att⟩ := P
  obtain ⟨B, ep, hBi, hepi, hBr, her, hlink, hvs, hes, hlab, hatt⟩ := id hP
  change Fin (n + 1) → V(N.datum.graph) at B
  change Fin n → E(N.datum.graph) at ep
  dsimp only at hBr her hlink hvs hes hlab hatt
  have hBfib : ∀ k, (B k).val ∈ V(ndFibre N.limit N.datum A') := fun k ↦ by
    obtain ⟨hc, hd⟩ := (hBr (B k)).mp ⟨k, rfl⟩
    exact ⟨hd, (B k).prop, hc⟩
  have hr0 : ∀ k, 0 ≤ N.datum.toDTMorphism.r (B k) := fun k ↦ N.datum.toDTMorphism.r_nonneg _
  have hpair : ∀ k k', k ≠ k' →
      N.datum.toDTMorphism.r (B k) + N.datum.toDTMorphism.r (B k') ≤ 1 := fun k k' hkk ↦ by
    have := N.isLimit.r_add_r_le_of_contractsTo hxy hgN _ hA' (hBfib k).2.2 (hBfib k').2.2
      fun h' ↦ hkk (hBi h')
    rwa [hrA'] at this
  have hdeg : ∀ k, N.datum.graph.ndDegree (B k).val =
      Multiset.card ((⟨n, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt k) +
        Nat.card {x // att x = k} := fun k ↦
    CompatibleMember.HasPictureVia.ndDegree_eq (P := ⟨n, vs, es, el, att⟩) hgN hBi hepi hBr her
      hlink hatt k
  have hreq := fun k ↦ CompatibleMember.HasPictureVia.r_eq_sum (P := ⟨n, vs, es, el, att⟩) hgN
    hdngN e hBi hepi hBr her hlink hatt hvs hes k
  have hep1 : ∀ j, (ep j).val.1 = N.edge := fun j ↦ ((her (ep j)).mp ⟨j, rfl⟩).1.1
  have hepnd : ∀ j, ¬ N.datum.graph.IsDanglingEdge (ep j).val := fun j ↦
    ((her (ep j)).mp ⟨j, rfl⟩).2
  have hcf : ∀ a, Nat.card {x // att x = a} =
      (Finset.univ.filter fun i ↦ att (e i) = a).card := fun a ↦ by
    rw [← LocalPicture.natCard_attach_eq e (fun i ↦ att (e i)) a]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [Equiv.apply_symm_apply])
  have hfib : ∑ a, (Finset.univ.filter fun i ↦ att (e i) = a).card = 4 := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun i _ ↦ Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  -- not one vertex: it would carry the four edges at `A`
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h0 := hdeg 0
    have hc0 : Multiset.card ((⟨0, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt 0) = 0 := by
      simp [LocalPicture.edgesAt]
    have hc4 : Nat.card {x // att x = 0} = 4 := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ Fin.ext (by omega)), Nat.card_coe_set_eq,
        ← ndDegree_eq_ncard_ndEdges, hA]
    have := h3N (B 0).val
    omega
  -- an inner vertex has `r = 1` and `nd = 3`: two of its edges lie above the contracted edge
  have hinner : ∀ j₀ j₁ : Fin n, j₀.succ = j₁.castSucc → j₀ ≠ j₁ →
      N.datum.toDTMorphism.r (B j₁.castSucc) = 1 ∧
        N.datum.graph.ndDegree (B j₁.castSucc).val = 3 := by
    intro j₀ j₁ hj hne'
    have hne : ep j₀ ≠ ep j₁ := fun h' ↦ hne' (hepi h')
    have hm0 : ep j₀ ∈ {ε ∈ N.datum.graph.ndEdges (B j₁.castSucc).val |
        N.datum.toDTMorphism.edgeMap ε = N.edge} :=
      ⟨⟨by rw [← hj]; exact (hlink j₀).inc_right, hepnd j₀⟩, hep1 j₀⟩
    have hm1 : ep j₁ ∈ {ε ∈ N.datum.graph.ndEdges (B j₁.castSucc).val |
        N.datum.toDTMorphism.edgeMap ε = N.edge} :=
      ⟨⟨(hlink j₁).inc_left, hepnd j₁⟩, hep1 j₁⟩
    have hd := h3N (B j₁.castSucc).val
    have h2 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph
      (B j₁.castSucc).prop (hBfib _).1
    have hl := DTMorphism.ncard_ndEdges_edgeMap_le hcmN hdngN (A := B j₁.castSucc) (by omega)
      N.edge
    have h2le : 2 ≤ {ε ∈ N.datum.graph.ndEdges (B j₁.castSucc).val |
        N.datum.toDTMorphism.edgeMap ε = N.edge}.ncard := by
      rw [← Set.ncard_pair hne]
      exact Set.ncard_le_ncard (by rintro z (rfl | rfl) <;> assumption) (Set.toFinite _)
    have := hpair j₁.castSucc j₀.castSucc fun h' ↦ hne' (Fin.castSucc_injective _ h').symm
    have := hr0 j₀.castSucc
    rcases hl.2 h2le with ⟨h', h''⟩ | ⟨h', -⟩
    · exact ⟨h', h''⟩
    · omega
  have hn3 : n < 3 := by
    by_contra hn
    have a1 := (hinner ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ext rfl) (by simp [Fin.ext_iff])).1
    have a2 := (hinner ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.ext rfl) (by simp [Fin.ext_iff])).1
    have := hpair (Fin.castSucc ⟨1, by omega⟩) (Fin.castSucc ⟨2, by omega⟩) (by simp [Fin.ext_iff])
    omega
  -- the edges of the member over the `e i`
  set NE : M₀.graph.ndEdges A.val → E(N.datum.graph) := fun x ↦
    ⟨N.isLimit.edgeOver (f.toGraphIso.edgeEquiv x.val).val, N.datum.mem_edgeSet_graph' _⟩
    with hNEdef
  have hNEinc : ∀ x, N.datum.graph.Inc (NE x).val (B (att x)).val := by
    rintro ⟨⟨⟨s, c⟩, hsc⟩, hx⟩
    induction c using Quotient.inductionOn with | h j => ?_
    exact hatt ⟨⟨⟨s, Quotient.mk _ j⟩, hsc⟩, hx⟩ (f.tree.edgeEquiv s) (f.edgePerm s j) rfl
  have hNEnd : ∀ x, ¬ N.datum.graph.IsDanglingEdge (NE x).val := fun x hd ↦
    x.prop.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph x.val).mp
      ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
  have hNEt : ∀ x, (NE x).val.1 ≠ N.edge := fun x hE ↦
    (f.tree.edgeEquiv x.val.val.1).prop.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val hE))
  have hNEinj : Function.Injective NE := fun x x' h' ↦
    Subtype.ext (f.toGraphIso.edgeEquiv.injective
      (Subtype.ext (N.isLimit.edgeOver_injective (congrArg Subtype.val h'))))
  have hNEidx : ∀ x, N.datum.edgeIndex (NE x) = M₀.edgeIndex x.val := fun x ↦ by
    rw [N.isLimit.edgeIndex_edgeOver, f.edgeIndex_toGraphIso]
  have hNEmap : ∀ i j, N.datum.toDTMorphism.edgeMap (NE (e i)) =
      N.datum.toDTMorphism.edgeMap (NE (e j)) ↔ (e i).val.val.1 = (e j).val.val.1 := by
    intro i j
    constructor
    · intro h'
      change ofContractEdge (f.tree.edgeEquiv (e i).val.val.1) =
        ofContractEdge (f.tree.edgeEquiv (e j).val.val.1) at h'
      have h2 := congrArg Subtype.val h'
      exact f.tree.edgeEquiv.injective (Subtype.ext h2)
    · intro h'
      change ofContractEdge (f.tree.edgeEquiv (e i).val.val.1) =
        ofContractEdge (f.tree.edgeEquiv (e j).val.val.1)
      rw [h']
  have hkle : ∀ i, M₀.edgeIndex (e i).val ≤ vs (att (e i)) := fun i ↦ by
    rw [← hNEidx, ← hvs]
    exact N.datum.toDTMorphism.edgeIndex_le_vertexIndex (hNEinc (e i))
  -- the sides: an edge of `T₀` at `w₀` is on the side of the vertex its `e i` is attached to
  have hlinkB : ∀ k, ∃ y' : V(N.tree), N.tree.IsLink N.edge.val (B k).val.1.val y'.val :=
    fun k ↦ by
      rcases IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' (hBfib k).2.2 with h' | h'
      · exact ⟨y, h' ▸ hxy⟩
      · exact ⟨x, h' ▸ hxy.symm⟩
  have hfst : ∀ k i, (B (att (e i))).val.1 = (B k).val.1 ↔
      (e i).val.val.1 ∈ N.side f (B k).val.1 := fun k i ↦ by
    obtain ⟨y', hya⟩ := hlinkB k
    exact W4.fst_eq_iff_mem_side h huv hg hcmM N hcmN f hya hAW ((hBr _).mp ⟨_, rfl⟩).1
      (e i).prop.1 (hatt (e i))
  have hside : ∀ k, N.side f (B k).val.1 ∩ W4.edgesAt t u =
      (fun i ↦ (e i).val.val.1) '' {i | (B (att (e i))).val.1 = (B k).val.1} := by
    intro k
    ext s
    constructor
    · rintro ⟨hs, hsW⟩
      rw [← hrng] at hsW
      obtain ⟨i, rfl⟩ := hsW
      exact ⟨i, (hfst k i).mpr hs, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(hfst k i).mp hi, ?_⟩
      rw [← hrng]
      exact ⟨i, rfl⟩
  have hsame : ∀ i j, (e i).val.val.1 = (e j).val.val.1 →
      (B (att (e i))).val.1 = (B (att (e j))).val.1 := fun i j hij ↦ by
    have h1 := (hfst (att (e i)) i).mp rfl
    rw [hij] at h1
    exact ((hfst (att (e i)) j).mpr h1).symm
  have hinc : ∀ k, N.tree.Inc N.edge.val (B k).val.1.val := fun k ↦ by
    obtain ⟨y', hya⟩ := hlinkB k
    exact hya.inc_left
  have hlab₁ : ∀ j, N.datum.graph.ndDegree (B j.castSucc).val = 3 →
      N.datum.graph.ndDegree (B j.succ).val = 3 → el j = L.source h₁ := by
    intro j hd0 hd1
    obtain ⟨hNh, hmem, hsrc⟩ := hlab j
    have hstep : ∀ a b, ChainStep N.datum.graph a b → a ∈ ({(ep j).val} : Set _) →
        b ∈ ({(ep j).val} : Set _) := by
      rintro a b ⟨w, hw2, hwa, -⟩ ha
      exfalso
      rw [Set.mem_singleton_iff.mp ha] at hwa
      rw [degree_eq_incidenceCount] at hw2
      rcases (deleteDangling_inc_iff.mp hwa).1.eq_or_eq_of_isLink (hlink j) with h' | h' <;>
        rw [h'] at hw2
      · exact absurd hd0 (by rw [show N.datum.graph.ndDegree _ = 2 from hw2]; omega)
      · exact absurd hd1 (by rw [show N.datum.graph.ndDegree _ = 2 from hw2]; omega)
    have hchain : ∀ ε ∈ hNh.val, ε.1 = N.edge := by
      intro ε hε
      rw [val_eq_chain_of_mem hmem] at hε
      rw [Set.mem_singleton_iff.mp (chain_subset_of_forall_chainStep hstep rfl hε)]
      exact hep1 j
    have heq := N.free_subsingleton hgN hNh (N.labelling.source.symm (L.source h₁)) hchain
      (fun ε hε ↦ CompatibleMember.fst_eq_edge_of_mem_source_symm hg hgN f hf hh₁ hε)
    rw [← hsrc, heq, Equiv.apply_symm_apply]
  -- the label of a path edge at a divalent vertex is that of the edge `e i` attached there
  have hlabℓ : ∀ (j : Fin n) (k : Fin (n + 1)) (i : Fin 4), (k = j.castSucc ∨ k = j.succ) →
      N.datum.graph.ndDegree (B k).val = 2 → att (e i) = k → el j = ℓ i := by
    intro j k i hk hd2 hik
    obtain ⟨hNh, hmem, hsrc⟩ := hlab j
    have hdeg2 : N.datum.graph.deleteDangling.degree (B k).val = 2 := by
      rw [degree_eq_incidenceCount]
      exact hd2
    have hjk : N.datum.graph.deleteDangling.Inc (ep j).val (B k).val := by
      refine deleteDangling_inc_iff.mpr ⟨?_, hepnd j⟩
      rcases hk with rfl | rfl
      · exact (hlink j).inc_left
      · exact (hlink j).inc_right
    have hik' : N.datum.graph.deleteDangling.Inc (NE (e i)).val (B k).val :=
      deleteDangling_inc_iff.mpr ⟨hik ▸ hNEinc (e i), hNEnd _⟩
    have hmemNE : (NE (e i)).val ∈ hNh.val := by
      rw [val_eq_chain_of_mem hmem]
      exact mem_chain_of_inc_of_mem hdeg2 (mem_chain_self (by
        rw [edgeSet_deleteDangling]; exact ⟨(ep j).prop, hepnd j⟩)) hjk hik'
    obtain ⟨hh, hhm, hhl⟩ := hℓ i
    rw [← hsrc, ← hhl]
    revert hhm hmemNE
    generalize e i = z
    obtain ⟨⟨⟨s, c⟩, hsc⟩, hx⟩ := z
    induction c using Quotient.inductionOn with | h q => ?_
    intro hmemNE hhm
    exact (hf.2 hh hNh s q hhm hmemNE).symm
  have key2 : ∀ a b : Fin 4, a ≠ 3 → b ≠ 3 → (e a).val.val.1 = (e b).val.val.1 → a = b :=
    fun a b ha hb h' ↦ he (mem_of_ne_three ha) (mem_of_ne_three hb) h'
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
  · -- Case `T₂`: one edge `e₁ = ep 0` between `A_u` (with `e₂, e₅`) and `A_v` (with `e₃, e₄`)
    have hk01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
    have hE1 : ∀ a : Fin 2,
        Multiset.card ((⟨1, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt a) = 1 := fun a ↦ by
      have h' := LocalPicture.edgesAt_of_length_eq_one
        (⟨1, vs, es, el, att⟩ : LocalPicture M₀ A m) rfl a
      exact (congrArg Multiset.card h').trans (Multiset.card_singleton _)
    have hc2 := hfib
    rw [Fin.sum_univ_two] at hc2
    have hcard2 : ∀ a : Fin 2, (Finset.univ.filter fun i ↦ att (e i) = a).card = 2 := by
      have b0 := hdeg 0
      have b1 := hdeg 1
      rw [hE1, hcf] at b0 b1
      have := h3N (B 0).val
      have := h3N (B 1).val
      intro a
      rcases hk01 a with rfl | rfl <;> omega
    have hnd3 : ∀ a, N.datum.graph.ndDegree (B a).val = 3 := fun a ↦ by
      rw [hdeg, hE1, hcf, hcard2]
    have hpe : ∀ a : Fin 2, (∑ j ∈ Finset.univ.filter
        (fun j : Fin 1 ↦ j.castSucc = a ∨ j.succ = a), (es j : ℤ)) = es 0 := fun a ↦ by
      rw [Finset.filter_true_of_mem fun j _ ↦ by fin_cases j; rcases hk01 a with rfl | rfl <;> simp]
      simp
    have hr : ∀ a : Fin 2, N.datum.toDTMorphism.r (B a) = 1 + 2 * (vs a : ℤ) - es 0 -
        ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = a), (M₀.edgeIndex (e i).val : ℤ) :=
      fun a ↦ by
        rw [hreq a, hnd3, hpe]
        push_cast
        ring
    have h10 : (Finset.univ.filter fun i ↦ att (e i) = 1) =
        Finset.univ.filter fun i ↦ ¬ att (e i) = 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      generalize att (e i) = z
      fin_cases z <;> simp
    have hS : ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = 0), (M₀.edgeIndex (e i).val : ℤ) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = 1), (M₀.edgeIndex (e i).val : ℤ) =
        2 * M₀.vertexIndex A + 1 := by
      rw [h10, Finset.sum_filter_add_sum_filter_not]
      exact_mod_cast hsum
    -- `r = 1` at one end (the total is odd), `r = 0` at the other
    have hr01 : N.datum.toDTMorphism.r (B 0) + N.datum.toDTMorphism.r (B 1) = 1 := by
      have := hpair 0 1 (by decide)
      have := hr0 0
      have := hr0 1
      rw [hr 0, hr 1] at *
      omega
    obtain ⟨b, b', hbb, hrb, hrb'⟩ : ∃ b b' : Fin 2, b ≠ b' ∧ N.datum.toDTMorphism.r (B b) = 1 ∧
        N.datum.toDTMorphism.r (B b') = 0 := by
      rcases (show N.datum.toDTMorphism.r (B 0) = 1 ∨ N.datum.toDTMorphism.r (B 0) = 0 by
        have := hr0 0; have := hr0 1; omega) with h' | h'
      · exact ⟨0, 1, by decide, h', by omega⟩
      · exact ⟨1, 0, by decide, by omega, h'⟩
    have hFin2 : ∀ z : Fin 2, z ≠ b → z = b' := fun z hz ↦ by
      have := z.isLt; have := b.isLt; have := b'.isLt
      rw [Ne, Fin.ext_iff] at hz hbb
      exact Fin.ext (by omega)
    -- the two edges at the end with `r = 1` lie above one edge of `T₀`: they are `e₂, e₅`
    obtain ⟨i, j, hij, hSb⟩ := Finset.card_eq_two.mp (hcard2 b)
    have hi : att (e i) = b := by
      have := (Finset.ext_iff.mp hSb i).mpr (by simp)
      simpa using this
    have hj : att (e j) = b := by
      have := (Finset.ext_iff.mp hSb j).mpr (by simp)
      simpa using this
    have hl0 : N.datum.graph.IsLink (ep 0).val (B 0).val (B 1).val := hlink 0
    have hε0inc : ∀ a, N.datum.graph.Inc (ep 0).val (B a).val := fun a ↦ by
      rcases hk01 a with rfl | rfl
      · exact hl0.inc_left
      · exact hl0.inc_right
    have hε0NE : ∀ x, ep 0 ≠ NE x := fun x h' ↦ hNEt x (h' ▸ hep1 0)
    have hNij : NE (e i) ≠ NE (e j) := fun h' ↦ hij (e.injective (hNEinj h'))
    have hsub : ({ep 0, NE (e i), NE (e j)} : Set E(N.datum.graph)) ⊆
        N.datum.graph.ndEdges (B b).val := by
      rintro z (rfl | rfl | rfl)
      · exact ⟨hε0inc b, hepnd 0⟩
      · exact ⟨hi ▸ hNEinc (e i), hNEnd _⟩
      · exact ⟨hj ▸ hNEinc (e j), hNEnd _⟩
    have h3 : ({ep 0, NE (e i), NE (e j)} : Set E(N.datum.graph)).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨_, _, _, hε0NE _, hε0NE _, hNij, rfl⟩
    have heq := Set.eq_of_subset_of_ncard_le hsub
      (by rw [h3, ← ndDegree_eq_ncard_ndEdges, hnd3]) (Set.toFinite _)
    obtain ⟨ε₁, ε₂, ε₃, hE, h12, -, -, hm12, -⟩ :=
      DTMorphism.local_r1_nd3 hcmN hdngN hrb (hnd3 b)
    have h1m : ε₁ ∈ ({ep 0, NE (e i), NE (e j)} : Set E(N.datum.graph)) := by
      rw [heq, hE]; simp
    have h2m : ε₂ ∈ ({ep 0, NE (e i), NE (e j)} : Set E(N.datum.graph)) := by
      rw [heq, hE]; simp
    have hij1 : (e i).val.val.1 = (e j).val.val.1 := by
      rcases h1m with rfl | rfl | rfl <;> rcases h2m with rfl | rfl | rfl <;>
        first
        | exact absurd rfl h12
        | exact absurd (hm12.symm.trans (hep1 0)) (hNEt _)
        | exact absurd (hm12.trans (hep1 0)) (hNEt _)
        | exact (hNEmap i j).mp hm12
        | exact ((hNEmap j i).mp hm12).symm
    have h03 : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) := by
      fin_cases i <;> fin_cases j <;>
        first
        | exact .inl ⟨rfl, rfl⟩
        | exact .inr ⟨rfl, rfl⟩
        | exact absurd rfl hij
        | exact absurd (key2 _ _ (by decide) (by decide) hij1) (by decide)
        | exact absurd (key2 _ _ (by decide) (by decide) (hij1.trans he₂₅.symm)) (by decide)
        | exact absurd (key2 _ _ (by decide) (by decide) (he₂₅.trans hij1)) (by decide)
    have hmemS : ∀ q, att (e q) = b ↔ q = 0 ∨ q = 3 := fun q ↦ by
      have := Finset.ext_iff.mp hSb q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at this
      rw [this]
      rcases h03 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have ha0 : att (e 0) = b := (hmemS 0).mpr (.inl rfl)
    have ha3 : att (e 3) = b := (hmemS 3).mpr (.inr rfl)
    have ha1 : att (e 1) = b' := hFin2 _ fun h' ↦ by have := (hmemS 1).mp h'; simp at this
    have ha2 : att (e 2) = b' := hFin2 _ fun h' ↦ by have := (hmemS 2).mp h'; simp at this
    have hSbs : ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = b), (M₀.edgeIndex (e i).val : ℤ) =
        M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 3).val := by
      rw [Finset.sum_filter, Fin.sum_univ_four, ha0, ha1, ha2, ha3]
      simp [Ne.symm hbb]
    have hSbs' : ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = b'), (M₀.edgeIndex (e i).val : ℤ) =
        M₀.edgeIndex (e 1).val + M₀.edgeIndex (e 2).val := by
      rw [Finset.sum_filter, Fin.sum_univ_four, ha0, ha1, ha2, ha3]
      simp [hbb]
    rw [Fin.sum_univ_four] at hsum
    -- the sizes: `|A_u| = k₁ = k₂ + k₅`, `|A_v| = |A|`
    have hcle : es 0 ≤ vs b := by
      rw [← hes, ← hvs]
      exact N.datum.toDTMorphism.edgeIndex_le_vertexIndex (hε0inc b)
    have h05 : M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 3).val ≤ vs b := by
      rw [← hNEidx, ← hNEidx, ← hvs]
      exact N.datum.toDTMorphism.edgeIndex_add_le_vertexIndex (ha0 ▸ hNEinc (e 0))
        (ha3 ▸ hNEinc (e 3)) (fun h' ↦ absurd (e.injective (hNEinj h')) (by decide))
        ((hNEmap 0 3).mpr he₂₅)
    have hrb2 := hr b
    have hrb'2 := hr b'
    rw [hrb, hSbs] at hrb2
    rw [hrb', hSbs'] at hrb'2
    have hvb : vs b = M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 3).val := by omega
    have hcb : es 0 = M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 3).val := by omega
    have hvb' : vs b' = M₀.vertexIndex A := by omega
    have hne' : (B b').val.1 ≠ (B b).val.1 := by
      have hT : N.tree.IsLink N.edge.val (B 0).val.1.val (B 1).val.1.val := by
        have := (N.datum.graph_isLink.mp hl0).1
        rwa [hep1] at this
      rcases hk01 b with rfl | rfl <;> rcases hk01 b' with rfl | rfl
      · exact absurd rfl hbb
      · exact fun h' ↦ hT.ne (congrArg Subtype.val h').symm
      · exact fun h' ↦ hT.ne (congrArg Subtype.val h')
      · exact absurd rfl hbb
    refine ⟨none, Finset.mem_insert_self _ _, (B b).val.1, hinc b, ?_, ?_⟩
    · rw [hside b]
      have hset : {i | (B (att (e i))).val.1 = (B b).val.1} = {0, 3} := by
        have hiff : ∀ z : Fin 2, (B z).val.1 = (B b).val.1 ↔ z = b := fun z ↦
          ⟨fun h' ↦ by_contra fun hz ↦ hne' (hFin2 z hz ▸ h'), fun h' ↦ h' ▸ rfl⟩
        ext q
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        change (B (att (e q))).val.1 = (B b).val.1 ↔ _
        rw [hiff, hmemS]
      rw [hset, Set.image_pair, ← he₂₅, Set.pair_eq_singleton]
      rfl
    · have hl : el 0 = L.source h₁ := hlab₁ 0 (hnd3 _) (hnd3 _)
      have hattx : ∀ x, att x = b ↔ (e.symm x = 0 ∨ e.symm x = 3) := fun x ↦ by
        obtain ⟨q, rfl⟩ := e.surjective x
        rw [Equiv.symm_apply_apply]
        exact hmemS q
      rcases hk01 b with rfl | rfl
      · exact .inl (eq_picture_none hvb (by rw [hFin2 1 (by decide)]; exact hvb') hcb hl hattx)
      · refine .inr (eq_picture_none (vs := fun i ↦ vs i.rev) (es := fun i ↦ es i.rev)
          (el := fun i ↦ el i.rev) (att := fun x ↦ (att x).rev) hvb ?_ hcb hl fun x ↦ ?_)
        · change vs 0 = _
          rw [hFin2 0 (by decide)]
          exact hvb'
        · rw [← hattx x]
          generalize att x = z
          fin_cases z <;> decide
  · -- Case `T_α`: the path `A′ – A_u – A_v`
    have hinn := hinner 0 1 (Fin.ext rfl) (by decide)
    have hr1 : N.datum.toDTMorphism.r (B 1) = 1 := hinn.1
    have hnd1 : N.datum.graph.ndDegree (B 1).val = 3 := hinn.2
    have hr0' : N.datum.toDTMorphism.r (B 0) = 0 := by
      have := hpair 0 1 (by decide); have := hr0 0; omega
    have hr2' : N.datum.toDTMorphism.r (B 2) = 0 := by
      have := hpair 2 1 (by decide); have := hr0 2; omega
    have hE : ∀ k : Fin 3, Multiset.card ((⟨2, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt k) =
        (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = k ∨ j.succ = k).card := fun k ↦ by
      unfold LocalPicture.edgesAt
      rw [Multiset.card_map]
      rfl
    have d0 := hdeg 0
    have d1 := hdeg 1
    have d2 := hdeg 2
    rw [hE, hcf] at d0 d1 d2
    simp only [show (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (0 : Fin 3) ∨
      j.succ = (0 : Fin 3)).card = 1 by decide,
      show (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (1 : Fin 3) ∨
      j.succ = (1 : Fin 3)).card = 2 by decide,
      show (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (2 : Fin 3) ∨
      j.succ = (2 : Fin 3)).card = 1 by decide] at d0 d1 d2
    have hc3 := hfib
    rw [Fin.sum_univ_three] at hc3
    have g0 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B 0).prop
      (hBfib 0).1
    have g2 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B 2).prop
      (hBfib 2).1
    have u0 := h3N (B 0).val
    have u2 := h3N (B 2).val
    have hpe : ∀ k : Fin 3, (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.castSucc = k ∨
        j.succ = k), (es j : ℤ)) = if k = 0 then (es 0 : ℤ) else if k = 1 then
          (es 0 : ℤ) + es 1 else es 1 := fun k ↦ by
      rw [Finset.sum_filter, Fin.sum_univ_two]
      fin_cases k <;> simp (config := {decide := true})
    -- the middle vertex `A_u` carries one edge `e_α`
    obtain ⟨iα, hα⟩ := Finset.card_eq_one.mp (show (Finset.univ.filter
      fun i ↦ att (e i) = 1).card = 1 by omega)
    have hatt1 : ∀ i, att (e i) = 1 ↔ i = iα := fun i ↦ by
      have := Finset.ext_iff.mp hα i
      simpa using this
    -- `A′`, `A_v` lie above one end of the contracted edge, `A_u` above the other
    have hT0 : N.tree.IsLink N.edge.val (B 0).val.1.val (B 1).val.1.val := by
      have := (N.datum.graph_isLink.mp (hlink 0)).1
      rwa [hep1] at this
    have hT1 : N.tree.IsLink N.edge.val (B 1).val.1.val (B 2).val.1.val := by
      have := (N.datum.graph_isLink.mp (hlink 1)).1
      rwa [hep1] at this
    have hover : ∀ k : Fin 3, (B k).val.1 = (B 1).val.1 ↔ k = 1 := by
      have h01 : (B 0).val.1 ≠ (B 1).val.1 := fun h' ↦ hT0.ne (congrArg Subtype.val h')
      have h21 : (B 2).val.1 ≠ (B 1).val.1 := fun h' ↦ hT1.ne (congrArg Subtype.val h').symm
      intro k
      fin_cases k
      · exact iff_of_false h01 (by decide)
      · exact iff_of_true rfl rfl
      · exact iff_of_false h21 (by decide)
    -- `e₂, e₅` lie above one edge, so at vertices above one end: neither is `e_α`
    have hs03 := hsame 0 3 he₂₅
    have hα0 : iα ≠ 0 := fun h' ↦ by
      have h1 : att (e 0) = 1 := (hatt1 0).mpr h'.symm
      have h3 : att (e 3) = 1 := (hover _).mp (by rw [← hs03, h1])
      have := (hatt1 3).mp h3
      rw [h'] at this
      exact absurd this (by decide)
    have hα3 : iα ≠ 3 := fun h' ↦ by
      have h3 : att (e 3) = 1 := (hatt1 3).mpr h'.symm
      have h0 : att (e 0) = 1 := (hover _).mp (by rw [hs03, h3])
      have := (hatt1 0).mp h0
      rw [h'] at this
      exact absurd this (by decide)
    -- the end `b` with one edge `e_δ` and the end `b'` with two
    obtain ⟨b, b', jb, jb', hb, hcb, hcb'⟩ : ∃ (b b' : Fin 3) (jb jb' : Fin 2),
        ((b = 0 ∧ b' = 2 ∧ jb = 0 ∧ jb' = 1) ∨ (b = 2 ∧ b' = 0 ∧ jb = 1 ∧ jb' = 0)) ∧
        (Finset.univ.filter fun i ↦ att (e i) = b).card = 1 ∧
        (Finset.univ.filter fun i ↦ att (e i) = b').card = 2 := by
      rcases (show (Finset.univ.filter fun i ↦ att (e i) = 0).card = 1 ∨
        (Finset.univ.filter fun i ↦ att (e i) = 0).card = 2 by omega) with h' | h'
      · exact ⟨0, 2, 0, 1, .inl ⟨rfl, rfl, rfl, rfl⟩, h', by omega⟩
      · exact ⟨2, 0, 1, 0, .inr ⟨rfl, rfl, rfl, rfl⟩, by omega, h'⟩
    obtain ⟨iδ, hδ⟩ := Finset.card_eq_one.mp hcb
    have hattb : ∀ i, att (e i) = b ↔ i = iδ := fun i ↦ by
      have := Finset.ext_iff.mp hδ i
      simpa using this
    have hb1 : b ≠ 1 ∧ b' ≠ 1 ∧ b ≠ b' := by
      rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> decide
    have hattb' : ∀ i, i ≠ iα → i ≠ iδ → att (e i) = b' := fun i hiα hiδ ↦ by
      have h1 := (hatt1 i).not.mpr hiα
      have h2 := (hattb i).not.mpr hiδ
      rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;>
        · revert h1 h2
          generalize att (e i) = z
          fin_cases z <;> decide
    have hαδ : iα ≠ iδ := fun h' ↦ hb1.1 (((hattb iα).mpr h').symm.trans ((hatt1 iα).mpr rfl))
    -- at `b'` (`r = 0`, `nd = 3`) the two edges lie above distinct edges: `δ ∈ {0, 3}`
    have hd1 : N.datum.graph.ndDegree (B 1).val = 3 := hnd1
    have hndb : N.datum.graph.ndDegree (B b).val = 2 := by
      rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> omega
    have hndb' : N.datum.graph.ndDegree (B b').val = 3 := by
      rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> omega
    have hrb : N.datum.toDTMorphism.r (B b) = 0 := by
      rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> assumption
    have hrb' : N.datum.toDTMorphism.r (B b') = 0 := by
      rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> assumption
    have hno03 : ¬ (att (e 0) = b' ∧ att (e 3) = b') := fun ⟨h0, h3⟩ ↦ by
      have hinj := (DTMorphism.local_r0_nd3 hcmN hdngN hrb' hndb').1
      have := hinj ⟨h0 ▸ hNEinc (e 0), hNEnd _⟩ ⟨h3 ▸ hNEinc (e 3), hNEnd _⟩
        ((hNEmap 0 3).mpr he₂₅)
      exact absurd (e.injective (hNEinj this)) (by decide)
    have hδ03 : iδ = 0 ∨ iδ = 3 := by
      by_contra hne
      push Not at hne
      exact hno03 ⟨hattb' 0 (Ne.symm hα0) (Ne.symm hne.1),
        hattb' 3 (Ne.symm hα3) (Ne.symm hne.2)⟩
    have hα12 : iα = 1 ∨ iα = 2 := by
      have h0 : iα.val ≠ 0 := fun h' ↦ hα0 (Fin.ext h')
      have h3 : iα.val ≠ 3 := fun h' ↦ hα3 (Fin.ext h')
      have := iα.isLt
      rcases (show iα.val = 1 ∨ iα.val = 2 by omega) with h' | h'
      · exact .inl (Fin.ext h')
      · exact .inr (Fin.ext h')
    -- the sizes
    rw [Fin.sum_univ_four] at hsum
    have hle1 : es 0 + es 1 ≤ vs 1 := by
      rw [← hes, ← hes, ← hvs]
      exact N.datum.toDTMorphism.edgeIndex_add_le_vertexIndex (hlink 0).inc_right
        (hlink 1).inc_left (fun h' ↦ zero_ne_one (hepi h')) ((hep1 0).trans (hep1 1).symm)
    have hkα := hkle iα
    rw [(hatt1 iα).mpr rfl] at hkα
    have hlocb := (DTMorphism.local_r0_nd2 hcmN hdngN hrb hndb).2.2
    have hjb : N.datum.edgeIndex (ep jb) = N.datum.vertexIndex (B b) := hlocb _ ⟨by
      rcases hb with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩
      · exact (hlink 0).inc_left
      · exact (hlink 1).inc_right, hepnd _⟩
    have hδb : N.datum.edgeIndex (NE (e iδ)) = N.datum.vertexIndex (B b) :=
      hlocb _ ⟨(hattb iδ).mpr rfl ▸ hNEinc (e iδ), hNEnd _⟩
    rw [hNEidx, hvs] at hδb
    rw [hes, hvs] at hjb
    have hkb' : ∀ i, att (e i) = b' → M₀.edgeIndex (e i).val ≤ vs b' := fun i hi ↦ hi ▸ hkle i
    -- the label of `e′`, at the divalent end
    have hlδ : el jb = ℓ iδ := hlabℓ jb b iδ (by
      rcases hb with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩
      · exact .inl rfl
      · exact .inr rfl) hndb ((hattb iδ).mpr rfl)
    have hl₁ : el jb' = L.source h₁ := hlab₁ jb' (by
      rcases hb with ⟨rfl, rfl, -, rfl⟩ | ⟨rfl, rfl, -, rfl⟩
      · exact hnd1
      · exact hndb') (by
      rcases hb with ⟨rfl, rfl, -, rfl⟩ | ⟨rfl, rfl, -, rfl⟩
      · exact hndb'
      · exact hnd1)
    -- the side at `A_u`
    have hsideα : N.side f (B 1).val.1 ∩ W4.edgesAt t u = {(e iα).val.val.1} := by
      rw [hside 1]
      have hset : {i | (B (att (e i))).val.1 = (B 1).val.1} = {iα} := by
        ext q
        change (B (att (e q))).val.1 = (B 1).val.1 ↔ q = iα
        rw [hover, hatt1]
      rw [hset, Set.image_singleton]
    have e1 := hreq 1
    rw [hpe 1, hnd1, hr1, hα, Finset.sum_singleton] at e1
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at e1
    have hv1 : vs 1 = M₀.edgeIndex (e iα).val := by omega
    have hv1' : es 0 + es 1 = M₀.edgeIndex (e iα).val := by omega
    have eb' := hreq b'
    rw [hrb', hndb'] at eb'
    dsimp only at eb'
    have hpeb' : (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.castSucc = b' ∨ j.succ = b'),
        (es j : ℤ)) = es jb' := by
      rcases hb with ⟨rfl, rfl, -, rfl⟩ | ⟨rfl, rfl, -, rfl⟩
      · simpa using hpe 2
      · simpa using hpe 0
    rw [hpeb'] at eb'
    have hcast : ((∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = b'), M₀.edgeIndex (e i).val :
        ℕ) : ℤ) = ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = b'),
          (M₀.edgeIndex (e i).val : ℤ) := by
      push_cast
      rfl
    have hvb' : 2 * vs b' + 1 = es jb' + ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = b'),
        M₀.edgeIndex (e i).val := by omega
    obtain ⟨hl, hpic⟩ := listed_of_sizes_two e (L.source h₁) ℓ hα12 hδ03 hb hatt1 hattb hattb'
      hsum hv1 hv1' hjb hδb hvb' hkb' hlδ hl₁
    exact ⟨some (iα, iδ), hl, (B 1).val.1, hinc 1, hsideα, hpic⟩

/-- Var26, §5.3 (L1491–1526), C row: every member of `P*(M₀)`, read through a compatible
identification, has a listed datum: its side and its picture at `A` are those of
`DV19.GluingDatum.V3.exists_member_of_listed`. On `T_α` the edge `e′` meets a divalent `A′` above
`v` whose other edge lies above `t₂` (L1502): above `t_β` it would leave `e₂` and `e₅` both at
`A_v`, against `r(A_v) = 0`. -/
theorem members_complete (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (he₂₅ : (e 0).val.val.1 = (e 3).val.val.1)
    (he : Set.InjOn (fun i ↦ (e i).val.val.1) {0, 1, 2}) (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (ℓ : Fin 4 → Fin m)
    (hℓ : ∀ i, ∃ hh : E(combinatorialType M.graph), h.edgeOver (e i).val.val ∈ hh.val ∧
      L.source hh = ℓ i) (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) :
    ∃ D ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A),
      ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = {(e (indexAtU D)).val.val.1} ∧
        N.HasPictureVia f A (picture e D (L.source h₁) ℓ) := by
  obtain ⟨P, hP⟩ := CompatibleMember.exists_hasPictureVia hM hg A (fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega) N hN f
  obtain ⟨D, hD, z, hz, hzs, hPD | hPD⟩ := exists_listed_of_hasPictureVia L huv hM h hg hH hw hA e
    he₂₅ he h₁ hh₁ ℓ hℓ N hN f hf hP
  · exact ⟨D, hD, z, hz, hzs, hPD ▸ hP⟩
  · exact ⟨D, hD, z, hz, hzs, hPD ▸ hP.reverse⟩

end Statements

end V3

end GluingDatum

end DV19
