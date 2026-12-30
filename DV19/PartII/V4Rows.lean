/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.V4
public import DV19.PartII.MultEq
public import DV19.PartII.FibrePath
public import DV19.Constructions.W3

/-!
# Part II, Case {v4-nd4}: the C row (Var26, §5.2)

The C row of `PartII/V4`: every member has a listed datum. Moved verbatim from `PartII/V4`
(statement). The E row, which needs the regrowing machinery, is
`DV19.GluingDatum.V4.exists_member_of_listed` in `PartII/W4Slot`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace V4

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A : V(M₀.graph)}

/-- Var26, §5.2 (L1338–1462), the arithmetic of the C row. Let the picture `B₀ –e₁– B₁` have
sizes `b₀`, `b₁`, `c`, with the pair `p` at `B₀`, normalised (the smaller sum, `e 0` on a tie).
If `r = 0` at both ends (`2 bᵢ + 1 = c + ∑ k` over the three edges at `Bᵢ`) and at `A`
(`∑ k = 2 |A| + 2`), and each edge is at most as large as its ends, then `(p, |A| - b₁)` is listed
and the sizes are those of `DV19.GluingDatum.V4.picture`: `K = |A| - |A₊|`,
`|A₋| = k_α + k_β - 1 - K`, `c = k_α + k_β - 1 - 2K`, with `K ≤ min (k₂ - 1, |A| - k₅)`. -/
theorem mem_listed_of_sizes {k : Fin 4 → ℕ} (hk : Monotone k) {a b₀ b₁ c : ℕ}
    {p : Finset (Fin 4)} (hp : p.card = 2)
    (hnorm : ∑ i ∈ p, k i < ∑ i ∈ pᶜ, k i ∨ (∑ i ∈ p, k i = ∑ i ∈ pᶜ, k i ∧ 0 ∈ p))
    (hsum : ∑ i, k i = 2 * a + 2) (h₀ : 2 * b₀ + 1 = c + ∑ i ∈ p, k i)
    (h₁ : 2 * b₁ + 1 = c + ∑ i ∈ pᶜ, k i) (hc : c ≤ b₀) (hc₁ : 1 ≤ c)
    (hk₀ : ∀ i ∈ p, k i ≤ b₀) (hk₁ : ∀ i ∉ p, k i ≤ b₁) :
    (p, a - b₁) ∈ listed k a ∧ b₀ = ∑ i ∈ p, k i - 1 - (a - b₁) ∧ b₁ = a - (a - b₁) ∧
      c = ∑ i ∈ p, k i - 1 - 2 * (a - b₁) := by
  have hpq := Finset.sum_add_sum_compl p k
  rw [hsum] at hpq
  rw [Fin.sum_univ_four] at hsum
  have m01 := hk (show (0 : Fin 4) ≤ 1 by decide)
  have m12 := hk (show (1 : Fin 4) ≤ 2 by decide)
  have m23 := hk (show (2 : Fin 4) ≤ 3 by decide)
  have g0 := hk₁ 0
  have g1 := hk₁ 1
  have g2 := hk₁ 2
  have g3 := hk₁ 3
  simp only [listed, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range]
  refine ⟨⟨?_, hp, hnorm⟩, ?_⟩
  all_goals
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hp
    have f0 := hk₀ i (by simp)
    have f1 := hk₀ j (by simp)
    rw [Finset.sum_pair hij] at h₀ hnorm hpq
    try rw [Finset.sum_pair hij]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false,
        Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, or_false, or_true,
        not_false_eq_true, forall_const, IsEmpty.forall_iff,
        and_true, and_false] at * <;>
      omega

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A picture with one edge whose sizes, label and attachments are those of `(p, K)` is
`DV19.GluingDatum.V4.picture e p K ℓ`. -/
theorem eq_picture {e : Fin 4 ≃ M₀.graph.ndEdges A.val} {p : Finset (Fin 4)} {K : ℕ} {ℓ : Fin m}
    {vs : Fin 2 → ℕ} {c : ℕ} {att : M₀.graph.ndEdges A.val → Fin 2}
    (h₀ : vs 0 = ∑ i ∈ p, M₀.edgeIndex (e i).val - 1 - K) (h₁ : vs 1 = M₀.vertexIndex A - K)
    (hc : c = ∑ i ∈ p, M₀.edgeIndex (e i).val - 1 - 2 * K)
    (hatt : ∀ x, att x = 0 ↔ e.symm x ∈ p) :
    (⟨1, vs, ![c], ![ℓ], att⟩ : LocalPicture M₀ A m) = picture e p K ℓ := by
  unfold picture
  congr 1
  · funext i
    fin_cases i
    · exact h₀
    · exact h₁
  · funext i
    fin_cases i
    exact hc
  · funext x
    split_ifs with hx
    · exact (hatt x).mpr hx
    · have hne := (hatt x).not.mpr hx
      revert hne
      generalize att x = z
      fin_cases z <;> simp

section Statements

variable {u v : V(T)}

/-- The 4-valent vertex `A` lies over `w₀` and has `r₀(A) = 4 - val w₀ = 0` (Lemma 5.1,
`DV19.GluingDatum.IsLimit.nontrivalent_vertex`). -/
theorem vertexMap_eq_and_r_eq (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (hA : M₀.graph.ndDegree A.val = 4) :
    M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u ∧ M₀.toDTMorphism.r A = 0 := by
  obtain ⟨A', hA'W, -, hA'r, hA'B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A' := by
    by_contra hne
    have := (hA'B A hne).1
    omega
  rw [hw] at hA'r
  exact ⟨hA'W, by push_cast at hA'r; omega⟩

/-- Var26, §5.2 (L1330): the four edges `e i` at `A` lie above all four edges of `T₀` at `w₀`
(`DV19.GluingDatum.V4.injective_edge`). -/
theorem exists_eq_of_mem_edgesAt (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {s : E(T.contract {t.val})} (hs : s ∈ W4.edgesAt t u) : ∃ i, (e i).val.val.1 = s := by
  have hAW := (vertexMap_eq_and_r_eq huv hM h hg hH hw hA).1
  have hinj := injective_edge huv hM h hg hH hw hA e
  have hsub : Set.range (fun i ↦ (e i).val.val.1) ⊆ W4.edgesAt t u := by
    rintro _ ⟨i, rfl⟩
    have := M₀.toDTMorphism.map_inc (x := A) (e i).prop.1
    rw [hAW] at this
    exact this
  have hcard : (Set.range fun i ↦ (e i).val.val.1).ncard = 4 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have h4 : (W4.edgesAt t u).ncard = 4 := by rw [W3.ncard_edgesAt, hw]
  have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  rw [← heq] at hs
  exact hs

/-- Var26, §5.2, (□): `r₀(A) = 0` with `nd(A) = 4` (Lemma `lem-rphi-nd`) gives
`k₂ + k₃ + k₄ + k₅ = 2 |A| + 2`. -/
theorem sum_edgeIndex_eq (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val) :
    ∑ i, M₀.edgeIndex (e i).val = 2 * M₀.vertexIndex A + 2 := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hr := (vertexMap_eq_and_r_eq huv hM h hg hH hw hA).2
  have hdngM : M.toDTMorphism.DanglingNoGlue :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hreq := DTMorphism.DanglingNoGlue.r_eq _ (h.danglingNoGlue hg hdngM) A
  have hs : ∑ᶠ (x : E(M₀.graph)) (_ : x ∈ M₀.graph.ndEdges A.val),
      (M₀.toDTMorphism.edgeIndex x : ℤ) = ∑ i, (M₀.edgeIndex (e i).val : ℤ) := by
    rw [← finsum_set_coe_eq_finsum_mem (s := M₀.graph.ndEdges A.val), ← finsum_comp_equiv e,
      finsum_eq_sum_of_fintype]
    rfl
  rw [hr, hA, hs] at hreq
  have hc : ((∑ i, M₀.edgeIndex (e i).val : ℕ) : ℤ) = ∑ i, (M₀.edgeIndex (e i).val : ℤ) := by
    push_cast
    rfl
  change (0 : ℤ) = (4 : ℕ) - 2 + 2 * (M₀.vertexIndex A : ℤ) - _ at hreq
  omega

/-- Var26, §5.2 (L1338–1352), the member side of the C row. A picture of a member of `P*(M₀)` at
the 4-valent vertex `A` has one edge `e₁`, labelled `λ(h₁)`: its vertices have `r = 0` (Prop. 64,
`r₀(A) = 0`), so no inner vertex (two edges above `t₁`, Prop. 57) and not one vertex (`nd = 4`).
Each end carries two of the `e i` and is trivalent, so `2 |B| + 1 = |e₁| + ∑ k` over the two
(Prop. 57 (r0-nd3)), and its side at `w₀` is the pair of edges of `T₀` below those two. -/
theorem facts_of_hasPictureVia (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (h₁ : E(combinatorialType M.graph)) (hh₁ : h₁.val ⊆ M.edgesAbove t)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {P : LocalPicture M₀ A m}
    (hP : N.HasPictureVia f A P) :
    ∃ (vs : Fin 2 → ℕ) (c : ℕ) (att : M₀.graph.ndEdges A.val → Fin 2) (z : Fin 2 → V(N.tree)),
      P = ⟨1, vs, ![c], ![L.source h₁], att⟩ ∧ 1 ≤ c ∧ (∀ a, c ≤ vs a) ∧
      (∀ a, 2 * vs a + 1 = c + ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = a),
        M₀.edgeIndex (e i).val) ∧
      (∀ a i, att (e i) = a → M₀.edgeIndex (e i).val ≤ vs a) ∧
      (∀ a, (Finset.univ.filter fun i ↦ att (e i) = a).card = 2) ∧
      ∀ a, N.tree.Inc N.edge.val (z a).val ∧ N.side f (z a) ∩ W4.edgesAt t u =
        (fun i ↦ (e i).val.val.1) '' ↑(Finset.univ.filter fun i ↦ att (e i) = a) := by
  classical
  obtain ⟨hAW, hrA⟩ := vertexMap_eq_and_r_eq huv hM h hg hH hw hA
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
  have hrA' : N.limit.toDTMorphism.r A' = 0 := by rw [f.r_toGraphIso]; exact hrA
  obtain ⟨n, vs, es, el, att⟩ := P
  obtain ⟨B, ep, hBi, hepi, hBr, her, hlink, hvs, hes, hlab, hatt⟩ := id hP
  change Fin (n + 1) → V(N.datum.graph) at B
  change Fin n → E(N.datum.graph) at ep
  dsimp only at hBr her hlink hvs hes hlab hatt
  have hBfib : ∀ k, (B k).val ∈ V(ndFibre N.limit N.datum A') := fun k ↦ by
    obtain ⟨hc, hd⟩ := (hBr (B k)).mp ⟨k, rfl⟩
    exact ⟨hd, (B k).prop, hc⟩
  have hrB : ∀ k, N.datum.toDTMorphism.r (B k) = 0 := fun k ↦ by
    have h1 : N.datum.toDTMorphism.r (B k) ≤ _ :=
      N.isLimit.r_le_of_contractsTo hxy hgN _ hA' (hBfib k).2.2
    have h2 := N.datum.toDTMorphism.r_nonneg (B k)
    omega
  have hdeg : ∀ k, N.datum.graph.ndDegree (B k).val =
      Multiset.card ((⟨n, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt k) +
        Nat.card {x // att x = k} := fun k ↦
    CompatibleMember.HasPictureVia.ndDegree_eq (P := ⟨n, vs, es, el, att⟩) hgN hBi hepi hBr her
      hlink hatt k
  have hep1 : ∀ j, (ep j).val.1 = N.edge := fun j ↦ ((her (ep j)).mp ⟨j, rfl⟩).1.1
  have hepnd : ∀ j, ¬ N.datum.graph.IsDanglingEdge (ep j).val := fun j ↦
    ((her (ep j)).mp ⟨j, rfl⟩).2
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
  -- no inner vertex: it would have two non-dangling edges above the contracted edge
  have hn2 : n < 2 := by
    by_contra hn
    set j₀ : Fin n := ⟨0, by omega⟩
    set j₁ : Fin n := ⟨1, by omega⟩
    have hj : j₀.succ = j₁.castSucc := Fin.ext rfl
    have hne : ep j₀ ≠ ep j₁ := fun h' ↦ by
      have := congrArg Fin.val (hepi h')
      simp [j₀, j₁] at this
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
    have := hrB j₁.castSucc
    rcases hl.2 h2le with ⟨h', -⟩ | ⟨h', -⟩ <;> omega
  obtain rfl : n = 1 := by omega
  -- two vertices, each with one path edge and two of the `e i`
  have hk01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  have hcf : ∀ a : Fin 2, Nat.card {x // att x = a} =
      (Finset.univ.filter fun i ↦ att (e i) = a).card := fun a ↦ by
    rw [← LocalPicture.natCard_attach_eq e (fun i ↦ att (e i)) a]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [Equiv.apply_symm_apply])
  have hsplit : (Finset.univ.filter fun i ↦ att (e i) = 0).card +
      (Finset.univ.filter fun i ↦ att (e i) = 1).card = 4 := by
    have : (Finset.univ.filter fun i ↦ att (e i) = 1) =
        Finset.univ.filter fun i ↦ ¬ att (e i) = 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      generalize att (e i) = z
      fin_cases z <;> simp
    rw [this, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hE1 : ∀ a : Fin 2,
      Multiset.card ((⟨1, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt a) = 1 := fun a ↦ by
    have h' := LocalPicture.edgesAt_of_length_eq_one (⟨1, vs, es, el, att⟩ : LocalPicture M₀ A m)
      rfl a
    exact (congrArg Multiset.card h').trans (Multiset.card_singleton _)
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
  -- the path edge `e₁ = ep 0` joins `B 0` above one end of the contracted edge to `B 1`
  have hl0 : N.datum.graph.IsLink (ep 0).val (B 0).val (B 1).val := hlink 0
  have hT : N.tree.IsLink N.edge.val (B 0).val.1.val (B 1).val.1.val := by
    have := (N.datum.graph_isLink.mp hl0).1
    rwa [hep1] at this
  have hne01 : (B 0).val.1 ≠ (B 1).val.1 := fun h' ↦ hT.ne (congrArg Subtype.val h')
  have hε0inc : ∀ a, N.datum.graph.Inc (ep 0).val (B a).val := fun a ↦ by
    rcases hk01 a with rfl | rfl
    · exact hl0.inc_left
    · exact hl0.inc_right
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
  have hε0NE : ∀ x, ep 0 ≠ NE x := fun x h' ↦ hNEt x (h' ▸ hep1 0)
  -- `r = 0` at `B a` (Prop. 57 (r0-nd3)): `2 |B a| + 1 = |e₁| + ∑ k` over its two `e i`
  have hsumB : ∀ a : Fin 2, 2 * vs a + 1 = es 0 + ∑ i ∈ Finset.univ.filter
      (fun i ↦ att (e i) = a), M₀.edgeIndex (e i).val := by
    intro a
    obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp (hcard2 a)
    have hi : att (e i) = a := by
      have := (Finset.ext_iff.mp hS i).mpr (by simp)
      simpa using this
    have hj : att (e j) = a := by
      have := (Finset.ext_iff.mp hS j).mpr (by simp)
      simpa using this
    have hsub : ({ep 0, NE (e i), NE (e j)} : Set E(N.datum.graph)) ⊆
        N.datum.graph.ndEdges (B a).val := by
      rintro z (rfl | rfl | rfl)
      · exact ⟨hε0inc a, hepnd 0⟩
      · exact ⟨hi ▸ hNEinc (e i), hNEnd _⟩
      · exact ⟨hj ▸ hNEinc (e j), hNEnd _⟩
    have hNij : NE (e i) ≠ NE (e j) := fun h' ↦ hij (e.injective (hNEinj h'))
    have h3 : ({ep 0, NE (e i), NE (e j)} : Set E(N.datum.graph)).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨_, _, _, hε0NE _, hε0NE _, hNij, rfl⟩
    have heq := Set.eq_of_subset_of_ncard_le hsub
      (by rw [h3, ← ndDegree_eq_ncard_ndEdges, hnd3]) (Set.toFinite _)
    have hloc := (DTMorphism.local_r0_nd3 hcmN hdngN (hrB a) (hnd3 a)).2.2
    rw [← heq, finsum_mem_insert _ (by rintro (h' | h') <;> exact hε0NE _ h') (Set.toFinite _),
      finsum_mem_pair hNij] at hloc
    rw [hS, Finset.sum_pair hij, ← hvs a, ← hes 0, ← hNEidx, ← hNEidx]
    change N.datum.edgeIndex (ep 0) + (N.datum.edgeIndex (NE (e i)) +
      N.datum.edgeIndex (NE (e j))) = 2 * N.datum.vertexIndex (B a) + 1 at hloc
    omega
  have hkle : ∀ a i, att (e i) = a → M₀.edgeIndex (e i).val ≤ vs a := fun a i hi ↦ by
    rw [← hNEidx, ← hvs a]
    exact N.datum.toDTMorphism.edgeIndex_le_vertexIndex (hi ▸ hNEinc (e i))
  have hcle : ∀ a, es 0 ≤ vs a := fun a ↦ by
    rw [← hes, ← hvs]
    exact N.datum.toDTMorphism.edgeIndex_le_vertexIndex (hε0inc a)
  have hc1 : 1 ≤ es 0 := by
    rw [← hes]
    exact N.datum.edgeIndex_pos _
  -- the label: the edge of `H(N)` through `e₁` is `{e₁}` (both ends trivalent in `G̃`), above `t₁`
  obtain ⟨hNh, hmem, hsrc⟩ := hlab 0
  have hdeg3 : ∀ a, N.datum.graph.deleteDangling.degree (B a).val = 3 := fun a ↦ by
    rw [degree_eq_incidenceCount]
    exact hnd3 a
  have hstep : ∀ a b, ChainStep N.datum.graph a b → a ∈ ({(ep 0).val} : Set _) →
      b ∈ ({(ep 0).val} : Set _) := by
    rintro a b ⟨w, hw2, hwa, -⟩ ha
    exfalso
    rw [Set.mem_singleton_iff.mp ha] at hwa
    rcases (deleteDangling_inc_iff.mp hwa).1.eq_or_eq_of_isLink hl0 with h' | h' <;>
      rw [h', hdeg3] at hw2 <;> omega
  have hchain : ∀ ε ∈ hNh.val, ε.1 = N.edge := by
    intro ε hε
    rw [val_eq_chain_of_mem hmem] at hε
    rw [Set.mem_singleton_iff.mp (chain_subset_of_forall_chainStep hstep rfl hε)]
    exact hep1 0
  have hlabel : el 0 = L.source h₁ := by
    have heq := N.free_subsingleton hgN hNh (N.labelling.source.symm (L.source h₁)) hchain
      (fun ε hε ↦ CompatibleMember.fst_eq_edge_of_mem_source_symm hg hgN f hf hh₁ hε)
    rw [← hsrc, heq, Equiv.apply_symm_apply]
  -- the sides: the `e i` at `B a` are those below `N.side f (B a).1`
  have hside : ∀ a : Fin 2, N.side f (B a).val.1 ∩ W4.edgesAt t u =
      (fun i ↦ (e i).val.val.1) '' ↑(Finset.univ.filter fun i ↦ att (e i) = a) := by
    intro a
    obtain ⟨y', hya⟩ : ∃ y' : V(N.tree), N.tree.IsLink N.edge.val (B a).val.1.val y'.val := by
      rcases hk01 a with rfl | rfl
      · exact ⟨_, hT⟩
      · exact ⟨_, hT.symm⟩
    have hfst : ∀ i, (B (att (e i))).val.1 = (B a).val.1 ↔
        (e i).val.val.1 ∈ N.side f (B a).val.1 := fun i ↦
      W4.fst_eq_iff_mem_side h huv hg hcmM N hcmN f hya hAW ((hBr _).mp ⟨_, rfl⟩).1
        (e i).prop.1 (hatt (e i))
    ext s
    simp only [Set.mem_inter_iff, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs, hsW⟩
      obtain ⟨i, rfl⟩ := exists_eq_of_mem_edgesAt huv hM h hg hH hw hA e hsW
      refine ⟨i, ?_, rfl⟩
      have h' := (hfst i).mpr hs
      change att (e i) = a
      rcases hk01 a with rfl | rfl <;> rcases hk01 (att (e i)) with h'' | h'' <;>
        rw [h''] at h' ⊢
      · exact absurd h'.symm hne01
      · exact absurd h' hne01
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(hfst i).mp (by rw [show att (e i) = a from hi]), ?_⟩
      have := M₀.toDTMorphism.map_inc (x := A) (e i).prop.1
      rw [hAW] at this
      exact this
  refine ⟨vs, es 0, att, fun a ↦ (B a).val.1, ?_, hc1, hcle, hsumB, hkle, hcard2,
    fun a ↦ ⟨?_, hside a⟩⟩
  · have hes' : es = ![es 0] := funext fun i ↦ by fin_cases i; rfl
    have hel' : el = ![L.source h₁] := funext fun i ↦ by fin_cases i; exact hlabel
    rw [hes', hel']
    rfl
  · rcases hk01 a with rfl | rfl
    · exact hT.inc_left
    · exact hT.inc_right

/-- Var26, §5.2 (L1329–1462), C row: every member of `P*(M₀)`, read through a compatible
identification, has a listed datum: its side and its picture at `A` are those of
`DV19.GluingDatum.V4.exists_member_of_listed`. -/
theorem members_complete (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (he : Monotone fun i ↦ M₀.edgeIndex (e i).val) (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) :
    ∃ pK ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A),
      ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = (fun i ↦ (e i).val.val.1) '' ↑pK.1 ∧
        N.HasPictureVia f A (picture e pK.1 pK.2 (L.source h₁)) := by
  classical
  have hAnd : ¬ M₀.graph.IsDanglingVertex A.val := fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega
  obtain ⟨P, hP⟩ := CompatibleMember.exists_hasPictureVia hM hg A hAnd N hN f
  obtain ⟨vs, c, att, z, rfl, hc₁, hcle, hsumB, hkle, hcard2, hz⟩ :=
    facts_of_hasPictureVia L huv hM h hg hH hw hA e h₁ hh₁ N hN f hf hP
  have hsum := sum_edgeIndex_eq huv hM h hg hH hw hA e
  set p : Finset (Fin 4) := Finset.univ.filter fun i ↦ att (e i) = 0 with hpdef
  have hp0 : ∀ i, i ∈ p ↔ att (e i) = 0 := fun i ↦ by simp [p]
  have hpc : (Finset.univ.filter fun i ↦ att (e i) = 1) = pᶜ := by
    ext i
    rw [Finset.mem_compl, hp0]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize att (e i) = w
    fin_cases w <;> simp
  have hp1 : ∀ i, i ∉ p ↔ att (e i) = 1 := fun i ↦ by
    rw [← Finset.mem_compl, ← hpc]
    simp
  have hs1 := hsumB 1
  rw [hpc] at hs1
  have hc2 := hcard2 1
  rw [hpc] at hc2
  have hz1 := (hz 1).2
  rw [hpc] at hz1
  by_cases hnorm : ∑ i ∈ p, M₀.edgeIndex (e i).val < ∑ i ∈ pᶜ, M₀.edgeIndex (e i).val ∨
      (∑ i ∈ p, M₀.edgeIndex (e i).val = ∑ i ∈ pᶜ, M₀.edgeIndex (e i).val ∧ 0 ∈ p)
  · -- `B 0 = A₋`
    obtain ⟨hl, e0, e1, ec⟩ := mem_listed_of_sizes he (hcard2 0) hnorm hsum (hsumB 0) hs1
      (hcle 0) hc₁ (fun i hi ↦ hkle 0 i ((hp0 i).mp hi)) (fun i hi ↦ hkle 1 i ((hp1 i).mp hi))
    refine ⟨_, hl, z 0, (hz 0).1, (hz 0).2, ?_⟩
    rw [← eq_picture e0 e1 ec fun x ↦ by rw [hp0, Equiv.apply_symm_apply]]
    exact hP
  · -- `B 1 = A₋`: read the picture backwards
    have hnorm' : ∑ i ∈ pᶜ, M₀.edgeIndex (e i).val < ∑ i ∈ pᶜᶜ, M₀.edgeIndex (e i).val ∨
        (∑ i ∈ pᶜ, M₀.edgeIndex (e i).val = ∑ i ∈ pᶜᶜ, M₀.edgeIndex (e i).val ∧ 0 ∈ pᶜ) := by
      rw [compl_compl, Finset.mem_compl]
      push Not at hnorm
      by_cases h0 : 0 ∈ p
      · exact .inl (lt_of_le_of_ne hnorm.1 fun h' ↦ (hnorm.2 h'.symm) h0)
      · rcases lt_or_eq_of_le hnorm.1 with h' | h'
        · exact .inl h'
        · exact .inr ⟨h', h0⟩
    have hs0 : 2 * vs 0 + 1 = c + ∑ i ∈ pᶜᶜ, M₀.edgeIndex (e i).val := by
      rw [compl_compl]
      exact hsumB 0
    obtain ⟨hl, e0, e1, ec⟩ := mem_listed_of_sizes he hc2 hnorm' hsum hs1 hs0
      (hcle 1) hc₁ (fun i hi ↦ hkle 1 i ((hp1 i).mp (Finset.mem_compl.mp hi)))
      (fun i hi ↦ hkle 0 i ((hp0 i).mp (not_not.mp (Finset.mem_compl.not.mp hi))))
    refine ⟨_, hl, z 1, (hz 1).1, hz1, ?_⟩
    have hrev : (⟨1, vs, ![c], ![L.source h₁], att⟩ : LocalPicture M₀ A m).reverse =
        ⟨1, fun i ↦ vs i.rev, ![c], ![L.source h₁], fun x ↦ (att x).rev⟩ := by
      simp only [LocalPicture.reverse, LocalPicture.mk.injEq, heq_eq_eq, true_and]
      refine ⟨?_, ?_, trivial⟩ <;> funext i <;> fin_cases i <;> rfl
    have hP' := hP.reverse
    rw [hrev, eq_picture (vs := fun i ↦ vs i.rev) e0 e1 ec fun x ↦ by
      rw [Finset.mem_compl, hp0, Equiv.apply_symm_apply]
      generalize att x = w
      fin_cases w <;> decide] at hP'
    exact hP'

end Statements

end V4

end GluingDatum

end DV19
