/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.PictureCount
public import DV19.PartII.SplitPicture
public import DV19.PartII.PictureUnique
public import DV19.ForMathlib.Graph.WalkInc

/-!
# Part II, Case {v4-nd4}: valency-4 limits (Var26, §5.2)

Var26, §5.2 (L1329–1462). Let the limit `M₀` of `M ∈ 𝔽𝔻_g` at `t = uv` lose one edge of `H`, with
`val w₀ = 4`, and let `e 0, …, e 3` be the four non-dangling edges of `G₀` at the 4-valent vertex
`A` (the paper's `e₂, …, e₅`), in increasing index `k₂ ≤ k₃ ≤ k₄ ≤ k₅`. They lie above four distinct
edges of `T₀` (Case (r0-nd3) of DV19 Prop. 57, L1330).

A member puts two of them, `e_α, e_β`, at a vertex `A₋` above one end of its contracted edge, and
the other two, `e_γ, e_δ`, at `A₊` above the other end, joined by one edge `e₁` above `t₁`, with
`k_α + k_β ≤ k_γ + k_δ` (and `e₂` at `A₋` on a tie). With `|A₊| = |A| - K`, Lemma 2.20 gives `k₁ =
k_α + k_β - 1 - 2K` and `|A₋| = k_α + k_β - 1 - K`; the admissible `K` are `0 ≤ K ≤ min (k₂ - 1,
|A| - k₅)` on each of the three base trees, in both subcases {v4-nd4-1} (`k₅ + k₂ ≤ |A| + 1`) and
{v4-nd4-2} (`k₅ + k₂ > |A| + 1`). The base tree decides the Type. So each Type has `min (k₂ - 1,
|A| - k₅) + 1` members.

## Main definitions

* `DV19.GluingDatum.V4.picture`: the picture `A₋ –e₁– A₊` of the member with data `(p, K)`.
* `DV19.GluingDatum.V4.listed`: the data `(p, K)` of the members: `p` the pair at `A₋`.

## Main statements

* `DV19.GluingDatum.V4.injective_edge`: the four edges at `A` lie above distinct edges of `T₀`.
* `DV19.GluingDatum.V4.exists_member_of_listed` (E, PartII/W4Slot),
  `DV19.GluingDatum.V4.members_complete` (C, PartII/V4Rows).
* `DV19.GluingDatum.V4.hasSplitVia`: the member with data `(p, K)` has the Type of `p`.
* `DV19.GluingDatum.V4.card_filter_listed` (N): each Type has `min (k₂ - 1, |A| - k₅) + 1` data.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace V4

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A : V(M₀.graph)}

/-- Var26, §5.2 (L1338–1352). The picture of the member with data `(p, K)`: two vertices
`B₀ = A₋`, of size `k_α + k_β - 1 - K`, and `B₁ = A₊`, of size `|A| - K`, joined by `e₁` of size
`k_α + k_β - 1 - 2K` and label `ℓ` (that of the contracted edge of `H`); the edges `e i` with
`i ∈ p` (the paper's `e_α, e_β`) meet `A₋`, the others `A₊`. Here `k_α + k_β = ∑_{i ∈ p} k i`.
(`ℕ` subtraction: on the listed data `k₁ ≥ 1`, L1356–1460.) -/
noncomputable def picture (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (p : Finset (Fin 4)) (K : ℕ)
    (ℓ : Fin m) : LocalPicture M₀ A m where
  length := 1
  vertexSize := ![(∑ i ∈ p, M₀.edgeIndex (e i).val) - 1 - K, M₀.vertexIndex A - K]
  edgeSize := ![(∑ i ∈ p, M₀.edgeIndex (e i).val) - 1 - 2 * K]
  edgeLabel := ![ℓ]
  attach x := if e.symm x ∈ p then 0 else 1

/-- Var26, §5.2 (L1338–1352, L1462). The data `(p, K)` of the members, for the indices
`k i = |e i|` and `a = |A|`: `p` is a pair (the edges at `A₋`) with `∑_{i ∈ p} k i` below the sum
over the other pair, or equal to it with `e 0 ∈ p` (the paper's `α = 2` on a tie), and
`K ≤ min (k 0 - 1) (a - k 3)`. -/
def listed (k : Fin 4 → ℕ) (a : ℕ) : Finset (Finset (Fin 4) × ℕ) :=
  ((Finset.univ : Finset (Finset (Fin 4))) ×ˢ Finset.range (min (k 0 - 1) (a - k 3) + 1)).filter
    fun pK ↦ pK.1.card = 2 ∧ (∑ i ∈ pK.1, k i < ∑ i ∈ pK.1ᶜ, k i ∨
      (∑ i ∈ pK.1, k i = ∑ i ∈ pK.1ᶜ, k i ∧ 0 ∈ pK.1))

/-- At a wall with `|A| = 1` and all `k i = 1` (as happens at genus 4) there are three
data, one per Type, all with `K = 0`. -/
example : listed (fun _ ↦ 1) 1 = {({0, 1}, 0), ({0, 2}, 0), ({0, 3}, 0)} := by
  decide

/-- At the genus-4 wall with `|A| = 3` and `k = (2, 2, 2, 2)` there are two data per Type
(`K = 0, 1`): `2, 2, 2`. -/
example : (listed (fun _ ↦ 2) 3).card = 6 := by
  decide

/-- Degenerate: with `k 0 = 0` (no such edge exists, `k i ≥ 1`) the range of `K` is `{0}`. -/
example : (listed (fun _ ↦ 0) 0).card = 3 := by
  decide

omit [Fintype E(T)] in
/-- No edge of `T` other than `t` meets both ends `u`, `v` of `t`: in `T₀ = T / t` it would be a
loop at `w₀`. -/
theorem not_inc_and_inc {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (s : E(T.contract {t.val})) : ¬ (T.Inc s.val u.val ∧ T.Inc s.val v.val) := by
  rintro ⟨hu, hv⟩
  obtain ⟨y, hy⟩ := hu
  obtain ⟨y', hy'⟩ := hv
  obtain rfl : y = v.val := by
    rcases hy'.left_eq_or_eq hy with h' | h'
    · exact absurd h'.symm huv.ne
    · exact h'.symm
  have hl : (T.contract {t.val}).IsLink s.val (contractVertex {t.val} u).val
      (contractVertex {t.val} u).val := by
    refine contract_isLink.mpr ⟨⟨u.val, v.val, hy, rfl, ?_⟩, s.prop.2⟩
    rw [contractVertex_val]
    exact (mk_eq_mk_iff_of_isLink huv).mpr (.inr rfl)
  exact hl.ne rfl

section Statements

variable {u v : V(T)}

/-- Var26, §5.2, L1330 (Case (r0-nd3) of DV19 Prop. 57). If `val w₀ = 4`, the four non-dangling
edges of `G₀` at the 4-valent vertex lie above four distinct edges of `T₀`. -/
theorem injective_edge (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val) :
    Function.Injective fun i ↦ (e i).val.val.1 := by
  -- The paper applies (r0-nd3) to the two ends `A₁`, `A₂` of the contracted edge. We argue on the
  -- whole fibre `nd G_A` over `A` (a tree, `DV19.GluingDatum.isTree_ndFibre`): its vertices have
  -- `r ≤ r₀(A) = 4 - val w₀ = 0` and `nd ≤ 3` (`H(M)` is trivalent), so at most one of their
  -- non-dangling edges lies above any edge of `T` (Prop. 57). Two edges `e i ≠ e j` above one
  -- edge `s` of `T₀` come from edges of `G` at vertices `C ≠ C'` of the fibre. Each vertex of
  -- the fibre meets at most one of its edges (they lie above `t`), so `C`, `C'` are joined by
  -- one edge above `t` and lie above `u` and `v`. Then `s` meets `u` and `v`: a loop of `T₀`.
  classical
  have : Finite V(T) := Set.finite_coe_iff.mpr M.finite_vertexSet
  have : Finite E(T) := Set.finite_coe_iff.mpr M.finite_edgeSet
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hcm := hM.isChangeMinimal
  have hdng : M.toDTMorphism.DanglingNoGlue := hPM.2.2.2.1
  -- `A` is the vertex of Lemma 5.1, so `r₀(A) = 4 - val w₀ = 0`
  obtain ⟨A', hA'W, -, hA'r, hA'B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A' := by
    by_contra hne
    have := (hA'B A hne).1
    omega
  rw [hw] at hA'r
  -- every vertex of `G` has `nd ≤ 3`
  have hEM : (Nat.card E(combinatorialType M.graph) : ℤ) = 3 * M.graph.genus - 3 := by
    rw [hPM.2.1]; exact hPM.2.2.2.2.2.2
  have hnd3 := ndDegree_le_three_of_card M.connected_graph hM.two_le_genus hEM
  -- at a non-dangling vertex over `A`, at most one non-dangling edge lies above each edge of `T`
  have hone : ∀ C : V(M.graph), ContractsTo M₀ M C A → ¬ M.graph.IsDanglingVertex C.val →
      ∀ (s : E(T)), ∀ x ∈ M.graph.ndEdges C.val, ∀ y ∈ M.graph.ndEdges C.val,
        M.toDTMorphism.edgeMap x = s → M.toDTMorphism.edgeMap y = s → x = y := by
    intro C hC hCd s x hx y hy hxs hys
    have hr0 : M.toDTMorphism.r C = 0 := by
      have := h.r_le_of_contractsTo huv hg A hA'W hC
      have := M.toDTMorphism.r_nonneg C
      push_cast at hA'r
      omega
    have h2 := two_le_ndDegree_of_not_isDanglingVertex M.connected_graph C.prop hCd
    have hl := DTMorphism.ncard_ndEdges_edgeMap_le hcm hdng (A := C)
      (by have := hnd3 C.val; omega) s
    by_contra hxy
    have h2le : 2 ≤ {e ∈ M.graph.ndEdges C.val | M.toDTMorphism.edgeMap e = s}.ncard := by
      rw [← Set.ncard_pair hxy]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro z (rfl | rfl)
      exacts [⟨hx, hxs⟩, ⟨hy, hys⟩]
    rcases hl.2 h2le with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  -- the edges of `G` over the `e k`, and their ends over `A`
  have lift : ∀ k, ∃ C : V(M.graph), ContractsTo M₀ M C A ∧
      ¬ M.graph.IsDanglingVertex C.val ∧
      (⟨h.edgeOver (e k).val.val, M.mem_edgeSet_graph' _⟩ : E(M.graph)) ∈
        M.graph.ndEdges C.val := by
    intro k
    obtain ⟨C, hC, hinc⟩ := h.exists_inc_edgeOver (e k).prop.1
    have hnd : ¬ M.graph.IsDanglingEdge (h.edgeOver (e k).val.val) :=
      (h.isDanglingEdge_edgeOver_iff hg _).not.mpr (e k).prop.2
    refine ⟨C, hC, not_isDanglingVertex_of_inc ?_ hinc, hinc, hnd⟩
    rw [edgeSet_deleteDangling]
    exact ⟨M.mem_edgeSet_graph' _, hnd⟩
  intro i j hij
  simp only at hij
  by_contra hne
  obtain ⟨C, hC, hCd, hCe⟩ := lift i
  obtain ⟨C', hC', hC'd, hC'e⟩ := lift j
  have hne' : (⟨h.edgeOver (e i).val.val, M.mem_edgeSet_graph' _⟩ : E(M.graph)) ≠
      ⟨h.edgeOver (e j).val.val, M.mem_edgeSet_graph' _⟩ := fun h' ↦
    hne (e.injective (Subtype.ext (Subtype.ext (h.edgeOver_injective (congrArg Subtype.val h')))))
  have hmap : M.toDTMorphism.edgeMap ⟨h.edgeOver (e j).val.val, M.mem_edgeSet_graph' _⟩ =
      ofContractEdge (e i).val.val.1 := by
    change ofContractEdge (e j).val.val.1 = _
    rw [hij]
  by_cases hCC : C = C'
  · subst hCC
    exact hne' (hone C hC hCd _ _ hCe _ hC'e rfl hmap)
  -- `C`, `C'` are joined by an edge of the fibre
  have hAnd : ¬ M₀.graph.IsDanglingVertex A.val := by
    refine not_isDanglingVertex_of_inc ?_ (e i).prop.1
    rw [edgeSet_deleteDangling]
    exact ⟨(e i).val.prop, (e i).prop.2⟩
  have hCF : C.val ∈ V(ndFibre M₀ M A) := ⟨hCd, C.prop, hC⟩
  have hC'F : C'.val ∈ V(ndFibre M₀ M A) := ⟨hC'd, C'.prop, hC'⟩
  have huniq : ∀ X f f', (ndFibre M₀ M A).Inc f X → (ndFibre M₀ M A).Inc f' X → f = f' := by
    rintro X f f' ⟨Y, ⟨hfF, hfl⟩, hXF, -⟩ ⟨Y', ⟨hf'F, hf'l⟩, -, -⟩
    obtain ⟨hfG, hfnd, -, -⟩ := deleteDangling_isLink.mp hfl
    obtain ⟨hf'G, hf'nd, -, -⟩ := deleteDangling_isLink.mp hf'l
    exact congrArg Subtype.val (hone ⟨X, hXF.2.1⟩ hXF.2.2 hXF.1 t ⟨f, hfG.edge_mem⟩
      ⟨hfG.inc_left, hfnd⟩ ⟨f', hf'G.edge_mem⟩ ⟨hf'G.inc_left, hf'nd⟩ hfF hf'F)
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp ((connected_iff_forall_reachable.mp
    (isTree_ndFibre h hg A hAnd).connected).2 hCF hC'F)
  obtain ⟨z, hz⟩ := p.exists_isLink_of_forall_inc_eq huniq fun h' ↦ hCC (Subtype.ext h')
  -- so they lie above the two ends of `t`, which both meet the edge of `T` below `e i`, `e j`
  have hTC : T.Inc (e i).val.val.1.val C.val.1.val := (M.graph_inc.mp hCe.1).1
  have hTC' : T.Inc (e i).val.val.1.val C'.val.1.val := by
    have := (M.graph_inc.mp hC'e.1).1
    change T.Inc (e j).val.val.1.val _ at this
    rwa [← hij] at this
  rcases fst_of_isLink_ndFibre huv hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hTC
    rw [h2] at hTC'
    exact not_inc_and_inc huv _ ⟨hTC, hTC'⟩
  · rw [h1] at hTC
    rw [h2] at hTC'
    exact not_inc_and_inc huv _ ⟨hTC', hTC⟩

omit [(T.contract {t.val}).Loopless] in
/-- Var26, §5.2 (L1338, L1462): the member with the picture `DV19.GluingDatum.V4.picture e p K ℓ`
has the Type of `p`: it resolves `A` with the `e i`, `i ∈ p`, at one end. Its picture is one edge
between two trivalent vertices, which is the contracted edge of `H`. -/
theorem hasSplitVia (L : M.Labelling m m) (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (p : Finset (Fin 4)) (hp : p.card = 2) (K : ℕ) (ℓ : Fin m)
    (hP : N.HasPictureVia f A (picture e p K ℓ)) :
    N.HasSplitVia f A (e '' ↑p) := by
  -- The two vertices `A₋ = B₀`, `A₊ = B₁` each carry the edge `e₁` and two attached edges.
  have hcard (i : Fin 2) : Nat.card {x // (if e.symm x ∈ p then (0 : Fin 2) else 1) = i} =
      (Finset.univ.filter fun j ↦ (if j ∈ p then (0 : Fin 2) else 1) = i).card :=
    LocalPicture.natCard_attach_eq e (fun j ↦ if j ∈ p then (0 : Fin 2) else 1) i
  have h0 : (Finset.univ.filter fun j ↦ (if j ∈ p then (0 : Fin 2) else 1) = 0) = p := by
    ext j; by_cases hj : j ∈ p <;> simp [hj]
  have h1 : (Finset.univ.filter fun j ↦ (if j ∈ p then (0 : Fin 2) else 1) = 1) = pᶜ := by
    ext j; by_cases hj : j ∈ p <;> simp [hj]
  have hE (k : Fin 2) : Multiset.card ((picture e p K ℓ).edgesAt k) = 1 :=
    (picture e p K ℓ).edgesAt_of_length_eq_one rfl k ▸ rfl
  have hB₀ : Multiset.card ((picture e p K ℓ).edgesAt 0) +
      Nat.card {x // (picture e p K ℓ).attach x = 0} = 3 := by
    change Multiset.card ((picture e p K ℓ).edgesAt (0 : Fin 2)) +
      Nat.card {x // (if e.symm x ∈ p then (0 : Fin 2) else 1) = 0} = 3
    rw [hE, hcard, h0, hp]
  have hB₁ : Multiset.card ((picture e p K ℓ).edgesAt 1) +
      Nat.card {x // (picture e p K ℓ).attach x = 1} = 3 := by
    change Multiset.card ((picture e p K ℓ).edgesAt (1 : Fin 2)) +
      Nat.card {x // (if e.symm x ∈ p then (0 : Fin 2) else 1) = 1} = 3
    rw [hE, hcard, h1, Finset.card_compl, hp]
    rfl
  have key := CompatibleMember.hasSplitVia_of_hasPictureVia (P := picture e p K ℓ) hM hg N hN f
    hP 0 1 Fin.zero_lt_one hB₀ hB₁ (fun x ↦ by
      change (if e.symm x ∈ p then (0 : Fin 2) else 1) ≤ 0 ∨
        (1 : Fin 2) ≤ (if e.symm x ∈ p then (0 : Fin 2) else 1)
      split_ifs <;> decide)
  convert key using 1
  ext x
  change x ∈ e '' ↑p ↔ (if e.symm x ∈ p then (0 : Fin 2) else 1) ≤ 0
  rw [Set.mem_image_equiv, Finset.mem_coe]
  split_ifs with hx
  · exact iff_of_true hx (le_refl _)
  · exact iff_of_false hx (by decide)

omit [Fintype E(T)] [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The listed data are told apart by their pictures, even read backwards: a pair `p` at `A₋` is
recovered from the attachments, its complement is never also normalised (so no picture of a
listed datum is the reverse of another), and `K` is recovered from `|A₊| = |A| - K`. With
`DV19.GluingDatum.CompatibleMember.HasPictureVia.eq_or_eq_reverse`, distinct data are distinct
branches. -/
theorem eq_of_picture_eq_or_eq_reverse (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ : Fin m)
    {pK pK' : Finset (Fin 4) × ℕ}
    (hpK : pK ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A))
    (hpK' : pK' ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A))
    (h : picture e pK'.1 pK'.2 ℓ = picture e pK.1 pK.2 ℓ ∨
      picture e pK'.1 pK'.2 ℓ = (picture e pK.1 pK.2 ℓ).reverse) :
    pK' = pK := by
  obtain ⟨p, K⟩ := pK
  obtain ⟨p', K'⟩ := pK'
  simp only [listed, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range] at hpK hpK'
  rcases h with h | h
  · simp only [picture, LocalPicture.mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨hv, -, ha⟩ := h
    have hp : p' = p := by
      ext j
      have := congrFun ha (e j)
      simp only [Equiv.symm_apply_apply] at this
      by_cases hj : j ∈ p <;> by_cases hj' : j ∈ p' <;> simp_all
    subst hp
    have h1 := congrFun hv 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rw [Prod.mk.injEq]
    exact ⟨rfl, by omega⟩
  · simp only [picture, LocalPicture.reverse, LocalPicture.mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨-, -, -, ha⟩ := h
    have hp : p' = pᶜ := by
      ext j
      have := congrFun ha (e j)
      simp only [Equiv.symm_apply_apply] at this
      by_cases hj : j ∈ p <;> by_cases hj' : j ∈ p' <;> simp_all
    subst hp
    rw [compl_compl] at hpK'
    obtain ⟨-, -, h₁⟩ := hpK
    obtain ⟨-, -, h₂⟩ := hpK'
    rcases h₁ with h₁ | ⟨h₁, h₀⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₀'⟩
    · omega
    · omega
    · omega
    · exact absurd h₀' (Finset.mem_compl.not.mpr (not_not.mpr h₀))

end Statements

/-- Var26, §5.2 (L1462), N row: each Type has `min (k 0 - 1) (a - k 3) + 1` listed data. A Type is
a split `{p, pᶜ}` of the four edges with `e 0` and `e (s + 1)` together, and exactly one of `p`,
`pᶜ` is the pair at `A₋`. -/
theorem card_filter_listed (k : Fin 4 → ℕ) (a : ℕ) (s : Fin 3) :
    ((listed k a).filter fun pK ↦ pK.1 = {0, s.succ} ∨ pK.1ᶜ = {0, s.succ}).card =
      min (k 0 - 1) (a - k 3) + 1 := by
  set P : Finset (Fin 4) := {0, s.succ} with hP
  have hP2 : P.card = 2 := by fin_cases s <;> decide
  have h0 : (0 : Fin 4) ∈ P := Finset.mem_insert_self _ _
  -- the pair at `A₋` is `P` (which holds `e 0`) if its sum is at most the other's, else `Pᶜ`
  have key : ((listed k a).filter fun pK ↦ pK.1 = P ∨ pK.1ᶜ = P) =
      (if ∑ i ∈ P, k i ≤ ∑ i ∈ Pᶜ, k i then {P} else {Pᶜ}) ×ˢ
        Finset.range (min (k 0 - 1) (a - k 3) + 1) := by
    ext ⟨p, K⟩
    have hc : pᶜ = P ↔ p = Pᶜ := by rw [compl_eq_comm, eq_comm]
    simp only [listed, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, hc]
    split_ifs with h
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hK, -, hs⟩, rfl | rfl⟩
        · exact ⟨rfl, hK⟩
        · simp only [compl_compl, Finset.mem_compl, h0, not_true_eq_false, and_false,
            or_false] at hs
          omega
      · rintro ⟨rfl, hK⟩
        exact ⟨⟨hK, hP2, (lt_or_eq_of_le h).imp id fun h' ↦ ⟨h', h0⟩⟩, Or.inl rfl⟩
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hK, -, hs⟩, rfl | rfl⟩
        · omega
        · exact ⟨rfl, hK⟩
      · rintro ⟨rfl, hK⟩
        refine ⟨⟨hK, ?_, Or.inl ?_⟩, Or.inr rfl⟩
        · rw [Finset.card_compl, hP2]
          rfl
        · rw [compl_compl]
          omega
  rw [key, Finset.card_product]
  split_ifs <;> simp

end V4

end GluingDatum

end DV19
