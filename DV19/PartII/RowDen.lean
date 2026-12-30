/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Mult
public import DV19.ForMathlib.Graph.LeafContract

/-!
# The column of the contracted edge and the leaves (Var26, Lemma 5.2(2))

Local facts behind Var26, Lemma 5.2(2) (L1303–1322), for a change-minimal `φ : G → T` with
dangling-no-glue and pass-once, every vertex of `G` of non-dangling valency at most 3, an edge `t`
of `T`, and an edge `h₁` of `H(φ)` lying wholly above `t` (in Part II, the edge of `H` that the
limit at `t` contracts).

* **The free row** (`DV19.DTMorphism.edgeLengthMatrixRat_eq_two`,
  `DV19.DTMorphism.edgeLengthMatrixRat_eq_inv`): if `t` ends at a leaf of `T`, the entry of `A_φ`
  at `h₁` and `t` is `2` (Remark 51: one vertex above the leaf, divalent, with two edges of
  index 1, both in `h₁`); otherwise pass-once makes `h₁` a single edge `e`, and the entry is
  `1 / |e|`.
* **The other rows** (`DV19.DTMorphism.den_edgeLengthMatrixRat_eq_one_or`): for an edge `h` of
  `H(φ)` not wholly above `t`, the entry `a_{ht}` is an integer or equals an entry `a_{hs}` of the
  same row with `s ≠ t`. So the row's least common denominator does not need the column of `t`.
  If `t` ends at a leaf, every edge above `t` has index 1. Otherwise `h` has at most one edge `e`
  above `t` (pass-once), and an end `C` of `e` is divalent in `G̃` (else `h = {e}` would lie above
  `t`). The end `P` of the single edge of `h₁` above `φ(C)` has `nd(P) = 3`, and if
  `val φ(C) = 2` then `r(P) ≥ 1` (Prop. 57, case r0-nd3, needs `val = 3`); with
  `r(C) + r(P) ≤ ch φ(C) = 3 - val φ(C)` this gives `r(C) = 0`. Then (Prop. 57, case r0-nd2) the
  other non-dangling edge `f` of `C` lies in `h`, above some `s ≠ t`, with `|f| = |e|`; either
  `s` ends at a leaf and `|f| = 1`, or pass-once gives `a_{hs} = 1 / |f| = a_{ht}`.
* **Leaves** (`Graph.ncard_setOf_degree_eq_one_contract`, `Graph.Iso.ncard_setOf_degree_eq_one`):
  contracting an edge `xy` whose contracted vertex has valency at least 2 loses exactly the leaves
  among `x`, `y` (at most one); isomorphic graphs have equally many leaves.

The argument is local and uses no picture of the fibre.

## Main statements

* `DV19.DTMorphism.edgeLengthMatrixRat_eq_two`, `DV19.DTMorphism.edgeLengthMatrixRat_eq_inv`.
* `DV19.DTMorphism.den_edgeLengthMatrixRat_eq_one_or`.
* `Graph.ncard_setOf_degree_eq_one_contract` (with `_of_inc`, `_of_forall`),
  `Graph.Iso.ncard_setOf_degree_eq_one`.
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T)

/-- An entry of `A_φ` over `ℚ` as a finite sum, over a `Finset` listing the edges of `h` above
`t`. -/
theorem edgeLengthMatrixRat_eq_sum_of_iff {h : E(combinatorialType G)} {t : E(T)}
    (s : Finset E(G)) (hs : ∀ e : E(G), e.val ∈ h.val ∧ φ.edgeMap e = t ↔ e ∈ s) :
    φ.edgeLengthMatrixRat h t = ∑ e ∈ s, (1 : ℚ) / φ.edgeIndex e :=
  finsum_cond_eq_sum_of_cond_iff _ fun {e} _ ↦ hs e

/-- An edge of `G` has an end above each end of its image. -/
theorem exists_vertexMap_eq_of_inc {e : E(G)} {w : V(T)} (hw : T.Inc (φ.edgeMap e).val w.val) :
    ∃ A : V(G), φ.vertexMap A = w ∧ G.Inc e.val A.val := by
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet e.prop
  have hT := φ.map_isLink (e := e) (x := ⟨x, hxy.left_mem⟩) (y := ⟨y, hxy.right_mem⟩) hxy
  rcases hw.eq_or_eq_of_isLink hT with h | h
  · exact ⟨⟨x, hxy.left_mem⟩, Subtype.ext h.symm, hxy.inc_left⟩
  · exact ⟨⟨y, hxy.right_mem⟩, Subtype.ext h.symm, hxy.inc_right⟩

/-- DV19, Remark 51, for the edges of `H`: an edge of an edge of `H(φ)` above an edge of `T` at a
change-minimal leaf has index 1 (its end above the leaf is not dangling). -/
theorem edgeIndex_eq_one_of_inc_leaf [Finite V(G)] [Finite E(G)] [Finite E(T)]
    (hG : G.Connected) (hcm : φ.IsChangeMinimal) {h : E(combinatorialType G)} {e : E(G)}
    (he : e.val ∈ h.val) {w : V(T)} (hw : T.Inc (φ.edgeMap e).val w.val)
    (hw1 : T.degree w.val = 1) : φ.edgeIndex e = 1 := by
  obtain ⟨A, hA, hAe⟩ := φ.exists_vertexMap_eq_of_inc hw
  have hnd := not_isDanglingVertex_of_inc (mem_edgeSet_deleteDangling_of_mem he) hAe
  exact (IsChangeMinimalAt.of_degree_eq_one φ hG hw1 (hcm w) hA hnd).2.2.2.2 e _ hw rfl

/-- Pass-once at `h`, for an edge `t` with no end a leaf: `h` has at most one edge above `t`. -/
theorem eq_of_passOnceAt {h : E(combinatorialType G)} (hpo : φ.PassOnceAt h) {t : E(T)}
    (ht : ∀ w : V(T), T.Inc t.val w.val → T.degree w.val ≠ 1) {e e' : E(G)} (he : e.val ∈ h.val)
    (het : φ.edgeMap e = t) (he' : e'.val ∈ h.val) (het' : φ.edgeMap e' = t) : e = e' :=
  hpo ⟨he, fun w hw ↦ ht w (het ▸ hw)⟩ ⟨he', fun w hw ↦ ht w (het' ▸ hw)⟩ (het.trans het'.symm)

/-- With pass-once, an edge `e` of `h` above an edge `t` with no end a leaf is the only one, so
`a_{ht} = 1 / |e|`. -/
theorem edgeLengthMatrixRat_eq_inv (hpo : φ.PassOnce) {h : E(combinatorialType G)} {t : E(T)}
    (ht : ∀ w : V(T), T.Inc t.val w.val → T.degree w.val ≠ 1) {e : E(G)} (he : e.val ∈ h.val)
    (het : φ.edgeMap e = t) : φ.edgeLengthMatrixRat h t = 1 / φ.edgeIndex e := by
  classical
  rw [φ.edgeLengthMatrixRat_eq_sum_of_iff {e} fun e' ↦ ?_, Finset.sum_singleton]
  rw [Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ φ.eq_of_passOnceAt (hpo h) ht h1 h2 he het, fun h' ↦ h' ▸ ⟨he, het⟩⟩

/-- Var26, proof of Lemma 5.2 (L1309–1316), Base II: an edge `h` of `H(φ)` lying wholly above an
edge `t` at a change-minimal leaf `u` of `T` has `a_{ht} = 2`. By Remark 51 the only non-dangling
vertex `X` above `u` is divalent with edges of index 1; every edge of `h` meets `X`, and both edges
at `X` lie in `h` (`X` is divalent in `G̃`). The paper's fold `A₁ – C – A₂`. -/
theorem edgeLengthMatrixRat_eq_two [Finite V(G)] [Finite E(G)] [Finite E(T)]
    (hG : G.Connected) (hcm : φ.IsChangeMinimal) {h : E(combinatorialType G)} {t : E(T)}
    {u : V(T)} (hu : T.Inc t.val u.val) (hu1 : T.degree u.val = 1)
    (hh : ∀ e : E(G), e.val ∈ h.val → φ.edgeMap e = t) : φ.edgeLengthMatrixRat h t = 2 := by
  classical
  -- an edge `e₀` of `h`, and its end `X` above `u`
  obtain ⟨e₀, he₀D, hh₀⟩ := exists_eq_chain_of_mem_edgeSet h.prop
  have he₀h : e₀ ∈ h.val := hh₀ ▸ mem_chain_self he₀D
  set f₀ : E(G) := ⟨e₀, edgeSet_deleteDangling_subset he₀D⟩
  obtain ⟨X, hXu, hXe⟩ := φ.exists_vertexMap_eq_of_inc (e := f₀) ((hh f₀ he₀h).symm ▸ hu)
  have hXnd := not_isDanglingVertex_of_inc he₀D hXe
  obtain ⟨-, hX2, -, huniq, hidx⟩ :=
    IsChangeMinimalAt.of_degree_eq_one φ hG hu1 (hcm u) hXu hXnd
  have hXD := deleteDangling_incidenceSet_eq_of_degree_eq_two hG X.prop hXnd hX2
  obtain ⟨a, b, hab, hinc⟩ := exists_inc_iff_of_degree_eq_two hX2
  -- every edge of `h` meets `X`
  have hmeet : ∀ e : E(G), e.val ∈ h.val → G.Inc e.val X.val := by
    intro e he
    obtain ⟨Y, hYu, hYe⟩ := φ.exists_vertexMap_eq_of_inc (e := e) ((hh e he).symm ▸ hu)
    rw [huniq Y hYu (not_isDanglingVertex_of_inc (mem_edgeSet_deleteDangling_of_mem he) hYe)] at hYe
    exact hYe
  -- both edges at `X` lie in `h`
  have hD : ∀ c : E(G), G.Inc c.val X.val → G.deleteDangling.Inc c.val X.val := fun c hc ↦ by
    have : c.val ∈ G.incidenceSet X.val := hc
    rw [← hXD.1] at this
    exact this
  have he₀X : G.deleteDangling.Inc e₀ X.val := hD f₀ hXe
  have hmem : ∀ c : E(G), G.Inc c.val X.val → c.val ∈ h.val := fun c hc ↦ by
    rw [val_eq_chain_of_mem he₀h]
    exact mem_chain_of_inc hXD.2 he₀X (hD c hc)
  have ha := hmem a ((hinc a).mpr (.inl rfl))
  have hb := hmem b ((hinc b).mpr (.inr rfl))
  rw [φ.edgeLengthMatrixRat_eq_sum_of_iff {a, b} fun e ↦ ?_, Finset.sum_pair hab,
    hidx a t hu (hh a ha), hidx b t hu (hh b hb)]
  · norm_num
  · rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun he ↦ (hinc e).mp (hmeet e he.1), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨ha, hh _ ha⟩
    · exact ⟨hb, hh _ hb⟩

/-- Var26, proof of Lemma 5.2(2) (L1316–1322): the row denominators off the contracted edge of
`H`. Let `h₁` be an edge of `H(φ)` lying wholly above `t`, and `h` an edge of `H(φ)` that does not.
Then `a_{ht}` is an integer, or it equals `a_{hs}` for some edge `s ≠ t` of `T`. So the least
common denominator of the row of `h` is that of its entries off the column of `t`.

The hypotheses are those of a member of `P*(M₀)`: change-minimal, dangling-no-glue, pass-once,
and `nd ≤ 3` (from `|E(H)| = 3g - 3`). The proof is in the module docstring. -/
theorem den_edgeLengthMatrixRat_eq_one_or [Finite V(G)] [Finite E(G)] [Finite E(T)]
    (hG : G.Connected) (hcm : φ.IsChangeMinimal) (hdng : φ.DanglingNoGlue) (hpo : φ.PassOnce)
    (h3 : ∀ x, G.ndDegree x ≤ 3) {t : E(T)} {h₁ h : E(combinatorialType G)}
    (hh₁ : ∀ e : E(G), e.val ∈ h₁.val → φ.edgeMap e = t)
    (hh : ¬ ∀ e : E(G), e.val ∈ h.val → φ.edgeMap e = t) :
    (φ.edgeLengthMatrixRat h t).den = 1 ∨
      ∃ s, s ≠ t ∧ φ.edgeLengthMatrixRat h t = φ.edgeLengthMatrixRat h s := by
  classical
  have := Fintype.ofFinite E(G)
  -- no edge of `h` above `t`: the entry is `0`
  by_cases hex : ∃ e : E(G), e.val ∈ h.val ∧ φ.edgeMap e = t
  swap
  · left
    have h0 : φ.edgeLengthMatrixRat h t = 0 := by
      rw [φ.edgeLengthMatrixRat_eq_sum_of_iff ∅ fun e ↦ ?_, Finset.sum_empty]
      simp only [Finset.notMem_empty, iff_false]
      exact fun he ↦ hex ⟨e, he⟩
    rw [h0, Rat.den_zero]
  obtain ⟨e, heh, het⟩ := hex
  -- Case {leaf}: `t` ends at a leaf, so every edge above `t` has index 1
  by_cases hleaf : ∃ w : V(T), T.Inc t.val w.val ∧ T.degree w.val = 1
  · left
    obtain ⟨w, hw, hw1⟩ := hleaf
    rw [φ.edgeLengthMatrixRat_eq_sum_of_iff
        (Finset.univ.filter fun e ↦ e.val ∈ h.val ∧ φ.edgeMap e = t) (fun e ↦ by simp),
      Finset.sum_congr rfl (g := fun _ ↦ (1 : ℚ)) fun e' he' ↦ ?_, Finset.sum_const,
      nsmul_eq_mul, mul_one, Rat.den_natCast]
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp he').2
    rw [φ.edgeIndex_eq_one_of_inc_leaf hG hcm h1 (h2.symm ▸ hw) hw1, Nat.cast_one, div_one]
  push Not at hleaf
  -- Case {no leaf}: pass-once, `e` is the only edge of `h` above `t`
  have hent := φ.edgeLengthMatrixRat_eq_inv hpo hleaf heh het
  have heD : e.val ∈ E(G.deleteDangling) := mem_edgeSet_deleteDangling_of_mem heh
  -- an end `C` of `e` is divalent in `G̃`, else the chain `h` would be `{e}`, above `t`
  obtain ⟨C, hCe, hC2⟩ : ∃ C : V(G), G.deleteDangling.Inc e.val C.val ∧
      G.deleteDangling.degree C.val = 2 := by
    by_contra hno
    push Not at hno
    refine hh fun e' he' ↦ ?_
    have hsub : chain G e.val ⊆ {e.val} := chain_subset_of_forall_chainStep
      (fun a b ⟨x, hx, ha, _⟩ ha' ↦ by
        rw [Set.mem_singleton_iff] at ha'
        subst ha'
        exact absurd hx (hno ⟨x, vertexSet_deleteDangling_subset ha.vertex_mem⟩ ha))
      (Set.mem_singleton _)
    rw [val_eq_chain_of_mem heh] at he'
    rw [show e' = e from Subtype.ext (hsub he')]
    exact het
  have hCG : G.Inc e.val C.val := by
    obtain ⟨y, hy⟩ := hCe
    exact ⟨y, (deleteDangling_isLink.mp hy).1⟩
  have hwt : T.Inc t.val (φ.vertexMap C).val := het ▸ φ.map_inc hCG
  have hCnd : G.ndDegree C.val = 2 := by rw [ndDegree, ← degree_eq_incidenceCount]; exact hC2
  -- the end `P` of the edge `e₁` of `h₁` above `φ(C)`
  obtain ⟨e₁, he₁D, hh₁e⟩ := exists_eq_chain_of_mem_edgeSet h₁.prop
  have he₁h : e₁ ∈ h₁.val := hh₁e ▸ mem_chain_self he₁D
  set f₁ : E(G) := ⟨e₁, edgeSet_deleteDangling_subset he₁D⟩
  have hf₁t : φ.edgeMap f₁ = t := hh₁ f₁ he₁h
  obtain ⟨P, hPw, hPe⟩ := φ.exists_vertexMap_eq_of_inc (e := f₁) (hf₁t.symm ▸ hwt)
  have hPnd : ¬ G.IsDanglingVertex P.val := not_isDanglingVertex_of_inc he₁D hPe
  -- `nd(P) = 3`: if `P` were divalent in `G̃`, its other edge would be a second edge of `h₁`
  -- above `t`, against pass-once
  have hP3 : G.ndDegree P.val = 3 := by
    have h2 := two_le_ndDegree_of_not_isDanglingVertex hG P.prop hPnd
    have := h3 P.val
    suffices G.ndDegree P.val ≠ 2 by omega
    intro hP2
    have hPD2 : G.deleteDangling.degree P.val = 2 := by
      rw [degree_eq_incidenceCount]; exact hP2
    obtain ⟨a, b, hab, hinc⟩ := exists_inc_iff_of_degree_eq_two hPD2
    have hPe' : G.deleteDangling.Inc e₁ P.val := hPe.deleteDangling (not_isDanglingEdge_of_mem he₁D)
    obtain ⟨c, hcP, hce⟩ : ∃ c : E(G.deleteDangling), G.deleteDangling.Inc c.val P.val ∧
        c.val ≠ e₁ := by
      rcases (hinc ⟨e₁, he₁D⟩).mp hPe' with h' | h'
      · exact ⟨b, (hinc b).mpr (.inr rfl), fun hb ↦ hab (h'.symm.trans (Subtype.ext hb.symm))⟩
      · exact ⟨a, (hinc a).mpr (.inl rfl), fun ha ↦ hab ((Subtype.ext ha).trans h')⟩
    have hch : c.val ∈ h₁.val := by
      rw [val_eq_chain_of_mem he₁h]
      exact mem_chain_of_inc hPD2 hPe' hcP
    set c' : E(G) := ⟨c.val, edgeSet_deleteDangling_subset c.prop⟩
    exact hce (congrArg Subtype.val
      (φ.eq_of_passOnceAt (hpo h₁) hleaf (e := c') hch (hh₁ c' hch) he₁h hf₁t))
  -- `r(C) = 0`: `r(C) + r(P) ≤ ch φ(C) = 3 - val φ(C)`, and `r(P) ≥ 1` when `val φ(C) = 2`
  have hCP : C ≠ P := by
    rintro rfl
    omega
  have hsum := φ.r_add_r_le_change hCP hPw.symm
  have hch := hcm (φ.vertexMap C)
  unfold IsChangeMinimalAt at hch
  have hdeg1 := φ.one_le_degree_of_inc hCG
  have hw1 := hleaf _ hwt
  have hrP : T.degree (φ.vertexMap C).val = 2 → 1 ≤ φ.r P := fun hw2 ↦ by
    by_contra hlt
    have hr0 : φ.r P = 0 := by have := φ.r_nonneg P; omega
    have := (local_r0_nd3 hcm hdng hr0 hP3).2.1
    rw [hPw] at this
    omega
  have hrC : φ.r C = 0 := by
    have := φ.r_nonneg C
    have := φ.r_nonneg P
    by_cases hw2 : T.degree (φ.vertexMap C).val = 2
    · have := hrP hw2
      omega
    · omega
  -- Prop. 57 (r0-nd2) at `C`: its other non-dangling edge `f` has index `|e|`, lies above some
  -- `s ≠ t`, and lies in `h`
  obtain ⟨hinj, -, hidx⟩ := local_r0_nd2 hcm hdng hrC hCnd
  have heC : e ∈ G.ndEdges C.val := ⟨hCG, not_isDanglingEdge_of_mem heD⟩
  obtain ⟨f, hfC, hfe⟩ : ∃ f ∈ G.ndEdges C.val, f ≠ e := by
    have hCnd' := hCnd
    rw [ndDegree_eq_ncard_ndEdges, Set.ncard_eq_two] at hCnd'
    obtain ⟨x, y, hxy, hs⟩ := hCnd'
    rw [hs] at heC ⊢
    rcases heC with rfl | rfl
    · exact ⟨y, by simp, hxy.symm⟩
    · exact ⟨x, by simp, hxy⟩
  have hft : φ.edgeMap f ≠ t := fun h' ↦ hfe (hinj hfC heC (h'.trans het.symm))
  have hmf : φ.edgeIndex f = φ.edgeIndex e := (hidx f hfC).trans (hidx e heC).symm
  have hfh : f.val ∈ h.val := by
    rw [val_eq_chain_of_mem heh]
    exact mem_chain_of_inc hC2 hCe (hfC.1.deleteDangling hfC.2)
  by_cases hsleaf : ∃ x : V(T), T.Inc (φ.edgeMap f).val x.val ∧ T.degree x.val = 1
  · -- Case {s at a leaf}: `|f| = 1`, so `a_{ht} = 1`
    left
    obtain ⟨x, hx, hx1⟩ := hsleaf
    rw [hent, ← hmf, φ.edgeIndex_eq_one_of_inc_leaf hG hcm hfh hx hx1, Nat.cast_one, div_one,
      Rat.den_one]
  · -- Case {s not at a leaf}: pass-once, `a_{hs} = 1 / |f| = a_{ht}`
    push Not at hsleaf
    right
    refine ⟨φ.edgeMap f, hft, ?_⟩
    rw [hent, φ.edgeLengthMatrixRat_eq_inv hpo hsleaf hfh rfl, hmf]

end DTMorphism

end DV19
