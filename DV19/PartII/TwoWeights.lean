/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartIII.Loops
public import DV19.PartIII.RigidMinimal

/-!
# At most two weights along an edge of `H` (Var26, Prop. 2.25)

Var26, Prop. 2.25 (L427–436), for a full-dimensional `M` (the paper states it for every
morphism reached from `𝔽^d_g` by cycle-preserving limits, and reduces that to `𝔽^d_g`, L594). Let
an edge `h` of `H(M)` be the path `B₀ –e₀– B₁ – ⋯ –e_{ν−1}– B_ν` of edges of `G`.
1. If an edge of `h` lies above an edge of `T` at a leaf, then every edge of `h` has index 1, and
   an end of `h` lies above a vertex next to a leaf.
2. The indices along `h` take at most two values `k` and `k + 1`, monotonically.

The paper's proof (L594–610): adjacent indices differ by at most 1 (Prop. 57, cases r0–r2); with
a leaf edge, dangling-no-glue and DV19's Lemma 79 (`val u = 2`) or two equal columns of `A_M`
(`val u = 3`); otherwise a peak `(k, k+1, k)` or a double step `(k, k+1, k+2)` gives the local
part of Case {v2-r2-nd2-ka-1/2} (two equal columns) or {v2-r2-nd2-kb} (three dependent columns),
against full rank (PartIII/FullRank).

## The proof here

It stays inside `M`: no limits or regrowing. An inner vertex `X` of `h` is divalent in `G̃` (else
`h` is a loop), so Prop. 57 leaves three cases: (r0) equal indices, (r2) `X` above a leaf, both
indices 1, and (r1) `X` above a divalent vertex `v`, indices differing by 1. In case (r1), `X`
carries all the change at `v`, so every other vertex above `v` is in case (r0-nd2), and the
columns of the two edges at `v` agree off the row of `h`
(`DV19.DTMorphism.edgeLengthMatrix_eq_of_r_eq_one`). So each index change along `h` gives a
difference of two columns supported on the row of `h`. Against full rank:
* two such differences are dependent (`DV19.DTMorphism.HasFullRank.false_of_col_sub_two`), so
  the index changes at most once along `h`: this is item 2 when `h` passes over no leaf edge;
* the column of the edge `t` at a leaf is supported on the row of `h` (Remark 51), so with `t`
  no index change is possible at all (`DV19.DTMorphism.HasFullRank.false_of_col_sub`), and the
  indices are those of the edge above `t`, namely 1.
For the end of `h` in item 1: the fold `A – C – A'` of `h` above `t` (`C` above the leaf) has
`A` or `A'` as an end of `h`, unless both are inner; then their other edges lie above the two
edges `t₂ ≠ t₃` at `u` other than `t` (pass-once), and the columns of `t₂` and `t₃` agree off the
row of `h` (every other vertex above the trivalent `u` is in case (r0-nd2), with no edge above
`t`), which again contradicts full rank with the leaf column. Loops of `H` lie above a leaf edge
(PartIII/Loops).

The proofs work with a walk indexed by `ℕ`; the main statements translate from `Fin`.

## Main statements

* `DV19.GluingDatum.IsFD.edgeIndex_eq_one_of_leaf` (part 1).
* `DV19.GluingDatum.IsFD.edgeIndex_two_values` (part 2).
-/

@[expose] public section

open Graph

namespace DV19

/-- Var26, proof of Prop. 2.25 (L601–608), the bookkeeping. Let `a i` (`i < ν`) be a sequence of
naturals whose adjacent terms differ by at most 1 and change at most once. Then it takes at most
two values `k, k + 1`, monotonically in one of the two directions. -/
theorem exists_two_values_of_unique_change {ν : ℕ} (a : ℕ → ℕ)
    (hstep : ∀ i, i + 1 < ν → a i = a (i + 1) ∨ a i + 1 = a (i + 1) ∨ a (i + 1) + 1 = a i)
    (huniq : ∀ i j, i + 1 < ν → j + 1 < ν → a i ≠ a (i + 1) → a j ≠ a (j + 1) → i = j) :
    ∃ k, (∀ i, i < ν → a i = k ∨ a i = k + 1) ∧
      ((∀ i j, i ≤ j → j < ν → a i ≤ a j) ∨ (∀ i j, i ≤ j → j < ν → a j ≤ a i)) := by
  by_cases hp : ∃ p, p + 1 < ν ∧ a p ≠ a (p + 1)
  · obtain ⟨p, hpν, hpne⟩ := hp
    have hlo : ∀ i, i ≤ p → a i = a 0 := by
      intro i
      induction i with
      | zero => exact fun _ ↦ rfl
      | succ i ih =>
        intro hi
        rw [← ih (by omega)]
        by_contra hne
        have := huniq i p (by omega) hpν (Ne.symm hne) hpne
        omega
    have hhi : ∀ m, p + 1 + m < ν → a (p + 1 + m) = a (p + 1) := by
      intro m
      induction m with
      | zero => exact fun _ ↦ rfl
      | succ m ih =>
        intro hm
        rw [← ih (by omega)]
        by_contra hne
        have := huniq (p + 1 + m) p (by omega) hpν (fun h ↦ hne (by rw [h]; rfl)) hpne
        omega
    have hval : ∀ i, i < ν → (i ≤ p ∧ a i = a 0) ∨ (p < i ∧ a i = a (p + 1)) := by
      intro i hi
      by_cases hip : i ≤ p
      · exact .inl ⟨hip, hlo i hip⟩
      · obtain ⟨m, rfl⟩ : ∃ m, i = p + 1 + m := ⟨i - (p + 1), by omega⟩
        exact .inr ⟨by omega, hhi m hi⟩
    have hp0 := hlo p le_rfl
    rcases hstep p hpν with h | h | h
    · exact absurd h hpne
    · refine ⟨a 0, fun i hi ↦ ?_, .inl fun i j hij hj ↦ ?_⟩
      · rcases hval i hi with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega
      · rcases hval i (by omega) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
          rcases hval j hj with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega
    · refine ⟨a (p + 1), fun i hi ↦ ?_, .inr fun i j hij hj ↦ ?_⟩
      · rcases hval i hi with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega
      · rcases hval i (by omega) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
          rcases hval j hj with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega
  · push Not at hp
    have hall : ∀ i, i < ν → a i = a 0 := by
      intro i
      induction i with
      | zero => exact fun _ ↦ rfl
      | succ i ih => exact fun hi ↦ (hp i hi).symm.trans (ih (by omega))
    exact ⟨a 0, fun i hi ↦ .inl (hall i hi),
      .inl fun i j _ hj ↦ ((hall i (by omega)).trans (hall j hj).symm).le⟩

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  {φ : DTMorphism G T}

/-! ### Column relations against full rank -/

/-- Var26, proof of Prop. 2.25: a full-rank `A_φ` has no column relation in which a column `t₁`
has a nonzero coefficient and the other columns involved are different from `t₁`. -/
theorem HasFullRank.false_of_col_relation [Fintype E(T)] (hfr : φ.HasFullRank)
    {t₁ t₂ t₃ t₄ : E(T)} (h₂ : t₂ ≠ t₁) (h₃ : t₃ ≠ t₁) (h₄ : t₄ ≠ t₁) {a b c d : ℝ} (ha : a ≠ 0)
    (hrel : ∀ h, a * φ.edgeLengthMatrix h t₁ + b * φ.edgeLengthMatrix h t₂ +
      c * φ.edgeLengthMatrix h t₃ + d * φ.edgeLengthMatrix h t₄ = 0) : False := by
  classical
  have key := Fintype.linearIndependent_iff.mp hfr.linearIndependent
    (fun t ↦ (if t = t₁ then a else 0) + (if t = t₂ then b else 0) + (if t = t₃ then c else 0) +
      (if t = t₄ then d else 0)) (by
      funext h
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Pi.zero_apply]
      exact hrel h) t₁
  rw [ite_eq_left rfl, ite_eq_right h₂.symm, ite_eq_right h₃.symm, ite_eq_right h₄.symm,
    add_zero, add_zero, add_zero] at key
  exact ha key

/-- Var26, proof of Prop. 2.25 (L597–600): if the columns of `s ≠ s'` agree off the row of `h₀`,
and the column of `t` vanishes off that row but not on it, then `A_φ` is not of full rank: the
difference of the first two columns is a multiple of the third. -/
theorem HasFullRank.false_of_col_sub [Fintype E(T)] (hfr : φ.HasFullRank) {s s' t : E(T)}
    (hss' : s ≠ s') {h₀ : E(combinatorialType G)} (ht : φ.edgeLengthMatrix h₀ t ≠ 0)
    (hoff : ∀ h, h ≠ h₀ → φ.edgeLengthMatrix h s = φ.edgeLengthMatrix h s')
    (ht0 : ∀ h, h ≠ h₀ → φ.edgeLengthMatrix h t = 0) : False := by
  let A := φ.edgeLengthMatrix
  have hrel : ∀ h, A h₀ t * A h s + -A h₀ t * A h s' +
      -(A h₀ s - A h₀ s') * A h t + 0 * A h t = 0 := by
    intro h
    by_cases hh : h = h₀
    · subst hh
      ring
    · linear_combination A h₀ t * hoff h hh - (A h₀ s - A h₀ s') * ht0 h hh
  by_cases hts : t = s
  · subst hts
    exact hfr.false_of_col_relation (t₁ := s') (t₂ := t) (t₃ := t) (t₄ := t) hss' hss' hss'
      (neg_ne_zero.mpr ht) (b := A h₀ t - (A h₀ t - A h₀ s')) (c := 0) (d := 0)
      fun h ↦ by linear_combination hrel h
  · exact hfr.false_of_col_relation (t₁ := s) (t₂ := s') (t₃ := t) (t₄ := t) (Ne.symm hss') hts
      hts ht hrel

/-- Var26, proof of Prop. 2.25 (L601–608): if the columns of `s₁ ≠ s₁'` agree off the row of
`h₀`, and so do those of `s₂, s₂'`, with `s₂'` different from the other three, then `A_φ` is
not of full rank: the two differences are supported on one row, so they are dependent. -/
theorem HasFullRank.false_of_col_sub_two [Fintype E(T)] (hfr : φ.HasFullRank)
    {s₁ s₁' s₂ s₂' : E(T)} (h₁ : s₁ ≠ s₁') (h₂₁ : s₂' ≠ s₁) (h₂₁' : s₂' ≠ s₁') (h₂₂ : s₂' ≠ s₂)
    {h₀ : E(combinatorialType G)}
    (hoff₁ : ∀ h, h ≠ h₀ → φ.edgeLengthMatrix h s₁ = φ.edgeLengthMatrix h s₁')
    (hoff₂ : ∀ h, h ≠ h₀ → φ.edgeLengthMatrix h s₂ = φ.edgeLengthMatrix h s₂') : False := by
  let A := φ.edgeLengthMatrix
  by_cases hx : A h₀ s₁ - A h₀ s₁' = 0
  · refine hfr.false_of_col_relation (t₁ := s₁) (t₂ := s₁') (t₃ := s₁') (t₄ := s₁')
      (Ne.symm h₁) (Ne.symm h₁) (Ne.symm h₁) one_ne_zero (b := -1) (c := 0) (d := 0) fun h ↦ ?_
    by_cases hh : h = h₀
    · subst hh
      linear_combination hx
    · linear_combination hoff₁ h hh
  · refine hfr.false_of_col_relation (t₁ := s₂') (t₂ := s₂) (t₃ := s₁) (t₄ := s₁') h₂₂.symm
      h₂₁.symm h₂₁'.symm hx (b := -(A h₀ s₁ - A h₀ s₁')) (c := A h₀ s₂ - A h₀ s₂')
      (d := -(A h₀ s₂ - A h₀ s₂')) fun h ↦ ?_
    by_cases hh : h = h₀
    · subst hh
      ring
    · linear_combination (A h₀ s₂ - A h₀ s₂') * hoff₁ h hh - (A h₀ s₁ - A h₀ s₁') * hoff₂ h hh

/-! ### Local facts along an edge of `H` -/

/-- Var26, proof of Prop. 2.25. If a vertex `X` above `v` carries all of `ch(v)`, every other
vertex above `v` has `r_φ = 0`: `ch(v)` is the sum of the non-negative `r_φ` over the fibre. -/
theorem r_eq_zero_of_r_eq_change [Finite V(G)] {X Y : V(G)}
    (hrX : φ.r X = φ.change (φ.vertexMap X)) (hYX : Y ≠ X)
    (hY : φ.vertexMap Y = φ.vertexMap X) : φ.r Y = 0 := by
  have h1 := φ.r_add_r_le_change hYX hY
  have h2 := φ.r_nonneg X
  have h3 := φ.r_nonneg Y
  rw [hY] at h1
  omega

/-- Var26, proof of Prop. 2.25. In a connected `G` with `nd ≤ 3`, a vertex met by an edge of
`H(φ)` has non-dangling valency 2 or 3 (`DV19.two_le_degree_deleteDangling`). -/
theorem ndDegree_eq_two_or_three_of_mem [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hnd3 : ∀ x, G.ndDegree x ≤ 3) {h : E(combinatorialType G)} {f : β} (hf : f ∈ h.val)
    {Y : α} (hY : G.Inc f Y) : G.ndDegree Y = 2 ∨ G.ndDegree Y = 3 := by
  have hfD := mem_edgeSet_deleteDangling_of_mem hf
  have hY' : G.deleteDangling.Inc f Y := hY.deleteDangling (not_isDanglingEdge_of_mem hfD)
  have h2 := two_le_degree_deleteDangling hG hY'.vertex_mem
  have h3 := hnd3 Y
  rw [ndDegree, ← degree_eq_incidenceCount] at h3 ⊢
  omega

omit [G.Loopless] in
/-- Var26, proof of Prop. 2.25. If a vertex `A` divalent in `G̃` meets an edge of the edge `h` of
`H`, then every non-dangling edge at `A` lies in `h` (the chain continues through `A`). -/
theorem mem_of_inc_of_degree_eq_two {h : E(combinatorialType G)} {f g : β} {A : α}
    (hdeg : G.deleteDangling.degree A = 2) (hf : f ∈ h.val) (hfA : G.Inc f A)
    (hg : g ∈ E(G.deleteDangling)) (hgA : G.Inc g A) : g ∈ h.val := by
  have hfD := mem_edgeSet_deleteDangling_of_mem hf
  rw [val_eq_chain_of_mem hf]
  exact mem_chain_of_inc hdeg (hfA.deleteDangling (not_isDanglingEdge_of_mem hfD))
    (hgA.deleteDangling (not_isDanglingEdge_of_mem hg))

open Finset in
/-- Var26, proof of Prop. 2.25: an inner vertex of an edge `h` of `H(φ)`. If two distinct edges
`a, b` of `h` meet `A` and `h` is not a loop, then `A` is divalent in `G̃` (an essential vertex
met twice by `h` carries a loop of `H`), and `E_nd(A) = {a, b}`. -/
theorem ndEdges_eq_pair_of_not_isLoopAt [Finite V(G)] [Finite E(G)] {h : E(combinatorialType G)}
    (hnl : ∀ x, ¬ (combinatorialType G).IsLoopAt h.val x) {A : V(G)} {a b : E(G)} (hab : a ≠ b)
    (ha : a.val ∈ h.val) (hb : b.val ∈ h.val) (hia : G.Inc a.val A.val)
    (hib : G.Inc b.val A.val) :
    G.ndEdges A.val = {a, b} ∧ G.deleteDangling.degree A.val = 2 := by
  classical
  have := Fintype.ofFinite E(G)
  have haD := mem_edgeSet_deleteDangling_of_mem ha
  have hbD := mem_edgeSet_deleteDangling_of_mem hb
  have hia' : G.deleteDangling.Inc a.val A.val :=
    hia.deleteDangling (not_isDanglingEdge_of_mem haD)
  have hsub : ({a, b} : Set E(G)) ⊆ G.ndEdges A.val := by
    rintro e (rfl | rfl)
    · exact ⟨hia, not_isDanglingEdge_of_mem haD⟩
    · exact ⟨hib, not_isDanglingEdge_of_mem hbD⟩
  have h2 : G.deleteDangling.degree A.val = 2 := by
    by_contra hne
    have hess : A.val ∈ essentialVertices G := ⟨hia'.vertex_mem, hne⟩
    have hc := card_filter_mem_inc_eq_incMult h hess
    have h2le : 2 ≤ #{e : E(G) | e.val ∈ h.val ∧ G.Inc e.val A.val} := by
      have hss : ({a, b} : Finset E(G)) ⊆
          ({e : E(G) | e.val ∈ h.val ∧ G.Inc e.val A.val} : Finset E(G)) := by
        intro e he
        rw [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> simp [ha, hb, hia, hib]
      simpa [Finset.card_pair hab] using Finset.card_le_card hss
    rw [hc] at h2le
    refine hnl A.val ?_
    by_contra hl
    unfold incMult at h2le
    split_ifs at h2le <;> omega
  refine ⟨(Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm, h2⟩
  rw [← ndDegree_eq_ncard_ndEdges, ndDegree, ← degree_eq_incidenceCount, h2,
    Set.ncard_pair hab]

/-- Var26, proof of Prop. 2.25 (L596): Prop. 57 at an inner vertex `A` of an edge of `H`, with
`E_nd(A) = {a, b}`: in case (r0) the indices agree, in case (r1) `φ(A)` is divalent and they
differ by 1, and in case (r2) `φ(A)` is a leaf and both are 1. In cases (r0) and (r1),
`φ(a) ≠ φ(b)`. -/
theorem step_cases [Finite V(G)] [Finite E(G)] [Finite E(T)] (hcm : φ.IsChangeMinimal)
    (hdng : φ.DanglingNoGlue) {A : V(G)} {a b : E(G)} (hab : a ≠ b)
    (hE : G.ndEdges A.val = {a, b}) (hnd : G.ndDegree A.val = 2) :
    (φ.r A = 0 ∧ φ.edgeMap a ≠ φ.edgeMap b ∧ φ.edgeIndex a = φ.edgeIndex b) ∨
      (φ.r A = 1 ∧ T.degree (φ.vertexMap A).val = 2 ∧ φ.edgeMap a ≠ φ.edgeMap b ∧
        (φ.edgeIndex a = φ.edgeIndex b + 1 ∨ φ.edgeIndex b = φ.edgeIndex a + 1)) ∨
      (T.degree (φ.vertexMap A).val = 1 ∧ φ.edgeIndex a = 1 ∧ φ.edgeIndex b = 1) := by
  have ha : a ∈ G.ndEdges A.val := by rw [hE]; simp
  have hb : b ∈ G.ndEdges A.val := by rw [hE]; simp
  -- `{a, b} = {e₁, e₂}` as sets of edges.
  have hpair : ∀ {e₁ e₂ : E(G)}, G.ndEdges A.val = {e₁, e₂} →
      (a = e₁ ∧ b = e₂) ∨ (a = e₂ ∧ b = e₁) := by
    intro e₁ e₂ h12
    have ha' : a ∈ ({e₁, e₂} : Set E(G)) := h12 ▸ ha
    have hb' : b ∈ ({e₁, e₂} : Set E(G)) := h12 ▸ hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hab
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
  rcases local_cases hcm hdng (.inl hnd) with ⟨-, h3⟩ | ⟨hr, -⟩ | ⟨-, h3⟩ | ⟨hr, -⟩ | ⟨hr, -⟩
  · omega
  · obtain ⟨hinj, -, hidx⟩ := local_r0_nd2 hcm hdng hr hnd
    exact .inl ⟨hr, fun h ↦ hab (hinj ha hb h), (hidx a ha).trans (hidx b hb).symm⟩
  · omega
  · obtain ⟨hinj, hv2, e₁, e₂, hE', -, hi₁, hi₂⟩ := local_r1_nd2 hcm hdng hr hnd
    refine .inr (.inl ⟨hr, hv2, fun h ↦ hab (hinj ha hb h), ?_⟩)
    rcases hpair hE' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · obtain ⟨-, hv1, -, e₁, e₂, hE', -, -, hi₁, hi₂⟩ := local_r2 hcm hdng (.inl hnd) hr
    refine .inr (.inr ⟨hv1, ?_⟩)
    rcases hpair hE' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩

/-- Var26, proof of Prop. 2.25 (Remark 51). Let `w` be a change-minimal leaf of `T` with edge
`t`, and `C` a non-dangling vertex above `w`. Every non-dangling edge `f` of `G` above `t` meets
`C`: its end above `w` is not dangling, and `C` is the only such vertex. -/
theorem inc_of_edgeMap_eq_of_leaf [Finite V(G)] [Finite E(G)] [Finite E(T)] (hG : G.Connected)
    (hcm : φ.IsChangeMinimal) {w : V(T)} (hw1 : T.degree w.val = 1) {t : E(T)}
    (hw : T.Inc t.val w.val) {C : V(G)} (hC : φ.vertexMap C = w)
    (hCnd : ¬ G.IsDanglingVertex C.val) {f : E(G)} (hf : f.val ∈ E(G.deleteDangling))
    (hft : φ.edgeMap f = t) : G.Inc f.val C.val := by
  obtain ⟨-, -, -, huniq, -⟩ := IsChangeMinimalAt.of_degree_eq_one φ hG hw1 (hcm w) hC hCnd
  obtain ⟨Y, hYw, hYf⟩ := φ.exists_vertexMap_eq_of_inc (e := f) (hft ▸ hw)
  rwa [huniq Y hYw (not_isDanglingVertex_of_inc hf hYf)] at hYf

/-- Var26, proof of Prop. 2.25 (Remark 51). Let `w` be a change-minimal leaf of `T` with edge `t`,
and `h` an edge of `H(φ)` passing above `w`. Every edge of `G̃` above `t` lies in `h`: it meets
the only non-dangling vertex above `w`, which is divalent in `G̃` and lies on `h`. -/
theorem eq_of_edgeMap_eq_of_leaf [Finite V(G)] [Finite E(G)] [Finite E(T)] (hG : G.Connected)
    (hcm : φ.IsChangeMinimal) {w : V(T)} (hw1 : T.degree w.val = 1) {t : E(T)}
    (hw : T.Inc t.val w.val) {h h' : E(combinatorialType G)} (hh : φ.PassesAbove h w)
    {f : E(G)} (hf : f.val ∈ h'.val) (hft : φ.edgeMap f = t) : h' = h := by
  obtain ⟨e₀, he₀h, C, hCw, hCe₀⟩ := hh
  have he₀D := mem_edgeSet_deleteDangling_of_mem he₀h
  have hfD := mem_edgeSet_deleteDangling_of_mem hf
  have hCnd := not_isDanglingVertex_of_inc he₀D hCe₀
  have hfC := inc_of_edgeMap_eq_of_leaf hG hcm hw1 hw hCw hCnd hfD hft
  obtain ⟨-, hdeg2⟩ := deleteDangling_incidenceSet_eq_of_degree_eq_one φ hG hw1 (hcm w) hCw hCnd
  have hmem := mem_of_inc_of_degree_eq_two hdeg2 he₀h hCe₀ hfD hfC
  exact Subtype.ext ((val_eq_chain_of_mem hf).trans (val_eq_chain_of_mem hmem).symm)

/-- Var26, proof of Prop. 2.25 (L598): the columns at an index change. Let `X` be a vertex in case
(r1-nd2) of Prop. 57, with `E_nd(X) = {a, b}` on the edge `h` of `H(φ)` and `φ(X)` divalent.
Then the columns of `φ(a)` and `φ(b)` agree off the row of `h`: `X` carries all the change at
`φ(X)`, so every other vertex above it is in case (r0-nd2) (Lemma 50's core). -/
theorem edgeLengthMatrix_eq_of_r_eq_one [Finite V(G)] [Finite E(G)] [Finite E(T)]
    (hG : G.Connected) (hcm : φ.IsChangeMinimal) (hdng : φ.DanglingNoGlue)
    (hnd3 : ∀ x, G.ndDegree x ≤ 3) {X : V(G)} {a b : E(G)} (hE : G.ndEdges X.val = {a, b})
    (hφab : φ.edgeMap a ≠ φ.edgeMap b) (hr : φ.r X = 1) (hv : T.degree (φ.vertexMap X).val = 2)
    {h h' : E(combinatorialType G)} (ha : a.val ∈ h.val) (hb : b.val ∈ h.val) (hh' : h' ≠ h) :
    φ.edgeLengthMatrix h' (φ.edgeMap a) = φ.edgeLengthMatrix h' (φ.edgeMap b) := by
  have hia : G.Inc a.val X.val := (show a ∈ G.ndEdges X.val by rw [hE]; simp).1
  have hib : G.Inc b.val X.val := (show b ∈ G.ndEdges X.val by rw [hE]; simp).1
  have ht₁ := φ.map_inc hia
  have ht₂ := φ.map_inc hib
  -- The edges at `φ(X)` are `φ(a)` and `φ(b)`.
  have hsv : ∀ s : E(T), T.Inc s.val (φ.vertexMap X).val → s = φ.edgeMap a ∨ s = φ.edgeMap b := by
    obtain ⟨t₁, t₂, -, h12⟩ := exists_inc_iff_of_degree_eq_two hv
    intro s hs
    rcases (h12 s).mp hs with h1 | h1 <;> rcases (h12 _).mp ht₁ with h2 | h2 <;>
      rcases (h12 _).mp ht₂ with h3 | h3 <;> subst h1 <;> simp_all
  have hch : φ.change (φ.vertexMap X) = 1 := by
    have := hcm (φ.vertexMap X)
    rw [IsChangeMinimalAt, hv] at this
    push_cast at this
    omega
  -- Every other vertex above `φ(X)` on `h'` is in case (r0-nd2).
  have key : ∀ Y : V(G), φ.vertexMap Y = φ.vertexMap X → (∃ e ∈ h'.val, G.Inc e Y.val) →
      G.ndDegree Y.val = 2 ∧ ∀ e ∈ G.ndEdges Y.val, φ.edgeIndex e = φ.vertexIndex Y := by
    rintro Y hYv ⟨f, hf, hfY⟩
    have hfD := mem_edgeSet_deleteDangling_of_mem hf
    have hYX : Y ≠ X := by
      rintro rfl
      have hmem : (⟨f, edgeSet_deleteDangling_subset hfD⟩ : E(G)) ∈ G.ndEdges Y.val :=
        ⟨hfY, not_isDanglingEdge_of_mem hfD⟩
      rw [hE] at hmem
      have hfh : f ∈ h.val := by
        rcases hmem with h1 | h1
        · rw [show f = a.val from congrArg Subtype.val h1]
          exact ha
        · rw [show f = b.val from congrArg Subtype.val h1]
          exact hb
      exact hh' (Subtype.ext ((val_eq_chain_of_mem hf).trans (val_eq_chain_of_mem hfh).symm))
    have hr0 := r_eq_zero_of_r_eq_change (hr.trans hch.symm) hYX hYv
    rcases ndDegree_eq_two_or_three_of_mem hG hnd3 hf hfY with h2 | h3
    · exact ⟨h2, (local_r0_nd2 hcm hdng hr0 h2).2.2⟩
    · have := (local_r0_nd3 hcm hdng hr0 h3).2.1
      rw [hYv, hv] at this
      omega
  refine φ.edgeLengthMatrix_apply_eq_of_forall_degree_eq_two ht₁ ht₂ (fun e _ he ↦ hsv _ he)
    (fun Y hYv hY ↦ ?_) fun Y hYv hY ↦ (key Y hYv hY).2
  have := (key Y hYv hY).1
  rwa [ndDegree, ← degree_eq_incidenceCount] at this

/-! ### The two items, for a walk indexed by `ℕ` -/

/-- Var26, Prop. 2.25, first item (L596–600), for DT-morphisms to trees and a walk
`B 0 –e 0– B 1 – ⋯ –e (ν-1)– B ν` indexed by `ℕ` that runs once through the edges of `h`. If
`e i₀` lies above the edge at a leaf `w`, every `e i` has index 1, and `B 0` or `B ν` lies above
a vertex incident to an edge at a leaf. -/
theorem edgeIndex_eq_one_of_leaf_aux [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank)
    (hnd3 : ∀ x, G.ndDegree x ≤ 3) (h : E(combinatorialType G)) {ν : ℕ} (B : ℕ → V(G))
    (e : ℕ → E(G)) (he : ∀ i j, i < ν → j < ν → e i = e j → i = j)
    (hlink : ∀ i, i < ν → G.IsLink (e i).val (B i).val (B (i + 1)).val)
    (hh : ∀ x, x ∈ h.val ↔ ∃ i, i < ν ∧ (e i).val = x) {i₀ : ℕ} (hi₀ : i₀ < ν) {w : V(T)}
    (hw : T.Inc (φ.edgeMap (e i₀)).val w.val) (hw1 : T.degree w.val = 1) :
    (∀ i, i < ν → φ.edgeIndex (e i) = 1) ∧
      ∃ (s : E(T)) (w : V(T)), T.Inc s.val w.val ∧ T.degree w.val = 1 ∧
        (T.Inc s.val (φ.vertexMap (B 0)).val ∨ T.Inc s.val (φ.vertexMap (B ν)).val) := by
  classical
  have hdng := IsChangeMinimal.danglingNoGlue φ hG hcm hfr
  have hpo := IsChangeMinimal.passOnce φ hG hT hcm hfr
  have hmem : ∀ i, i < ν → (e i).val ∈ h.val := fun i hi ↦ (hh _).mpr ⟨i, hi, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, φ.edgeMap (e i₀) = t := ⟨_, rfl⟩
  rw [ht] at hw
  -- `h` passes above the leaf `w`, so the column of `t` is supported on the row of `h`.
  have hpa : φ.PassesAbove h w := by
    obtain ⟨A, hA, hAe⟩ := φ.exists_vertexMap_eq_of_inc (ht ▸ hw)
    exact ⟨e i₀, hmem i₀ hi₀, A, hA, hAe⟩
  have hcol := φ.edgeLengthMatrix_col_of_degree_eq_one hG hw1 hw (hcm w) hpa
  have hcolh : φ.edgeLengthMatrix h t ≠ 0 := by
    rw [hcol]
    simp
  have hcol0 : ∀ h', h' ≠ h → φ.edgeLengthMatrix h' t = 0 := fun h' hh' ↦ by
    rw [hcol, ite_eq_right hh']
  have h1 : φ.edgeIndex (e i₀) = 1 :=
    edgeIndex_eq_one_of_inc_leaf φ hG hcm (hmem i₀ hi₀) (ht ▸ hw) hw1
  by_cases hloop : ∃ x, (combinatorialType G).IsLoopAt h.val x
  · -- A loop of `H` lies above an edge at a leaf ().
    obtain ⟨x, hx⟩ := hloop
    obtain ⟨s, ⟨v, hv, hv1⟩, hall⟩ := φ.exists_leafEdge_of_isLoopAt hG hT hcm hfr hx
    refine ⟨fun i hi ↦ edgeIndex_eq_one_of_inc_leaf φ hG hcm (hmem i hi)
      ((hall _ (hmem i hi)).symm ▸ hv) hv1, s, v, hv, hv1, .inl ?_⟩
    have := φ.map_inc (hlink 0 (by omega)).inc_left
    rwa [hall _ (hmem 0 (by omega))] at this
  push Not at hloop
  have hne : ∀ i j, i < ν → j < ν → i ≠ j → e i ≠ e j := fun i j hi hj hij hij' ↦
    hij (he i j hi hj hij')
  -- The inner vertices of `h` are divalent in `G̃`.
  have hinner : ∀ i, i + 1 < ν → G.ndEdges (B (i + 1)).val = {e i, e (i + 1)} ∧
      G.deleteDangling.degree (B (i + 1)).val = 2 := fun i hi ↦
    ndEdges_eq_pair_of_not_isLoopAt hloop (hne i (i + 1) (by omega) hi (by omega))
      (hmem i (by omega)) (hmem (i + 1) hi) (hlink i (by omega)).inc_right
      (hlink (i + 1) hi).inc_left
  have hnd2 : ∀ i, i + 1 < ν → G.ndDegree (B (i + 1)).val = 2 := fun i hi ↦ by
    rw [ndDegree, ← degree_eq_incidenceCount]
    exact (hinner i hi).2
  -- Case 1 of the paper (L596–600): no index changes along `h`; a change would make two columns
  -- differ by a multiple of the leaf column.
  have hstep : ∀ i, i + 1 < ν → φ.edgeIndex (e i) = φ.edgeIndex (e (i + 1)) := by
    intro i hi
    rcases step_cases hcm hdng (hne i (i + 1) (by omega) hi (by omega)) (hinner i hi).1
      (hnd2 i hi) with ⟨-, -, heq⟩ | ⟨hr, hv2, hφ, -⟩ | ⟨-, ha1, hb1⟩
    · exact heq
    · exact (hfr.false_of_col_sub hφ hcolh (fun h' hh' ↦ edgeLengthMatrix_eq_of_r_eq_one hG hcm
        hdng hnd3 (hinner i hi).1 hφ hr hv2 (hmem i (by omega)) (hmem (i + 1) hi) hh')
        hcol0).elim
    · rw [ha1, hb1]
  have hall : ∀ i, i < ν → φ.edgeIndex (e i) = φ.edgeIndex (e 0) := by
    intro i
    induction i with
    | zero => exact fun _ ↦ rfl
    | succ i ih => exact fun hi ↦ (hstep i hi).symm.trans (ih (by omega))
  refine ⟨fun i hi ↦ (hall i hi).trans ((hall i₀ hi₀).symm.trans h1), ?_⟩
  -- The end claim. `t = uw`; an end of `h` above `w` or `u` will do.
  obtain ⟨u, htu⟩ : ∃ u, T.IsLink t.val w.val u := id hw
  have hwu : w.val ≠ u := htu.ne
  obtain ⟨t₀, ht₀⟩ := exists_inc_iff_of_degree_eq_one hw1
  have hatw : ∀ s : E(T), T.Inc s.val w.val → s = t := fun s hs ↦
    ((ht₀ s).mp hs).trans ((ht₀ t).mp hw).symm
  have hend : ∀ k, (k = 0 ∨ k = ν) →
      ((φ.vertexMap (B k)).val = w.val ∨ (φ.vertexMap (B k)).val = u) →
      ∃ (s : E(T)) (w : V(T)), T.Inc s.val w.val ∧ T.degree w.val = 1 ∧
        (T.Inc s.val (φ.vertexMap (B 0)).val ∨ T.Inc s.val (φ.vertexMap (B ν)).val) := by
    rintro k hk hkw
    have hinc : T.Inc t.val (φ.vertexMap (B k)).val := by
      rcases hkw with h' | h' <;> rw [h']
      exacts [hw, htu.inc_right]
    rcases hk with rfl | rfl
    · exact ⟨t, w, hw, hw1, .inl hinc⟩
    · exact ⟨t, w, hw, hw1, .inr hinc⟩
  -- The end `B k` of `e i₀` above `w`.
  obtain ⟨k, hk, hkw⟩ : ∃ k, (k = i₀ ∨ k = i₀ + 1) ∧ (φ.vertexMap (B k)).val = w.val := by
    have := φ.map_isLink (hlink i₀ hi₀)
    rw [ht] at this
    rcases hw.eq_or_eq_of_isLink this with h' | h'
    · exact ⟨i₀, .inl rfl, h'.symm⟩
    · exact ⟨i₀ + 1, .inr rfl, h'.symm⟩
  by_cases hk0 : k = 0
  · exact hend k (.inl hk0) (.inl hkw)
  by_cases hkν : k = ν
  · exact hend k (.inr hkν) (.inl hkw)
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hiν : i + 1 < ν := by omega
  -- Both edges at `C = B (i + 1)` lie above `t`, and their other ends lie above `u`.
  have hti : φ.edgeMap (e i) = t := by
    have := φ.map_inc (hlink i (by omega)).inc_right
    rw [hkw] at this
    exact hatw _ this
  have hti' : φ.edgeMap (e (i + 1)) = t := by
    have := φ.map_inc (hlink (i + 1) hiν).inc_left
    rw [hkw] at this
    exact hatw _ this
  have hBi : (φ.vertexMap (B i)).val = u := by
    have := φ.map_isLink (hlink i (by omega))
    rw [hti, hkw] at this
    exact this.symm.right_unique htu
  have hBi2 : (φ.vertexMap (B (i + 2))).val = u := by
    have := φ.map_isLink (hlink (i + 1) hiν)
    rw [hti', hkw] at this
    exact this.right_unique htu
  by_cases hi0 : i = 0
  · subst hi0
    exact hend 0 (.inl rfl) (.inr hBi)
  by_cases hi2 : i + 2 = ν
  · exact hend ν (.inr rfl) (.inr (hi2 ▸ hBi2))
  -- Both neighbours `B j`, `B (j + 3)` of `C = B (j + 2)` along `h` are inner vertices.
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hjν : j + 3 < ν := by omega
  have hC : (φ.vertexMap (B (j + 2))).val = w.val := hkw
  have hB1 : (φ.vertexMap (B (j + 1))).val = u := hBi
  have hB3 : (φ.vertexMap (B (j + 3))).val = u := hBi2
  have hE1 : G.ndEdges (B (j + 1)).val = {e j, e (j + 1)} := (hinner j (by omega)).1
  have hEC : G.ndEdges (B (j + 2)).val = {e (j + 1), e (j + 2)} := (hinner (j + 1) (by omega)).1
  have hD1 : G.deleteDangling.degree (B (j + 1)).val = 2 := (hinner j (by omega)).2
  have hD3 : G.deleteDangling.degree (B (j + 3)).val = 2 := (hinner (j + 2) (by omega)).2
  have hlj := hlink j (by omega)
  have hlj1 : G.IsLink (e (j + 1)).val (B (j + 1)).val (B (j + 2)).val := hlink (j + 1) (by omega)
  have hlj2 : G.IsLink (e (j + 2)).val (B (j + 2)).val (B (j + 3)).val := hlink (j + 2) (by omega)
  have hlj3 : G.IsLink (e (j + 3)).val (B (j + 3)).val (B (j + 4)).val := hlink (j + 3) hjν
  have hCw : φ.vertexMap (B (j + 2)) = w := Subtype.ext hC
  have hCnd : ¬ G.IsDanglingVertex (B (j + 2)).val :=
    not_isDanglingVertex_of_inc (mem_edgeSet_deleteDangling_of_mem (hmem (j + 1) (by omega)))
      hlj1.inc_right
  -- The edges of `G̃` above `t` are the two edges at `C`.
  have hfold : ∀ f : E(G), f.val ∈ E(G.deleteDangling) → φ.edgeMap f = t →
      f = e (j + 1) ∨ f = e (j + 2) := by
    intro f hf hft
    have hfC := inc_of_edgeMap_eq_of_leaf hG hcm hw1 hw hCw hCnd hf hft
    have hfn : f ∈ G.ndEdges (B (j + 2)).val := ⟨hfC, not_isDanglingEdge_of_mem hf⟩
    rw [hEC] at hfn
    exact hfn
  -- The other edges `e j` and `e (j + 3)` at `B (j + 1)` and `B (j + 3)`, above `t₂` and `t₃`.
  obtain ⟨t₂, ht₂⟩ : ∃ t₂, φ.edgeMap (e j) = t₂ := ⟨_, rfl⟩
  obtain ⟨t₃, ht₃⟩ : ∃ t₃, φ.edgeMap (e (j + 3)) = t₃ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, φ.vertexMap (B (j + 1)) = U := ⟨_, rfl⟩
  have hU3 : φ.vertexMap (B (j + 3)) = U := Subtype.ext (hB3.trans (hU ▸ hB1).symm)
  have ht₂U : T.Inc t₂.val U.val := by
    rw [← ht₂, ← hU]
    exact φ.map_inc hlj.inc_right
  have ht₃U : T.Inc t₃.val U.val := by
    rw [← ht₃, ← hU3]
    exact φ.map_inc hlj3.inc_left
  have htU : T.Inc t.val U.val := by
    rw [← hU, hB1]
    exact htu.inc_right
  have hfold' : ∀ m, m < ν → φ.edgeMap (e m) = t → m = j + 1 ∨ m = j + 2 := by
    intro m hm hmt
    rcases hfold (e m) (mem_edgeSet_deleteDangling_of_mem (hmem m hm)) hmt with h' | h'
    · exact .inl (he _ _ hm (by omega) h')
    · exact .inr (he _ _ hm (by omega) h')
  have ht₂t : t₂ ≠ t := fun h' ↦ by
    have := hfold' j (by omega) (ht₂.trans h')
    omega
  have ht₃t : t₃ ≠ t := fun h' ↦ by
    have := hfold' (j + 3) hjν (ht₃.trans h')
    omega
  -- `t₂ ≠ t₃` by pass-once: an edge of `h` other than `t` has no end a leaf.
  have hnoleaf : ∀ m, m < ν → φ.edgeMap (e m) ≠ t → ∀ y : V(T),
      T.Inc (φ.edgeMap (e m)).val y.val → T.degree y.val ≠ 1 := by
    intro m hm hmt y hy hy1
    obtain ⟨A, hA, hAe⟩ := φ.exists_vertexMap_eq_of_inc hy
    obtain rfl := φ.passesAbove_leaf_unique hG hcm hfr hy1 hw1 ⟨e m, hmem m hm, A, hA, hAe⟩ hpa
    exact hmt (hatw _ hy)
  have ht₂₃ : t₂ ≠ t₃ := fun h' ↦ by
    have := φ.eq_of_passOnceAt (hpo h) (hnoleaf j (by omega) (ht₂ ▸ ht₂t)) (hmem j (by omega))
      rfl (hmem (j + 3) hjν) (ht₃.trans (h'.symm.trans ht₂.symm))
    have := he _ _ (by omega) hjν this
    omega
  -- So `U` is trivalent, with edges `t, t₂, t₃`, and `ch(U) = 0`.
  have hdegU := φ.degree_le_of_isChangeMinimal hcm (B (j + 1))
  have hrU := φ.r_nonneg (B (j + 1))
  rw [hU] at hdegU
  have hedgesU : ∀ s : E(T), T.Inc s.val U.val → s = t ∨ s = t₂ ∨ s = t₃ := by
    intro s hs
    by_contra hst
    push Not at hst
    have hcard := card_le_degree (x := U.val) {s, t, t₂, t₃} (by simp [hs, htU, ht₂U, ht₃U])
    rw [Finset.card_insert_of_notMem (by simp [hst.1, hst.2.1, hst.2.2]),
      Finset.card_insert_of_notMem (by simp [ht₂t.symm, ht₃t.symm]), Finset.card_pair ht₂₃]
      at hcard
    omega
  have hchU : φ.change U = 0 := by
    have hcard := card_le_degree (x := U.val) {t, t₂, t₃} (by simp [htU, ht₂U, ht₃U])
    rw [Finset.card_insert_of_notMem (by simp [ht₂t.symm, ht₃t.symm]), Finset.card_pair ht₂₃]
      at hcard
    have := hcm U
    rw [IsChangeMinimalAt] at this
    omega
  -- Off the row of `h`, the columns of `t₂` and `t₃` agree: every vertex above `U` on another
  -- edge `h'` of `H` is in case (r0-nd2), with no edge above `t`.
  have hoff : ∀ h', h' ≠ h → φ.edgeLengthMatrix h' t₂ = φ.edgeLengthMatrix h' t₃ := by
    intro h' hh'
    have hnot : ∀ f : E(G), f.val ∈ h'.val → φ.edgeMap f ≠ t := fun f hf hft ↦
      hh' (eq_of_edgeMap_eq_of_leaf hG hcm hw1 hw hpa hf hft)
    have key : ∀ Y : V(G), φ.vertexMap Y = U → (∃ f ∈ h'.val, G.Inc f Y.val) →
        G.ndDegree Y.val = 2 ∧ ∀ f ∈ G.ndEdges Y.val, φ.edgeIndex f = φ.vertexIndex Y := by
      rintro Y hYU ⟨f, hf, hfY⟩
      have hfD := mem_edgeSet_deleteDangling_of_mem hf
      have hr0 : φ.r Y = 0 := by
        have := φ.r_le_change Y
        have := φ.r_nonneg Y
        rw [hYU, hchU] at *
        omega
      -- `Y` is neither `B (j + 1)` nor `B (j + 3)`: their edges lie on `h`.
      have hY13 : Y ≠ B (j + 1) ∧ Y ≠ B (j + 3) := by
        refine ⟨fun hY ↦ ?_, fun hY ↦ ?_⟩ <;> subst hY
        · exact hh' (Subtype.ext ((val_eq_chain_of_mem hf).trans (val_eq_chain_of_mem
            (mem_of_inc_of_degree_eq_two hD1 (hmem j (by omega)) hlj.inc_right hfD hfY)).symm))
        · exact hh' (Subtype.ext ((val_eq_chain_of_mem hf).trans (val_eq_chain_of_mem
            (mem_of_inc_of_degree_eq_two hD3 (hmem (j + 3) hjν) hlj3.inc_left hfD hfY)).symm))
      -- So no non-dangling edge at `Y` lies above `t`.
      have hnt : ∀ f' ∈ G.ndEdges Y.val, φ.edgeMap f' ≠ t := by
        intro f' hf' hf't
        have hf'D : f'.val ∈ E(G.deleteDangling) := (hf'.1.deleteDangling hf'.2).edge_mem
        have hYC : Y ≠ B (j + 2) := fun hYC ↦ by
          have := congrArg Subtype.val (hYU.symm.trans (hYC ▸ hCw))
          rw [← hU, hB1] at this
          exact hwu this.symm
        rcases hfold f' hf'D hf't with rfl | rfl
        · rcases hf'.1.eq_or_eq_of_isLink hlj1 with h'' | h''
          · exact hY13.1 (Subtype.ext h'')
          · exact hYC (Subtype.ext h'')
        · rcases hf'.1.eq_or_eq_of_isLink hlj2 with h'' | h''
          · exact hYC (Subtype.ext h'')
          · exact hY13.2 (Subtype.ext h'')
      rcases ndDegree_eq_two_or_three_of_mem hG hnd3 hf hfY with h2 | h3
      · exact ⟨h2, (local_r0_nd2 hcm hdng hr0 h2).2.2⟩
      · -- Case (r0-nd3) would put three non-dangling edges at `Y` injectively above `t₂, t₃`.
        exfalso
        have hinj := (local_r0_nd3 hcm hdng hr0 h3).1
        have himg : φ.edgeMap '' G.ndEdges Y.val ⊆ {t₂, t₃} := by
          rintro s ⟨f', hf', rfl⟩
          have hi := φ.map_inc hf'.1
          rw [hYU] at hi
          rcases hedgesU _ hi with h'' | h'' | h''
          · exact absurd h'' (hnt f' hf')
          · exact .inl h''
          · exact .inr h''
        have := Set.ncard_le_ncard himg
        rw [hinj.ncard_image, ← ndDegree_eq_ncard_ndEdges, h3, Set.ncard_pair ht₂₃] at this
        omega
    refine φ.edgeLengthMatrix_apply_eq_of_forall_degree_eq_two ht₂U ht₃U (fun f hf hfU ↦ ?_)
      (fun Y hYU hY ↦ ?_) fun Y hYU hY ↦ (key Y hYU hY).2
    · rcases hedgesU _ hfU with h'' | h'' | h''
      · exact absurd h'' (hnot f hf)
      · exact .inl h''
      · exact .inr h''
    · have := (key Y hYU hY).1
      rwa [ndDegree, ← degree_eq_incidenceCount] at this
  exact (hfr.false_of_col_sub ht₂₃ hcolh hoff hcol0).elim

/-- Var26, Prop. 2.25, second item (L601–610), for DT-morphisms to trees and a walk
`B 0 –e 0– B 1 – ⋯ –e (ν-1)– B ν` indexed by `ℕ` that runs once through the edges of `h`. The
indices of the `e i` take at most two values `k, k + 1`, monotonically in one of the two
directions. -/
theorem edgeIndex_two_values_aux [Finite V(G)] [Finite E(G)] [Fintype E(T)]
    (hG : G.Connected) (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank)
    (hnd3 : ∀ x, G.ndDegree x ≤ 3) (h : E(combinatorialType G)) {ν : ℕ} (B : ℕ → V(G))
    (e : ℕ → E(G)) (he : ∀ i j, i < ν → j < ν → e i = e j → i = j)
    (hlink : ∀ i, i < ν → G.IsLink (e i).val (B i).val (B (i + 1)).val)
    (hh : ∀ x, x ∈ h.val ↔ ∃ i, i < ν ∧ (e i).val = x) :
    ∃ k, (∀ i, i < ν → φ.edgeIndex (e i) = k ∨ φ.edgeIndex (e i) = k + 1) ∧
      ((∀ i j, i ≤ j → j < ν → φ.edgeIndex (e i) ≤ φ.edgeIndex (e j)) ∨
        (∀ i j, i ≤ j → j < ν → φ.edgeIndex (e j) ≤ φ.edgeIndex (e i))) := by
  classical
  -- With an edge above an edge at a leaf, every index is 1 (the first item).
  by_cases hleaf : ∃ i, i < ν ∧ ∃ w : V(T), T.Inc (φ.edgeMap (e i)).val w.val ∧
      T.degree w.val = 1
  · obtain ⟨i₀, hi₀, w, hw, hw1⟩ := hleaf
    obtain ⟨h1, -⟩ :=
      edgeIndex_eq_one_of_leaf_aux hG hT hcm hfr hnd3 h B e he hlink hh hi₀ hw hw1
    exact ⟨1, fun i hi ↦ .inl (h1 i hi),
      .inl fun i j _ hj ↦ by rw [h1 i (by omega), h1 j hj]⟩
  push Not at hleaf
  by_cases hν : ν = 0
  · subst hν
    exact ⟨0, fun i hi ↦ absurd hi (Nat.not_lt_zero _),
      .inl fun i j _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  have hdng := IsChangeMinimal.danglingNoGlue φ hG hcm hfr
  have hpo := IsChangeMinimal.passOnce φ hG hT hcm hfr
  have hmem : ∀ i, i < ν → (e i).val ∈ h.val := fun i hi ↦ (hh _).mpr ⟨i, hi, rfl⟩
  -- `h` is not a loop: loops of `H` lie above an edge at a leaf ().
  have hloop : ∀ x, ¬ (combinatorialType G).IsLoopAt h.val x := by
    intro x hx
    obtain ⟨s, ⟨v, hv, hv1⟩, hall⟩ := φ.exists_leafEdge_of_isLoopAt hG hT hcm hfr hx
    exact hleaf 0 (by omega) v ((hall _ (hmem 0 (by omega))).symm ▸ hv) hv1
  have hne : ∀ i j, i < ν → j < ν → i ≠ j → e i ≠ e j := fun i j hi hj hij hij' ↦
    hij (he i j hi hj hij')
  have hinner : ∀ i, i + 1 < ν → G.ndEdges (B (i + 1)).val = {e i, e (i + 1)} ∧
      G.deleteDangling.degree (B (i + 1)).val = 2 := fun i hi ↦
    ndEdges_eq_pair_of_not_isLoopAt hloop (hne i (i + 1) (by omega) hi (by omega))
      (hmem i (by omega)) (hmem (i + 1) hi) (hlink i (by omega)).inc_right
      (hlink (i + 1) hi).inc_left
  have hnd2 : ∀ i, i + 1 < ν → G.ndDegree (B (i + 1)).val = 2 := fun i hi ↦ by
    rw [ndDegree, ← degree_eq_incidenceCount]
    exact (hinner i hi).2
  -- Pass-once: `h` lies injectively above `T`.
  have hinj : ∀ i j, i < ν → j < ν → φ.edgeMap (e i) = φ.edgeMap (e j) → i = j :=
    fun i j hi hj hij ↦ he i j hi hj
      (φ.eq_of_passOnceAt (hpo h) (hleaf i hi) (hmem i hi) rfl (hmem j hj) hij.symm)
  -- Prop. 57 at the inner vertices; case (r2) would put `B (i + 1)` above a leaf.
  have hstep : ∀ i, i + 1 < ν → φ.edgeIndex (e i) = φ.edgeIndex (e (i + 1)) ∨
      (φ.r (B (i + 1)) = 1 ∧ T.degree (φ.vertexMap (B (i + 1))).val = 2 ∧
        φ.edgeMap (e i) ≠ φ.edgeMap (e (i + 1)) ∧
        (φ.edgeIndex (e i) = φ.edgeIndex (e (i + 1)) + 1 ∨
          φ.edgeIndex (e (i + 1)) = φ.edgeIndex (e i) + 1)) := by
    intro i hi
    rcases step_cases hcm hdng (hne i (i + 1) (by omega) hi (by omega)) (hinner i hi).1
      (hnd2 i hi) with ⟨-, -, heq⟩ | h' | ⟨hv1, -, -⟩
    · exact .inl heq
    · exact .inr h'
    · exact absurd hv1 (hleaf i (by omega) _ (φ.map_inc (hlink i (by omega)).inc_right))
  -- At an index change, the two columns agree off the row of `h`.
  have hoff : ∀ i, i + 1 < ν → φ.edgeIndex (e i) ≠ φ.edgeIndex (e (i + 1)) → ∀ h', h' ≠ h →
      φ.edgeLengthMatrix h' (φ.edgeMap (e i)) = φ.edgeLengthMatrix h' (φ.edgeMap (e (i + 1))) := by
    intro i hi hne' h' hh'
    rcases hstep i hi with heq | ⟨hr, hv2, hφ, -⟩
    · exact absurd heq hne'
    · exact edgeLengthMatrix_eq_of_r_eq_one hG hcm hdng hnd3 (hinner i hi).1 hφ hr hv2
        (hmem i (by omega)) (hmem (i + 1) hi) hh'
  -- Case 2 of the paper (L601–608): a peak, a valley or a double step needs two index changes,
  -- and two index changes give two dependent column differences.
  have huniq : ∀ p q, p + 1 < ν → q + 1 < ν → φ.edgeIndex (e p) ≠ φ.edgeIndex (e (p + 1)) →
      φ.edgeIndex (e q) ≠ φ.edgeIndex (e (q + 1)) → p = q := by
    have key : ∀ p q, p < q → q + 1 < ν → φ.edgeIndex (e p) ≠ φ.edgeIndex (e (p + 1)) →
        φ.edgeIndex (e q) ≠ φ.edgeIndex (e (q + 1)) → False := by
      intro p q hpq hq hp' hq'
      have hp : p + 1 < ν := by omega
      have hφ : φ.edgeMap (e p) ≠ φ.edgeMap (e (p + 1)) := fun h' ↦ by
        have := hinj _ _ (by omega) hp h'
        omega
      refine hfr.false_of_col_sub_two hφ (fun h' ↦ ?_) (fun h' ↦ ?_) (fun h' ↦ ?_)
        (hoff p hp hp') (hoff q hq hq')
      · have := hinj _ _ hq (by omega) h'
        omega
      · have := hinj _ _ hq hp h'
        omega
      · have := hinj _ _ hq (by omega) h'
        omega
    intro p q hp hq hp' hq'
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · exact (key p q hpq hq hp' hq').elim
    · rfl
    · exact (key q p hpq hp hq' hp').elim
  exact exists_two_values_of_unique_change (fun i ↦ φ.edgeIndex (e i))
    (fun i hi ↦ by rcases hstep i hi with h' | ⟨-, -, -, h' | h'⟩ <;> omega) huniq

end DTMorphism

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ}
  {M : GluingDatum T d}

/-- Var26, Prop. 2.25, first item (L430). Let `M` be rigid and change-minimal, and let
the edge `h` of `H(M)` be the path `B 0 –e 0– B 1 – ⋯ –e (ν-1)– B ν` of edges of `G`. If an edge of
`h` lies above an edge of `T` at a leaf, then every edge of `h` has index 1, and an end of `h` lies
above a vertex of `T` incident to an edge at a leaf. -/
theorem IsRigidMinimal.edgeIndex_eq_one_of_leaf (hM : M.IsRigidMinimal)
    (h : E(combinatorialType M.graph)) {ν : ℕ}
    (B : Fin (ν + 1) → V(M.graph)) (e : Fin ν → E(M.graph)) (he : Function.Injective e)
    (hlink : ∀ i, M.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hh : ∀ x, x ∈ h.val ↔ ∃ i, (e i).val = x)
    (hleaf : ∃ i, ∃ w : V(T), T.Inc (M.toDTMorphism.edgeMap (e i)).val w.val ∧
      T.degree w.val = 1) :
    (∀ i, M.toDTMorphism.edgeIndex (e i) = 1) ∧
      ∃ (s : E(T)) (w : V(T)), T.Inc s.val w.val ∧ T.degree w.val = 1 ∧
        (T.Inc s.val (M.toDTMorphism.vertexMap (B 0)).val ∨
          T.Inc s.val (M.toDTMorphism.vertexMap (B (Fin.last ν))).val) := by
  obtain ⟨i₀, w, hw, hw1⟩ := hleaf
  have hν : 0 < ν := i₀.pos
  -- The walk, indexed by `ℕ`.
  obtain ⟨e', he'⟩ : ∃ e' : ℕ → E(M.graph), ∀ i (hi : i < ν), e' i = e ⟨i, hi⟩ :=
    ⟨fun i ↦ if hi : i < ν then e ⟨i, hi⟩ else e ⟨0, hν⟩, fun i hi ↦ dite_eq_left hi⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℕ → V(M.graph), ∀ i (hi : i < ν + 1), B' i = B ⟨i, hi⟩ :=
    ⟨fun i ↦ if hi : i < ν + 1 then B ⟨i, hi⟩ else B 0, fun i hi ↦ dite_eq_left hi⟩
  obtain ⟨h1, s, w', hs, hw', hend⟩ := DTMorphism.edgeIndex_eq_one_of_leaf_aux M.connected_graph
    M.isTree hM.isChangeMinimal hM.hasFullRank hM.ndDegree_le_three h B' e'
    (fun i j hi hj hij ↦ by
      rw [he' i hi, he' j hj] at hij
      exact congrArg Fin.val (he hij))
    (fun i hi ↦ by
      rw [he' i hi, hB' i (by omega), hB' (i + 1) (by omega)]
      exact hlink ⟨i, hi⟩)
    (fun x ↦ by
      rw [hh]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, i.isLt, by rw [he' _ i.isLt]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, by rw [he' i hi]⟩)
    (i₀ := i₀.val) i₀.isLt (w := w) (by rwa [he' _ i₀.isLt]) hw1
  refine ⟨fun i ↦ by simpa [he' _ i.isLt] using h1 i.val i.isLt, s, w', hs, hw', ?_⟩
  rwa [hB' 0 (by omega), hB' ν (by omega)] at hend

/-- Var26, Prop. 2.25, first item (L430). Let `M` be full-dimensional and let the edge `h` of
`H(M)` be the path `B 0 –e 0– B 1 – ⋯ –e (ν-1)– B ν` of edges of `G`. If an edge of `h` lies
above an edge of `T` at a leaf, then every edge of `h` has index 1, and an end of `h` lies above a
vertex of `T` incident to an edge at a leaf. -/
theorem IsFD.edgeIndex_eq_one_of_leaf (hM : M.IsFD g) (h : E(combinatorialType M.graph)) {ν : ℕ}
    (B : Fin (ν + 1) → V(M.graph)) (e : Fin ν → E(M.graph)) (he : Function.Injective e)
    (hlink : ∀ i, M.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hh : ∀ x, x ∈ h.val ↔ ∃ i, (e i).val = x)
    (hleaf : ∃ i, ∃ w : V(T), T.Inc (M.toDTMorphism.edgeMap (e i)).val w.val ∧
      T.degree w.val = 1) :
    (∀ i, M.toDTMorphism.edgeIndex (e i) = 1) ∧
      ∃ (s : E(T)) (w : V(T)), T.Inc s.val w.val ∧ T.degree w.val = 1 ∧
        (T.Inc s.val (M.toDTMorphism.vertexMap (B 0)).val ∨
          T.Inc s.val (M.toDTMorphism.vertexMap (B (Fin.last ν))).val) :=
  IsRigidMinimal.edgeIndex_eq_one_of_leaf hM.isRigidMinimal h B e he hlink hh hleaf

/-- Var26, Prop. 2.25, second item (L431–434). Let `M` be rigid and change-minimal, and let the
edge `h` of `H(M)` be the path `B 0 –e 0– B 1 – ⋯ –e (ν-1)– B ν` of edges of `G`. The indices of
the `e i` take at most two values, `k` and `k + 1`, and vary monotonically along `h` (in one of
the two directions). (With a leaf edge, all are `1` by the first item.) -/
theorem IsRigidMinimal.edgeIndex_two_values (hM : M.IsRigidMinimal)
    (h : E(combinatorialType M.graph)) {ν : ℕ}
    (B : Fin (ν + 1) → V(M.graph)) (e : Fin ν → E(M.graph)) (he : Function.Injective e)
    (hlink : ∀ i, M.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hh : ∀ x, x ∈ h.val ↔ ∃ i, (e i).val = x) :
    ∃ k : ℕ, (∀ i, M.toDTMorphism.edgeIndex (e i) = k ∨ M.toDTMorphism.edgeIndex (e i) = k + 1) ∧
      (Monotone (fun i ↦ M.toDTMorphism.edgeIndex (e i)) ∨
        Antitone (fun i ↦ M.toDTMorphism.edgeIndex (e i))) := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · exact ⟨0, fun i ↦ i.elim0, .inl fun i ↦ i.elim0⟩
  -- The walk, indexed by `ℕ`.
  obtain ⟨e', he'⟩ : ∃ e' : ℕ → E(M.graph), ∀ i (hi : i < ν), e' i = e ⟨i, hi⟩ :=
    ⟨fun i ↦ if hi : i < ν then e ⟨i, hi⟩ else e ⟨0, hν⟩, fun i hi ↦ dite_eq_left hi⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℕ → V(M.graph), ∀ i (hi : i < ν + 1), B' i = B ⟨i, hi⟩ :=
    ⟨fun i ↦ if hi : i < ν + 1 then B ⟨i, hi⟩ else B 0, fun i hi ↦ dite_eq_left hi⟩
  obtain ⟨k, hk, hmono⟩ := DTMorphism.edgeIndex_two_values_aux M.connected_graph
    M.isTree hM.isChangeMinimal hM.hasFullRank hM.ndDegree_le_three h B' e'
    (fun i j hi hj hij ↦ by
      rw [he' i hi, he' j hj] at hij
      exact congrArg Fin.val (he hij))
    (fun i hi ↦ by
      rw [he' i hi, hB' i (by omega), hB' (i + 1) (by omega)]
      exact hlink ⟨i, hi⟩)
    (fun x ↦ by
      rw [hh]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, i.isLt, by rw [he' _ i.isLt]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, by rw [he' i hi]⟩)
  refine ⟨k, fun i ↦ by simpa [he' _ i.isLt] using hk i.val i.isLt, ?_⟩
  rcases hmono with hm | hm
  · refine .inl fun i j hij ↦ ?_
    simpa [he' _ i.isLt, he' _ j.isLt] using hm i.val j.val hij j.isLt
  · refine .inr fun i j hij ↦ ?_
    simpa [he' _ i.isLt, he' _ j.isLt] using hm i.val j.val hij j.isLt

/-- Var26, Prop. 2.25, second item (L431–434). Let `M` be full-dimensional and let the edge `h`
of `H(M)` be the path `B 0 –e 0– B 1 – ⋯ –e (ν-1)– B ν` of edges of `G`. The indices of the
`e i` take at most two values, `k` and `k + 1`, and vary monotonically along `h` (in one of the
two directions). (With a leaf edge, all are `1` by the first item.) -/
theorem IsFD.edgeIndex_two_values (hM : M.IsFD g) (h : E(combinatorialType M.graph)) {ν : ℕ}
    (B : Fin (ν + 1) → V(M.graph)) (e : Fin ν → E(M.graph)) (he : Function.Injective e)
    (hlink : ∀ i, M.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hh : ∀ x, x ∈ h.val ↔ ∃ i, (e i).val = x) :
    ∃ k : ℕ, (∀ i, M.toDTMorphism.edgeIndex (e i) = k ∨ M.toDTMorphism.edgeIndex (e i) = k + 1) ∧
      (Monotone (fun i ↦ M.toDTMorphism.edgeIndex (e i)) ∨
        Antitone (fun i ↦ M.toDTMorphism.edgeIndex (e i))) :=
  IsRigidMinimal.edgeIndex_two_values hM.isRigidMinimal h B e he hlink hh

end GluingDatum

end DV19
