/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.SplitPicture
public import DV19.PartII.FibrePath

/-!
# Every member has exactly one Type (Var26, §5.1)

Var26, §5.1 (L1229–1234): at a limit `M₀` that loses one edge of `H`, with the four non-dangling
edges `e 0, …, e 3` at the 4-valent vertex `A`, every member of `P*(M₀)` puts `e 0` at one end of
its contracted edge `h₁` of `H` together with exactly one of `e 1, e 2, e 3`.

Existence: the member has a picture `B 0 – ⋯ – B n` at `A`
(`DV19.GluingDatum.CompatibleMember.exists_hasPictureVia`). Every `B k` has `nd ≤ 3`, its path
edges and its attached edges, so an inner vertex carries at most one of the four edges and an end
at most two. The second and third smallest attachment indices `i₀ < i₁` then carry three
non-dangling edges each, nothing is attached strictly between them, and two edges are attached at
or before `i₀`; `DV19.GluingDatum.CompatibleMember.hasSplitVia_of_hasPictureVia` reads off the
split. Uniqueness: `h₁` is unique (`DV19.GluingDatum.IsLimit.existsUnique_subset_edgesAbove`), and
two of the three splits `{e 0, e i}` disagree on whether `e 0` and `e i` are on one side.

## Main statements

* `DV19.GluingDatum.LocalPicture.exists_split_of_le_three`: the counting, on the picture alone.
* `DV19.GluingDatum.CompatibleMember.existsUnique_hasSplitVia`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace LocalPicture

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {M₀ : GluingDatum (T.contract {t.val}) d}
  {A₀ : V(M₀.graph)} {m : ℕ}

/-- A vertex of a picture with at least one edge is on at least one edge of the path. -/
theorem one_le_card_edgesAt (P : LocalPicture M₀ A₀ m) (hn : 0 < P.length)
    (k : Fin (P.length + 1)) : 1 ≤ Multiset.card (P.edgesAt k) := by
  unfold edgesAt
  rw [Multiset.card_map, Finset.card_val, Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero,
    ← Ne, Finset.ne_empty_iff_nonempty]
  by_cases hk : k.val < P.length
  · exact ⟨⟨k.val, hk⟩, by simp [Fin.ext_iff]⟩
  · exact ⟨⟨P.length - 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩

open scoped Classical in
/-- Var26, §5.1 (L1229–1234), the counting. If every vertex of a picture at a vertex `A₀` with
four non-dangling edges carries at most three edges (its path edges and its attached edges), then
two vertices `i₀ < i₁` carry three, nothing is attached strictly between them, and exactly two of
the four edges are attached at or before `i₀`: `e 0` and some `e (s + 1)`, or the other two. -/
theorem exists_split_of_le_three (P : LocalPicture M₀ A₀ m)
    (e : Fin 4 ≃ M₀.graph.ndEdges A₀.val)
    (h3 : ∀ k, Multiset.card (P.edgesAt k) + Nat.card {x // P.attach x = k} ≤ 3) :
    ∃ i₀ i₁ : Fin (P.length + 1), i₀ < i₁ ∧
      Multiset.card (P.edgesAt i₀) + Nat.card {x // P.attach x = i₀} = 3 ∧
      Multiset.card (P.edgesAt i₁) + Nat.card {x // P.attach x = i₁} = 3 ∧
      (∀ x, P.attach x ≤ i₀ ∨ i₁ ≤ P.attach x) ∧
      ∃ s : Fin 3, {x | P.attach x ≤ i₀} = {e 0, e s.succ} ∨
        {x | P.attach x ≤ i₀}ᶜ = {e 0, e s.succ} := by
  set n := P.length with hn
  -- the attachment indices, through `e`
  set a : Fin 4 → ℕ := fun i ↦ (P.attach (e i)).val with ha
  have han : ∀ i, a i ≤ n := fun i ↦ Nat.lt_succ_iff.mp (P.attach (e i)).isLt
  set W : ℕ → ℕ := fun k ↦ (Finset.univ.filter fun i ↦ a i ≤ k).card with hW
  set w : ℕ → ℕ := fun k ↦ (Finset.univ.filter fun i ↦ a i = k).card with hw
  have hWw : ∀ k, W (k + 1) = W k + w (k + 1) := fun k ↦ by
    simp only [hW, hw]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun i _ h h' ↦ by omega)]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hW0 : W 0 = w 0 := by
    simp only [hW, hw, Nat.le_zero]
  have hWn : W n = 4 := by
    simp only [hW]
    rw [Finset.filter_true_of_mem fun i _ ↦ han i, Finset.card_univ, Fintype.card_fin]
  have hWmono : Monotone W := fun k k' hkk' ↦ Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans hkk'
  -- the bound at a vertex, in terms of `w`
  have hcard : ∀ k : Fin (n + 1), Nat.card {x // P.attach x = k} = w k.val := fun k ↦ by
    rw [← Nat.card_congr (e.subtypeEquiv (p := fun i ↦ P.attach (e i) = k) fun i ↦ Iff.rfl),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [hw, ha, Fin.ext_iff]
  have hb : ∀ k (hk : k ≤ n), Multiset.card (P.edgesAt ⟨k, by omega⟩) + w k ≤ 3 := fun k hk ↦ by
    have := h3 ⟨k, by omega⟩
    rwa [hcard] at this
  have hn0 : 0 < n := by
    by_contra h0
    have hn' : n = 0 := by omega
    have := hb 0 (by omega)
    have h4 : W 0 = 4 := hn' ▸ hWn
    omega
  have hε1 : ∀ k (hk : k ≤ n), 1 ≤ Multiset.card (P.edgesAt ⟨k, by omega⟩) := fun k hk ↦
    P.one_le_card_edgesAt hn0 _
  have hε2 : ∀ k (hk : 0 < k) (hk' : k < n), Multiset.card (P.edgesAt ⟨k, by omega⟩) = 2 :=
    fun k hk hk' ↦ card_edgesAt_of_pos_of_lt P _ hk hk'
  -- `i₀`: the second smallest index, `i₁`: the third
  have hex2 : ∃ k, 2 ≤ W k := ⟨n, by omega⟩
  have hex3 : ∃ k, 3 ≤ W k := ⟨n, by omega⟩
  set i₀ := Nat.find hex2 with hi₀
  set i₁ := Nat.find hex3 with hi₁
  have h2i₀ : 2 ≤ W i₀ := Nat.find_spec hex2
  have h3i₁ : 3 ≤ W i₁ := Nat.find_spec hex3
  have hlt₀ : ∀ k, k < i₀ → W k ≤ 1 := fun k hk ↦ by
    have := Nat.find_min hex2 hk; omega
  have hlt₁ : ∀ k, k < i₁ → W k ≤ 2 := fun k hk ↦ by
    have := Nat.find_min hex3 hk; omega
  have hi₁n : i₁ ≤ n := Nat.find_min' hex3 (by omega)
  -- the count up to `k`, from the count before `k`
  have hstep : ∀ k, 0 < k → W k = W (k - 1) + w k := fun k hk ↦ by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simpa using hWw k
  -- exactly two at or before `i₀`
  have hW₀ : W i₀ = 2 := by
    by_contra hne
    have h3 : 3 ≤ W i₀ := by omega
    rcases Nat.eq_zero_or_pos i₀ with h0 | hpos
    · rw [h0, hW0] at h3
      have := hb 0 (by omega)
      have := hε1 0 (by omega)
      omega
    · have hprev := hlt₀ (i₀ - 1) (by omega)
      have hs := hstep i₀ hpos
      have hi₀n : i₀ ≤ n := Nat.find_min' hex2 (by omega : 2 ≤ W n)
      have := hb i₀ hi₀n
      rcases lt_or_eq_of_le hi₀n with hlt | heq
      · have := hε2 i₀ hpos hlt
        omega
      · have h4 : W i₀ = 4 := heq ▸ hWn
        have := hε1 i₀ hi₀n
        omega
  have hi₀₁ : i₀ < i₁ := by
    by_contra hle
    have := hWmono (show i₁ ≤ i₀ by omega)
    omega
  have hi₀n : i₀ < n := by omega
  refine ⟨⟨i₀, by omega⟩, ⟨i₁, by omega⟩, Fin.mk_lt_mk.mpr hi₀₁, ?_, ?_, fun x ↦ ?_, ?_⟩
  · -- `B i₀` carries three edges
    rw [hcard]
    refine le_antisymm (hb i₀ hi₀n.le) ?_
    rcases Nat.eq_zero_or_pos i₀ with h0 | hpos
    · have h := hW₀
      simp only [h0, hW0] at h ⊢
      have := hε1 0 (by omega)
      omega
    · have hprev := hlt₀ (i₀ - 1) (by omega)
      have hs := hstep i₀ hpos
      have := hε2 i₀ hpos hi₀n
      dsimp only
      omega
  · -- `B i₁` carries three edges
    rw [hcard]
    refine le_antisymm (hb i₁ hi₁n) ?_
    have hprev := hlt₁ (i₁ - 1) (by omega)
    have hs := hstep i₁ (by omega)
    rcases lt_or_eq_of_le hi₁n with hlt | heq
    · have := hε2 i₁ (by omega) hlt
      dsimp only
      omega
    · have := hε1 i₁ hi₁n
      have hWi : W i₁ = 4 := by rw [heq]; exact hWn
      dsimp only
      omega
  · -- nothing strictly between
    by_contra hno
    push Not at hno
    obtain ⟨h1, h2⟩ := hno
    obtain ⟨i, rfl⟩ := e.surjective x
    have hai : i₀ < a i := h1
    have hai' : a i < i₁ := h2
    have hmono := hlt₁ (a i) hai'
    have hsub : (Finset.univ.filter fun j ↦ a j ≤ i₀) ∪ {i} ⊆
        Finset.univ.filter fun j ↦ a j ≤ a i := by
      intro j hj
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hj ⊢
      rcases hj with hj | rfl
      · omega
      · exact le_rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)),
      Finset.card_singleton] at hc
    simp only [hW] at hW₀ hmono
    omega
  · -- the two at or before `i₀`
    have hS : ∀ i, e i ∈ {x | P.attach x ≤ ⟨i₀, by omega⟩} ↔ a i ≤ i₀ := fun i ↦ Iff.rfl
    set Tf := Finset.univ.filter fun i ↦ a i ≤ i₀ with hTf
    have hT2 : Tf.card = 2 := hW₀
    -- reading a two-element set of indices back as a set of edges
    have key : ∀ (U : Set (M₀.graph.ndEdges A₀.val)) (V : Finset (Fin 4)),
        (∀ i, e i ∈ U ↔ i ∈ V) → V.card = 2 → 0 ∈ V →
          ∃ s : Fin 3, U = {e 0, e s.succ} := by
      intro U V hUV hV2 hV0
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hV2
      have hk : ∃ k : Fin 4, k ≠ 0 ∧ ∀ i, i ∈ ({p, q} : Finset (Fin 4)) ↔ i = 0 ∨ i = k := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hV0 ⊢
        rcases hV0 with rfl | rfl
        · exact ⟨q, hpq.symm, fun i ↦ Iff.rfl⟩
        · exact ⟨p, hpq, fun i ↦ or_comm⟩
      obtain ⟨k, hk0, hk⟩ := hk
      obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk0
      refine ⟨s, Set.ext fun x ↦ ?_⟩
      obtain ⟨i, rfl⟩ := e.surjective x
      rw [hUV, hk]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq]
    by_cases h0 : 0 ∈ Tf
    · obtain ⟨s, hs⟩ := key _ Tf (fun i ↦ by rw [hS]; simp [hTf]) hT2 h0
      exact ⟨s, .inl hs⟩
    · obtain ⟨s, hs⟩ := key _ Tfᶜ (fun i ↦ by
        rw [Set.mem_compl_iff, hS, Finset.mem_compl]; simp [hTf])
        (by rw [Finset.card_compl, hT2, Fintype.card_fin]) (Finset.mem_compl.mpr h0)
      exact ⟨s, .inr hs⟩

end LocalPicture

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

namespace CompatibleMember

variable {L : M.Labelling m m}

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- In a picture through `f` at `A₀`, each edge `x` of `G₀` at `A₀` arrives at `B_(attach x)`. -/
theorem HasPictureVia.exists_attachesVia {N : CompatibleMember L M₀} {f : M₀.Iso N.limit}
    {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P)
    (x : M₀.graph.ndEdges A₀.val) : ∃ X, N.AttachesVia f x X := by
  obtain ⟨B, -, -, -, hBr, -, -, -, -, -, hatt⟩ := hP
  rcases hsc : f.graphEdge x.val.val with ⟨s, c⟩
  obtain ⟨j, rfl⟩ := Quotient.exists_rep c
  exact ⟨B (P.attach x), ((hBr _).mp ⟨_, rfl⟩).1, s, j, hsc, hatt x s j hsc⟩

/-- Var26, §5.1 (L1229–1234): with the four non-dangling edges `e 0, …, e 3` of `G₀` at the
4-valent vertex `A`, every member of `P*(M₀)` has exactly one Type: it puts `e 0` at one end with
exactly one of `e 1, e 2, e 3`. -/
theorem existsUnique_hasSplitVia (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (A : V(M₀.graph)) (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit) :
    ∃! s : Fin 3, N.HasSplitVia f A {e 0, e s.succ} := by
  classical
  have hndA : ¬ M₀.graph.IsDanglingVertex A.val := fun hd ↦ by
    rw [ndDegree_eq_zero_of_isDanglingVertex hd] at hA
    omega
  obtain ⟨P, hP⟩ := exists_hasPictureVia hM hg A hndA N hN f
  have hgN := N.genus_limit hM hg hN f
  have hg2N : 2 ≤ N.datum.graph.genus := by
    have := hN.1.2.1
    have := IsFD.two_le_genus hM
    have := hM.2.2
    omega
  -- the counting at the vertices of the picture
  have h3 : ∀ k, Multiset.card (P.edgesAt k) + Nat.card {x // P.attach x = k} ≤ 3 := by
    obtain ⟨B, e', hB, he', hBr, her, hl, -, -, -, hatt⟩ := hP
    intro k
    rw [← HasPictureVia.ndDegree_eq hgN hB he' hBr her hl hatt k]
    exact ndDegree_le_three_of_card N.datum.connected_graph hg2N
      (by rw [hN.1.2.1]; exact hN.1.2.2.2.2.2.2) _
  obtain ⟨i₀, i₁, hlt, h₀, h₁, hmid, s, hs⟩ := P.exists_split_of_le_three e h3
  have hsplit := hasSplitVia_of_hasPictureVia hM hg N hN f P hP i₀ i₁ hlt h₀ h₁ hmid
  refine ⟨s, ?_, fun s' hs' ↦ ?_⟩
  · rcases hs with hs | hs
    · rwa [hs] at hsplit
    · rwa [← hasSplitVia_compl_iff, hs] at hsplit
  -- uniqueness: the edge `h₁` of `H(N)` above the contracted edge is unique
  have hsp : N.HasSplitVia f A {e 0, e s.succ} := by
    rcases hs with hs | hs
    · rwa [hs] at hsplit
    · rwa [← hasSplitVia_compl_iff, hs] at hsplit
  by_contra hne
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hcard : Nat.card E(combinatorialType N.limit.graph) + 1 =
      Nat.card E(combinatorialType N.datum.graph) := by
    have h1 := Nat.card_congr f.typeEdgeEquiv
    have h2 := hN.1.2.2.2.2.2.2
    have h3 := hPM.2.2.2.2.2.2
    omega
  obtain ⟨k₀, -, huniq⟩ := N.isLimit.existsUnique_subset_edgesAbove hgN hcard
  obtain ⟨k₁, hk₁, H₁⟩ := hsp
  obtain ⟨k₂, hk₂, H₂⟩ := hs'
  obtain rfl := (huniq k₁ hk₁).trans (huniq k₂ hk₂).symm
  obtain ⟨X, hX⟩ := hP.exists_attachesVia (e 0)
  obtain ⟨Y, hY⟩ := hP.exists_attachesVia (e s'.succ)
  have h1 := H₁ _ _ _ _ hX hY
  have h2 := H₂ _ _ _ _ hX hY
  have hs0 : s'.succ ≠ 0 := Fin.succ_ne_zero s'
  have hss : s'.succ ≠ s.succ := fun h ↦ hne (Fin.succ_injective _ h)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq,
    true_or, hs0, hss, false_or, or_true, iff_false, true_iff] at h1 h2
  exact h1.mpr h2 trivial

end CompatibleMember

end GluingDatum

end DV19
