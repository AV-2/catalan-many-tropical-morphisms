/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W3
public import DV19.Constructions.W2Members
public import DV19.Constructions.W2Pictures
public import DV19.Constructions.W2Local
public import DV19.Constructions.W2Balance

/-!
# Case {w2}: `val w₀ = 2`

DV19, §6.7, Case {w2} (L3576–4238). If `val w₀ = 2` then `ch w₀ = 2` (Eq. (C)) and
`r₀(A₀) = val A₀ - 2` above `w₀`. The trees contracting to `T₀` are `T_∅` (`val u = 1`,
`val v = 3`) and `T₂` (`val u = val v = 2`). At an end `x` of the contracted edge of a member, the
tree is `T_∅` when `x` gets none or both of the two edges at `w₀`, and `T₂` when it gets one.

* `contribution_r0` (the unlabelled paragraph L3578–3584, in Constructions/W2Local): an `r₀ = 0`
  vertex contributes `0` on `T_∅` (at the leaf end) and `s = σ₀(J₀, 2) = σ₀(J₀, 3)` on `T₂`.
* {w2-r2}, the vertex with `r₀ = 2` (`val A₀ = 4`): `R2.nd3_cardinality` (Cardinality M or P),
  the leaves `R2.M11`, `R2.M1k`, `R2.Mkk`, `R2.P` (Eqs. (6)–(9)), `R2.nd2_cardinality`,
  `R2.Nd2M.false` (impossible: `M₀` would not have full rank), and `R2.Nd2P` (one member, with
  `det = 0`).
* {w2-r1}, the two vertices with `r₀ = 1` (`val A₀ = 3`): `R1.nd3_sizes`, `R1.nd2_sizes`, the
  leaves `R1.Nd3` and `R1.Nd2` (C, E and the per-vertex identity `sum_contribution`), and
  `R1.balance`, Eq. (10), with `B₀` "entirely analogous".
* `members_unique` (the U row) is in Constructions/W2Unique: the tree and the position at the
  vertices with `r₀ ≥ 1` determine the member.

Cardinality M and P are stated through the sizes (`k₃ + 1 = k₁ + k₂`, resp. `k₃ = k₁ + k₂ + 1`),
which the paper shows equivalent to the position of the dangling `e₄`. Labels `ℓ e` are those of
`h(e)` in `M` (hypothesis `hℓ`).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

namespace W2

/-- DV19, §6.7, Case {w2-r2-nd3} (L3588–3599). For the vertex `A₀` above `w₀` with `r₀(A₀) = 2`
and `nd(A₀) = 3`, label `Neigh_nd(A₀) = {e₁, e₂, e₃}` with `e₁`, `e₂` above one edge and `e₃` above
the other (the dangling `e₄` is the fourth edge at `A₀`). Then Cardinality M,
`k₃ + 1 = |A₀| = k₁ + k₂`, or Cardinality P, `k₃ = |A₀| = k₁ + k₂ + 1`. -/
theorem R2.nd3_cardinality (h : M₀.IsLimit M) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3) :
    ∃ e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val, (e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃) ∧
      (M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
        M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃) ∧
      (M₀.edgeIndex e₃.val + 1 = M₀.vertexIndex A₀ ∧
        M₀.vertexIndex A₀ = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val ∨
        M₀.edgeIndex e₃.val = M₀.vertexIndex A₀ ∧
          M₀.vertexIndex A₀ = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val + 1) := by
  -- Lemma 54: `2 = r₀(A₀) = 1 + 2|A₀| - k₁ - k₂ - k₃`. The three directions lie among the two
  -- edges at `w₀`; not all on one, since then `k₁ + k₂ + k₃ ≤ |A₀|`. Two on one edge give
  -- `k₁ + k₂ ≤ |A₀|`, the third `k₃ ≤ |A₀|`, and the two defects add up to `1`.
  classical
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hreq := DTMorphism.DanglingNoGlue.r_eq M₀.toDTMorphism hdngM₀ A₀
  obtain ⟨a, b, c, hab, hac, hbc, hN3⟩ := Set.ncard_eq_three.mp
    (show (M₀.graph.ndEdges A₀.val).ncard = 3 by rw [← ndDegree_eq_ncard_ndEdges, hnd])
  have hanot : a ∉ ({b, c} : Set E(M₀.graph)) := by
    rintro (h' | h')
    exacts [hab h', hac h']
  rw [hN3, finsum_mem_insert _ hanot (Set.toFinite _), finsum_mem_pair hbc, hr, hnd] at hreq
  have ha : a ∈ M₀.graph.ndEdges A₀.val := hN3 ▸ Set.mem_insert _ _
  have hb : b ∈ M₀.graph.ndEdges A₀.val := hN3 ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hc : c ∈ M₀.graph.ndEdges A₀.val :=
    hN3 ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  set φ := M₀.toDTMorphism
  have hat : ∀ e ∈ M₀.graph.ndEdges A₀.val, φ.edgeMap e ∈ W4.edgesAt t u := fun e he ↦ by
    have := φ.map_inc he.1
    rw [hA₀] at this
    exact this
  -- indices of edges at `A₀` above one edge of `T₀` add up to at most `|A₀|`
  have hsum : ∀ S : Finset E(M₀.graph), (∀ e ∈ S, e ∈ M₀.graph.ndEdges A₀.val) →
      ∀ s, (∀ e ∈ S, φ.edgeMap e = s) → S.Nonempty →
      ∑ e ∈ S, φ.edgeIndex e ≤ φ.vertexIndex A₀ := by
    rintro S hS s hs ⟨e₀, he₀⟩
    have hts : (T.contract {t.val}).Inc s.val (φ.vertexMap A₀).val := by
      rw [← hs e₀ he₀]; exact φ.map_inc (hS e₀ he₀).1
    exact φ.sum_edgeIndex_le_vertexIndex hts S fun e he ↦ ⟨(hS e he).1, hs e he⟩
  have hk : ∀ e : E(M₀.graph), (φ.edgeIndex e : ℤ) = M₀.edgeIndex e := fun _ ↦ rfl
  have hA : (φ.vertexIndex A₀ : ℤ) = M₀.vertexIndex A₀ := rfl
  -- the conclusion, for a pair `p, q` above one edge and `r` above the other
  have key : ∀ p q r : E(M₀.graph), p ∈ M₀.graph.ndEdges A₀.val → q ∈ M₀.graph.ndEdges A₀.val →
      r ∈ M₀.graph.ndEdges A₀.val → p ≠ q → p ≠ r → q ≠ r →
      (M₀.edgeIndex p : ℤ) + M₀.edgeIndex q + M₀.edgeIndex r = 2 * M₀.vertexIndex A₀ - 1 →
      φ.edgeMap p = φ.edgeMap q → φ.edgeMap q ≠ φ.edgeMap r →
      ∃ e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val, (e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃) ∧
        (φ.edgeMap e₁ = φ.edgeMap e₂ ∧ φ.edgeMap e₂ ≠ φ.edgeMap e₃) ∧
        (M₀.edgeIndex e₃.val + 1 = M₀.vertexIndex A₀ ∧
          M₀.vertexIndex A₀ = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val ∨
          M₀.edgeIndex e₃.val = M₀.vertexIndex A₀ ∧
            M₀.vertexIndex A₀ = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val + 1) := by
    intro p q r hp hq hr' hpq hpr hqr hS hφpq hφqr
    refine ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr'⟩, ⟨fun h' ↦ hpq (congrArg Subtype.val h'),
      fun h' ↦ hpr (congrArg Subtype.val h'), fun h' ↦ hqr (congrArg Subtype.val h')⟩,
      ⟨hφpq, hφqr⟩, ?_⟩
    have h1 := hsum {p, q}
      (fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hp
        · rw [Finset.mem_singleton.mp he]; exact hq)
      (φ.edgeMap q)
      (fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hφpq
        · rw [Finset.mem_singleton.mp he])
      ⟨p, Finset.mem_insert_self _ _⟩
    rw [Finset.sum_pair hpq] at h1
    have h2 := hsum {r} (fun e he ↦ by rw [Finset.mem_singleton.mp he]; exact hr') (φ.edgeMap r)
      (fun e he ↦ by rw [Finset.mem_singleton.mp he]) ⟨r, Finset.mem_singleton_self _⟩
    rw [Finset.sum_singleton] at h2
    have := hk p
    have := hk q
    have := hk r
    dsimp only
    omega
  have hS : (M₀.edgeIndex a : ℤ) + M₀.edgeIndex b + M₀.edgeIndex c =
      2 * M₀.vertexIndex A₀ - 1 := by
    rw [← hk, ← hk, ← hk, ← hA]
    push_cast at hreq
    linarith
  -- not all three directions on one edge
  have hnot3 : ¬ (φ.edgeMap a = φ.edgeMap b ∧ φ.edgeMap b = φ.edgeMap c) := by
    rintro ⟨h1, h2⟩
    have h3 := hsum {a, b, c}
      (fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | he
        · exact ha
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hb
        · rw [Finset.mem_singleton.mp he]; exact hc)
      (φ.edgeMap c)
      (fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | he
        · exact h1.trans h2
        rcases Finset.mem_insert.mp he with rfl | he
        · exact h2
        · rw [Finset.mem_singleton.mp he])
      ⟨a, Finset.mem_insert_self _ _⟩
    have hanot' : a ∉ ({b, c} : Finset E(M₀.graph)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hac⟩
    rw [Finset.sum_insert hanot', Finset.sum_pair hbc] at h3
    have := M₀.edgeIndex_pos a
    have := M₀.edgeIndex_pos b
    have := M₀.edgeIndex_pos c
    have := hk a
    have := hk b
    have := hk c
    omega
  -- two directions share an edge: there are only two edges at `w₀`
  have hE2 : (W4.edgesAt t u).ncard = 2 := W3.ncard_edgesAt.trans hw
  by_cases h1 : φ.edgeMap a = φ.edgeMap b
  · exact key a b c ha hb hc hab hac hbc hS h1 fun h2 ↦ hnot3 ⟨h1, h2⟩
  · by_cases h2 : φ.edgeMap a = φ.edgeMap c
    · exact key a c b ha hc hb hac hab hbc.symm (by linarith) h2 fun h3 ↦ h1 (h2.trans h3)
    · by_cases h3 : φ.edgeMap b = φ.edgeMap c
      · exact key b c a hb hc ha hbc hab.symm hac.symm (by linarith) h3 fun h4 ↦ h2 h4.symm
      · exfalso
        have hsub : ({φ.edgeMap a, φ.edgeMap b, φ.edgeMap c} : Set _) ⊆ W4.edgesAt t u := by
          rintro _ (rfl | rfl | rfl)
          exacts [hat a ha, hat b hb, hat c hc]
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_eq_three.mpr ⟨_, _, _, h1, h2, h3, rfl⟩, hE2] at this
        omega

/-- DV19, §6.7, Case {w2-r2-nd3-M-11} (C, Figure 32). At the end `x` of the contracted edge, the
member's tree is `T_∅` (`x` gets none or both of the edges at `w₀`) or `T₂` (one), and its picture
at the `r₀ = 2` vertex `A₀` is one of the listed ones: on `T_∅`, Base I.a `{(1, ℓ₁), (1, ℓ₁)}` or
I.b `{(1, ℓ₂), (1, ℓ₂)}`; on `T₂`, II.1.M `{(2, ℓ₃)}`. -/
theorem R2.M11.picture_mem (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : M₀.edgeIndex e₁.val = 1 ∧ M₀.edgeIndex e₂.val = 1)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    ((N.side f x ∩ W4.edgesAt t u = ∅ ∨
        N.side f x ∩ W4.edgesAt t u = W4.edgesAt t u) ∧ P.edgeData = {(1, ℓ e₁.val), (1, ℓ e₁.val)})
      ∨ ((N.side f x ∩ W4.edgesAt t u = ∅ ∨
        N.side f x ∩ W4.edgesAt t u = W4.edgesAt t u) ∧ P.edgeData = {(1, ℓ e₂.val), (1, ℓ e₂.val)})
      ∨ ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧ P.edgeData = {(2, ℓ e₃.val)}) := by
  exact R2.M11.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ hM' hk N hN f hf x
    hx hP

/-- DV19, §6.7, Case {w2-r2-nd3-M-11} (B, Eq. (6)). For members `N q`, one for each listed pair, the
balancing condition holds with the paper's weights `K = (1, 1, 4)`. -/
theorem R2.M11.balance (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : M₀.edgeIndex e₁.val = 1 ∧ M₀.edgeIndex e₂.val = 1)
    (N : Fin 3 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = (![0,
        0,
        1] : Fin 3 → ℕ) q ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(1, ℓ e₁.val), (1, ℓ e₁.val)},
        {(1, ℓ e₂.val), (1, ℓ e₂.val)},
        {(2, ℓ e₃.val)}] :
        Fin 3 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (![1,
        1,
        4] : Fin 3 → ℝ) q *
      (N q).labelling.matrix.det = 0 := by
  exact R2.M11.sum_mul_det_eq_zero h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hM' hk N hN f
    hf hpic

/-- DV19, §6.7, Case {w2-r2-nd3-M-1k} (C, Figure 33). At the end `x` of the contracted edge, the
member's tree is `T_∅` (`x` gets none or both of the edges at `w₀`) or `T₂` (one), and its
picture at the `r₀ = 2` vertex `A₀` is one of the listed ones: on `T_∅`, Base I.a `{(1, ℓ₁), (1,
ℓ₁)}`; on `T₂`, II.2.2.M `{(1, ℓ₁), (k - 1, ℓ₂)}` and II.1.M `{(k + 1, ℓ₃)}`, with `k = k₂`. The
paper's right-hand side lacks a factor 2. -/
theorem R2.M1k.picture_mem (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : M₀.edgeIndex e₁.val = 1 ∧ 2 ≤ M₀.edgeIndex e₂.val)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    ((N.side f x ∩ W4.edgesAt t u = ∅ ∨
        N.side f x ∩ W4.edgesAt t u = W4.edgesAt t u) ∧ P.edgeData = {(1, ℓ e₁.val), (1, ℓ e₁.val)})
      ∨ ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
        P.edgeData = {(1, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)})
      ∨ ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
        P.edgeData = {(M₀.edgeIndex e₂.val + 1, ℓ e₃.val)}) := by
  exact R2.M1k.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ hM' hk N hN f hf x
    hx hP

/-- DV19, §6.7, Case {w2-r2-nd3-M-1k} (B, Eq. (7)). For members `N q`, one for each listed pair, the
balancing condition holds with the paper's weights `K = (1, 2 * ((M₀.edgeIndex e₂.val : ℝ) - 1), 2 *
((M₀.edgeIndex e₂.val : ℝ) + 1))`. -/
theorem R2.M1k.balance (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : M₀.edgeIndex e₁.val = 1 ∧ 2 ≤ M₀.edgeIndex e₂.val)
    (N : Fin 3 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = (![0,
        1,
        1] : Fin 3 → ℕ) q ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(1, ℓ e₁.val), (1, ℓ e₁.val)},
        {(1, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₂.val + 1, ℓ e₃.val)}] :
        Fin 3 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (![1,
        2 * ((M₀.edgeIndex e₂.val : ℝ) - 1),
        2 * ((M₀.edgeIndex e₂.val : ℝ) + 1)] : Fin 3 → ℝ) q *
      (N q).labelling.matrix.det = 0 := by
  exact R2.M1k.sum_mul_det_eq_zero h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hM' hk N hN f
    hf hpic

/-- DV19, §6.7, Case {w2-r2-nd3-M-kk} (C, L3812–3917, Figure 34). At the end `x` of the contracted
edge,
the member's tree is `T_∅` (`x` gets none or both of the edges at `w₀`) or `T₂` (one), and its
picture at the `r₀ = 2` vertex `A₀` is one of the listed ones: on `T₂`, II.2.1.M `{(k₁ - 1, ℓ₁),
(k₂, ℓ₂)}`, II.2.2.M `{(k₁, ℓ₁), (k₂ - 1, ℓ₂)}` and II.1.M `{(k₁ + k₂, ℓ₃)}`; Base I is precluded.
-/
theorem R2.Mkk.picture_mem (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : 2 ≤ M₀.edgeIndex e₁.val ∧ 2 ≤ M₀.edgeIndex e₂.val)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
      P.edgeData = {(M₀.edgeIndex e₁.val - 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)})
      ∨ ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
        P.edgeData = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)})
      ∨ ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
        P.edgeData = {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}) := by
  exact R2.Mkk.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ hM' hk N hN f hf x
    hx hP

/-- DV19, §6.7, Case {w2-r2-nd3-M-kk} (B, Eq. (8)). For members `N q`, one for each listed pair, the
balancing condition holds with the paper's weights `K = ((M₀.edgeIndex e₁.val : ℝ) - 1,
(M₀.edgeIndex e₂.val : ℝ) - 1, (M₀.edgeIndex e₁.val : ℝ) + M₀.edgeIndex e₂.val)`. -/
theorem R2.Mkk.balance (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : 2 ≤ M₀.edgeIndex e₁.val ∧ 2 ≤ M₀.edgeIndex e₂.val)
    (N : Fin 3 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = (![1,
        1,
        1] : Fin 3 → ℕ) q ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(M₀.edgeIndex e₁.val - 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)},
        {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}] :
        Fin 3 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (![(M₀.edgeIndex e₁.val : ℝ) - 1,
        (M₀.edgeIndex e₂.val : ℝ) - 1,
        (M₀.edgeIndex e₁.val : ℝ) + M₀.edgeIndex e₂.val] : Fin 3 → ℝ) q *
      (N q).labelling.matrix.det = 0 := by
  exact R2.Mkk.sum_mul_det_eq_zero h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hM' hk N hN f
    hf hpic

/-- DV19, §6.7, Case {w2-r2-nd3-P} (C, L3922–4021, Figure 35). At the end `x` of the contracted
edge,
the member's tree is `T_∅` (`x` gets none or both of the edges at `w₀`) or `T₂` (one), and its
picture at the `r₀ = 2` vertex `A₀` is one of the listed ones: on `T₂`, II.2.1.P `{(k₁ + 1, ℓ₁),
(k₂, ℓ₂)}`, II.2.2.P `{(k₁, ℓ₁), (k₂ + 1, ℓ₂)}` and II.1.P `{(k₁ + k₂, ℓ₃)}`; Base I is precluded.
-/
theorem R2.P.picture_mem (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hP' : M₀.edgeIndex e₃.val = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val + 1)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
      P.edgeData = {(M₀.edgeIndex e₁.val + 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)})
      ∨ ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
        P.edgeData = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val + 1, ℓ e₂.val)})
      ∨ ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
        P.edgeData = {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}) := by
  exact R2.P.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ hP' N hN f hf x hx hP

/-- DV19, §6.7, Case {w2-r2-nd3-P} (B, Eq. (9)). For members `N q`, one for each listed pair, the
balancing condition holds with the paper's weights `K = ((M₀.edgeIndex e₁.val : ℝ) + 1,
(M₀.edgeIndex e₂.val : ℝ) + 1, (M₀.edgeIndex e₁.val : ℝ) + M₀.edgeIndex e₂.val)`. -/
theorem R2.P.balance (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hP' : M₀.edgeIndex e₃.val = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val + 1)
    (N : Fin 3 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = (![1,
        1,
        1] : Fin 3 → ℕ) q ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(M₀.edgeIndex e₁.val + 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)},
        {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}] :
        Fin 3 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (![(M₀.edgeIndex e₁.val : ℝ) + 1,
        (M₀.edgeIndex e₂.val : ℝ) + 1,
        (M₀.edgeIndex e₁.val : ℝ) + M₀.edgeIndex e₂.val] : Fin 3 → ℝ) q *
      (N q).labelling.matrix.det = 0 := by
  exact R2.P.sum_mul_det_eq_zero h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hP' N hN f hf
    hpic

/-- DV19, §6.7, Case {w2-r2-nd2} (L4026–4034). For the vertex `A₀` above `w₀` with `r₀(A₀) = 2`
and `Neigh_nd(A₀) = {e₂, e₃}` (the other two edges at `A₀` are dangling): `e₂`, `e₃` lie above
different edges, and `k₂ = k₃` (Cardinality M) or `|k₂ - k₃| = 2` (Cardinality P). -/
theorem R2.nd2_cardinality (h : M₀.IsLimit M) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus) (A₀ : V(M₀.graph))
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 2)
    (e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃) :
    M₀.edgeIndex e₂.val = M₀.edgeIndex e₃.val ∨ M₀.edgeIndex e₃.val = M₀.edgeIndex e₂.val + 2 ∨
      M₀.edgeIndex e₂.val = M₀.edgeIndex e₃.val + 2 := by
  -- Lemma 54: `2 = r₀(A₀) = 2|A₀| - |e₂| - |e₃|`, and each `|eᵢ| ≤ |A₀|`.
  classical
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hreq := DTMorphism.DanglingNoGlue.r_eq M₀.toDTMorphism hdngM₀ A₀
  have hne : e₂.val ≠ e₃.val := fun h' ↦ he (Subtype.ext h')
  have hN2 : M₀.graph.ndEdges A₀.val = {e₂.val, e₃.val} := by
    refine (Set.eq_of_subset_of_ncard_le (by rintro _ (rfl | rfl); exacts [e₂.prop, e₃.prop])
      ?_ (Set.toFinite _)).symm
    rw [Set.ncard_pair hne, ← ndDegree_eq_ncard_ndEdges, hnd]
  rw [hN2, finsum_mem_pair hne, hr, hnd] at hreq
  have hb : ∀ e : M₀.graph.ndEdges A₀.val, M₀.edgeIndex e.val ≤ M₀.vertexIndex A₀ := fun e ↦ by
    have := M₀.toDTMorphism.sum_edgeIndex_le_vertexIndex (M₀.toDTMorphism.map_inc e.prop.1)
      {e.val} fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact ⟨e.prop.1, rfl⟩
    rw [Finset.sum_singleton] at this
    exact this
  have h2 := hb e₂
  have h3 := hb e₃
  change (2 : ℤ) = ((2 : ℕ) : ℤ) - 2 + 2 * (M₀.vertexIndex A₀ : ℤ) -
    ((M₀.edgeIndex e₂.val : ℤ) + M₀.edgeIndex e₃.val) at hreq
  omega

/-- DV19, §6.7, Case {w2-r2-nd2-M} (L4030): impossible. If `k₂ = k₃`, the columns of `t₂` and `t₃`
in `A_{M₀}` agree, against the full rank of `M₀` (Lemma 70). -/
theorem R2.Nd2M.false (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 2)
    (e₂ e₃ : M₀.graph.ndEdges A₀.val)
    (hφ : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (he : e₂ ≠ e₃) (hk : M₀.edgeIndex e₂.val = M₀.edgeIndex e₃.val) : False := by
  -- The paper's proof (L4030): with `|e₂| = |e₃|` the columns of `A_{M₀}` at the two edges at `w₀`
  -- agree, against Lemma 70. Every vertex above `w₀` met by an edge of `H` is divalent in `G̃₀`,
  -- with its two edges above different edges and of one index: `A₀` by `hk`, and the others have
  -- `r = 0` (`ch w₀ = 2 = r₀(A₀)`), so index `|A|` (Lemma 50's core).
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have := Fintype.ofFinite V(M₀.graph)
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have := Fintype.ofFinite E(T.contract {t.val})
  have hli := (h.hasFullRank hg hM.hasFullRank).linearIndependent
  have hC := h.change_add_degree huv hg hcmM
  rw [hw] at hC
  set φ := M₀.toDTMorphism
  set w := contractVertex {t.val} u
  -- the other vertices above `w₀` have `r = 0`
  have hr0 : ∀ A₁ : V(M₀.graph), φ.vertexMap A₁ = w → A₁ ≠ A₀ → φ.r A₁ = 0 := by
    intro A₁ hA₁ hne
    have hsum : φ.r A₀ + φ.r A₁ ≤ φ.change w := by
      rw [DTMorphism.change, finsum_congr fun B ↦ finsum_eq_if, finsum_eq_sum_of_fintype]
      calc φ.r A₀ + φ.r A₁ = ∑ B ∈ {A₀, A₁}, if φ.vertexMap B = w then φ.r B else 0 := by
            rw [Finset.sum_pair hne.symm, ite_eq_left hA₀, ite_eq_left hA₁]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun B _ _ ↦ by
            split_ifs
            exacts [φ.r_nonneg B, le_rfl]
    have := φ.r_nonneg A₁
    push_cast at hC
    omega
  have hat : ∀ A : V(M₀.graph), φ.vertexMap A = w → ∀ e : E(M₀.graph), M₀.graph.Inc e.val A.val →
      φ.edgeMap e ∈ W4.edgesAt t u := fun A hA e he ↦ by
    have := φ.map_inc he
    rw [hA] at this
    exact this
  have hE2 : (W4.edgesAt t u).ncard = 2 := W3.ncard_edgesAt.trans hw
  have hEeq : W4.edgesAt t u = {φ.edgeMap e₂, φ.edgeMap e₃} := by
    refine (Set.eq_of_subset_of_ncard_le (by
      rintro _ (rfl | rfl)
      exacts [hat A₀ hA₀ _ e₂.prop.1, hat A₀ hA₀ _ e₃.prop.1]) ?_ (Set.toFinite _)).symm
    rw [Set.ncard_pair hφ, hE2]
  have he' : e₂.val ≠ e₃.val := fun h' ↦ he (Subtype.ext h')
  have hN2 : M₀.graph.ndEdges A₀.val = {e₂.val, e₃.val} := by
    refine (Set.eq_of_subset_of_ncard_le (by rintro _ (rfl | rfl); exacts [e₂.prop, e₃.prop])
      ?_ (Set.toFinite _)).symm
    rw [Set.ncard_pair he', ← ndDegree_eq_ncard_ndEdges, hnd]
  -- the vertices above `w₀` that are not dangling
  have hnd2 : ∀ A : V(M₀.graph), φ.vertexMap A = w → ¬ M₀.graph.IsDanglingVertex A.val →
      M₀.graph.ndDegree A.val = 2 := fun A hA hd ↦ by
    by_cases hAA : A = A₀
    · rw [hAA]; exact hnd
    · have hinj := IsLimit.injOn_ndEdges_of_r_eq_zero h hM hg hH A (hr0 A hA hAA)
      have hsub : φ.edgeMap '' M₀.graph.ndEdges A.val ⊆ W4.edgesAt t u := by
        rintro _ ⟨e, he, rfl⟩; exact hat A hA e he.1
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [hinj.ncard_image, ← ndDegree_eq_ncard_ndEdges, hE2] at h1
      have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph A.prop hd
      omega
  have hnotd : ∀ (hh : E(combinatorialType M₀.graph)) (A : V(M₀.graph)),
      (∃ e ∈ hh.val, M₀.graph.Inc e A.val) → ¬ M₀.graph.IsDanglingVertex A.val := by
    rintro hh A ⟨e, he, hinc⟩
    exact not_isDanglingVertex_of_inc (mem_edgeSet_deleteDangling_of_mem he) hinc
  have hcol : ∀ hh : E(combinatorialType M₀.graph),
      φ.edgeLengthMatrix hh (φ.edgeMap e₂) = φ.edgeLengthMatrix hh (φ.edgeMap e₃) := by
    intro hh
    have hw₂ : (T.contract {t.val}).Inc (φ.edgeMap e₂).val w.val := hat A₀ hA₀ _ e₂.prop.1
    have hw₃ : (T.contract {t.val}).Inc (φ.edgeMap e₃).val w.val := hat A₀ hA₀ _ e₃.prop.1
    refine φ.edgeLengthMatrix_apply_eq_of_forall_ndEdges hw₂ hw₃ (fun e _ hev ↦ ?_)
      (fun A hA hAh ↦ ?_) (fun A ↦ if A = A₀ then M₀.edgeIndex e₂.val else φ.vertexIndex A)
      (fun A hA hAh e he ↦ ?_) (fun A hA hAh e he e₁ he₁ hee ↦ ?_)
    · have : φ.edgeMap e ∈ W4.edgesAt t u := hev
      rw [hEeq] at this
      exact this
    · rw [degree_eq_incidenceCount]
      exact hnd2 A hA (hnotd hh A hAh)
    · by_cases hAA : A = A₀
      · have he0 : e ∈ M₀.graph.ndEdges A₀.val := hAA ▸ he
        simp only [hAA, ↓reduceIte]
        rw [hN2] at he0
        rcases he0 with h' | h'
        · rw [h']; rfl
        · rw [h']; exact hk.symm
      · simp only [hAA, ↓reduceIte]
        exact φ.edgeIndex_eq_vertexIndex_of_r_eq_zero (hr0 A hA hAA)
          (hnd2 A hA (hnotd hh A hAh)) (fun e _ hd ↦ hdngM₀.2 e hd) e he
    · by_cases hAA : A = A₀
      · have he0 : e ∈ M₀.graph.ndEdges A₀.val := hAA ▸ he
        have he₁0 : e₁ ∈ M₀.graph.ndEdges A₀.val := hAA ▸ he₁
        rw [hN2] at he0 he₁0
        rcases he0 with h1 | h1 <;> rcases he₁0 with h2 | h2
        · exact absurd (h1.trans h2.symm) hee
        · rw [h1, h2]; exact hφ
        · rw [h1, h2]; exact Ne.symm hφ
        · exact absurd (h1.trans h2.symm) hee
      · exact fun h' ↦ hee
          (IsLimit.injOn_ndEdges_of_r_eq_zero h hM hg hH A (hr0 A hA hAA) he he₁ h')
  exact hφ (hli.injective (funext fun hh ↦ by simp only [Matrix.col_apply]; exact hcol hh))

/-- DV19, §6.7, Case {w2-r2-nd2-P} (C, L4034–4082, Figure 36). At the end `x` of the contracted
edge,
the member's tree is `T_∅` (`x` gets none or both of the edges at `w₀`) or `T₂` (one), and its
picture at the `r₀ = 2` vertex `A₀` is one of the listed ones: on `T₂`, one edge `{(k₂ + 1, ℓ₂)}`;
Base I is precluded. -/
theorem R2.Nd2P.picture_mem (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 2)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ : M₀.graph.ndEdges A₀.val)
    (hφ : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hk : M₀.edgeIndex e₃.val = M₀.edgeIndex e₂.val + 2)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
      P.edgeData = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)}) := by
  exact R2.Nd2P.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ hφ hk N hN f hf x hx hP

/-- DV19, §6.7, Case {w2-r2-nd2-P} (L4082). The member is not full-dimensional: the `M₀`
equations `c_h + k₂ s = 0` and `c_h + (k₂ + 2) s = 0` force `c^(1) = c_h + (k₂ + 1) s = 0`. So
the balancing condition holds with the single weight `1`. -/
theorem R2.Nd2P.det_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 2)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ : M₀.graph.ndEdges A₀.val)
    (hφ : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hk : M₀.edgeIndex e₃.val = M₀.edgeIndex e₂.val + 2) (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) :
    N.labelling.matrix.det = 0 := by
  -- With `y` the other end: `det = σ(P) - Σ_x = σ(P) - Σ_y` (`R2.det_eq`), where `Σ_x`, `Σ_y` are
  -- `c(ℓ₂)/k₂` and `c(ℓ₂)/(k₂ + 2)` in some order (one edge at `w₀` at each end; `ℓ₃ = ℓ₂`). So
  -- `c(ℓ₂) = 0` (the paper's `c_h + k₂ s = 0 = c_h + (k₂ + 2) s`), and `σ(P) = c(ℓ₂)/(k₂ + 1) = 0`.
  classical
  set c := L.matrix.adjugate (L.tree t) with hc
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hd := not_isDanglingVertex_of_r_ne_zero h huv hM hg hA₀ (by rw [hr]; norm_num)
  obtain ⟨P, hP⟩ := exists_hasPictureVia_of_r_le_two h huv hM hg A₀ hA₀ hr.le hd (by omega) N hN f
  obtain ⟨y, hxy⟩ := hx
  set y' : V(N.tree) := ⟨y, hxy.right_mem⟩
  have hxy' : N.tree.IsLink N.edge.val x.val y'.val := hxy
  have hpic := fun (z : V(N.tree)) (hz : N.tree.Inc N.edge.val z.val) ↦
    R2.Nd2P.picture_mem h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ hφ hk N hN f hf z hz hP
  have hx1 := (hpic x hxy'.inc_left).1
  have hy1 := (hpic y' hxy'.inc_right).1
  have hdx := R2.det_eq h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ N hN f hf x hxy'.inc_left hx1.le hP
  have hdy := R2.det_eq h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ N hN f hf y' hxy'.inc_right hy1.le hP
  rw [← hc] at hdx hdy
  -- the two non-dangling edges and the two edges at `w₀`
  have he23 : e₂.val ≠ e₃.val := fun h' ↦ hφ (congrArg M₀.toDTMorphism.edgeMap h')
  have hN2 : M₀.graph.ndEdges A₀.val = {e₂.val, e₃.val} := by
    refine (Set.eq_of_subset_of_ncard_le (by rintro _ (rfl | rfl); exacts [e₂.prop, e₃.prop])
      ?_ (Set.toFinite _)).symm
    rw [Set.ncard_pair he23, ← ndDegree_eq_ncard_ndEdges, hnd]
  have hmem : ∀ e ∈ M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap e ∈ W4.edgesAt t u :=
    fun e he ↦ by
      have := M₀.toDTMorphism.map_inc he.1
      rw [hA₀] at this
      exact this
  have hW : W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₂, M₀.toDTMorphism.edgeMap e₃} := by
    refine (Set.eq_of_subset_of_ncard_le (by
      rintro _ (rfl | rfl)
      exacts [hmem _ e₂.prop, hmem _ e₃.prop]) ?_ (Set.toFinite _)).symm
    rw [Set.ncard_pair hφ, W3.ncard_edgesAt, hw]
  have hside : ∀ e ∈ M₀.graph.ndEdges A₀.val, (M₀.toDTMorphism.edgeMap e ∈ N.side f y' ↔
      M₀.toDTMorphism.edgeMap e ∉ N.side f x) := fun e he ↦
    CompatibleMember.mem_side_iff_not_mem_side h huv hg hM.isChangeMinimal N hN.1.2.2.1 f hxy'
      (hmem e he)
  -- `Σ_z` is the term of the one edge whose image is on the side of `z`
  have hsep : ∀ (z : V(N.tree)) (a b : M₀.graph.ndEdges A₀.val),
      ({a.val, b.val} : Set E(M₀.graph)) = {e₂.val, e₃.val} → a.val ≠ b.val →
      M₀.toDTMorphism.edgeMap a ∈ N.side f z → M₀.toDTMorphism.edgeMap b ∉ N.side f z →
      ∑ᶠ e ∈ {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f z},
        c (ℓ e) / M₀.edgeIndex e = c (ℓ a) / M₀.edgeIndex a := by
    intro z a b hab hne ha hb
    have : {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f z} = {a.val} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨he, hez⟩
        rw [hN2, ← hab] at he
        rcases he with rfl | rfl
        · rfl
        · exact absurd hez hb
      · rintro rfl
        exact ⟨a.prop, ha⟩
    rw [this, finsum_mem_singleton]
  have hℓ32 : ℓ e₃.val = ℓ e₂.val := label_eq_of_ndDegree_eq_two h hg ℓ hℓ hnd e₃.prop e₂.prop
  -- exactly one of `φ(e₂)`, `φ(e₃)` is on the side of `x`
  have hone : (M₀.toDTMorphism.edgeMap e₂ ∈ N.side f x ∧ M₀.toDTMorphism.edgeMap e₃ ∉ N.side f x) ∨
      (M₀.toDTMorphism.edgeMap e₃ ∈ N.side f x ∧ M₀.toDTMorphism.edgeMap e₂ ∉ N.side f x) := by
    rw [hW] at hx1
    by_cases h2 : M₀.toDTMorphism.edgeMap e₂ ∈ N.side f x <;>
      by_cases h3 : M₀.toDTMorphism.edgeMap e₃ ∈ N.side f x
    · exfalso
      have : N.side f x ∩ {M₀.toDTMorphism.edgeMap e₂, M₀.toDTMorphism.edgeMap e₃} =
          {M₀.toDTMorphism.edgeMap e₂, M₀.toDTMorphism.edgeMap e₃} :=
        Set.inter_eq_right.mpr (by rintro _ (rfl | rfl); exacts [h2, h3])
      rw [this, Set.ncard_pair hφ] at hx1
      omega
    · exact .inl ⟨h2, h3⟩
    · exact .inr ⟨h3, h2⟩
    · exfalso
      have : N.side f x ∩ {M₀.toDTMorphism.edgeMap e₂, M₀.toDTMorphism.edgeMap e₃} = ∅ :=
        Set.eq_empty_of_forall_notMem fun s ⟨hs, hs'⟩ ↦ by
          rcases hs' with rfl | rfl
          exacts [h2 hs, h3 hs]
      rw [this, Set.ncard_empty] at hx1
      omega
  have hk2 : (0 : ℝ) < M₀.edgeIndex e₂.val := by exact_mod_cast M₀.edgeIndex_pos _
  have hk3 : (M₀.edgeIndex e₃.val : ℝ) = M₀.edgeIndex e₂.val + 2 := by exact_mod_cast hk
  -- `c(ℓ₂)/k₂ = c(ℓ₂)/(k₂ + 2)`, so `c(ℓ₂) = 0`
  have hc0 : c (ℓ e₂.val) = 0 := by
    have hpair : ({e₃.val, e₂.val} : Set E(M₀.graph)) = {e₂.val, e₃.val} := Set.pair_comm _ _
    have heq : c (ℓ e₂.val) / M₀.edgeIndex e₂.val = c (ℓ e₃.val) / M₀.edgeIndex e₃.val := by
      rcases hone with ⟨h2, h3⟩ | ⟨h3, h2⟩
      · rw [← hsep x e₂ e₃ rfl he23 h2 h3, ← hsep y' e₃ e₂ hpair he23.symm
          ((hside _ e₃.prop).mpr h3) (fun h' ↦ (hside _ e₂.prop).mp h' h2)]
        linarith
      · rw [← hsep y' e₂ e₃ rfl he23 ((hside _ e₂.prop).mpr h2)
          (fun h' ↦ (hside _ e₃.prop).mp h' h3), ← hsep x e₃ e₂ hpair he23.symm h3 h2]
        linarith
    rw [hℓ32, hk3] at heq
    field_simp at heq
    linarith
  rw [hdx, LocalPicture.contribution_eq_edgeData, (hpic x hxy'.inc_left).2]
  simp only [Multiset.map_singleton, Multiset.sum_singleton, hc0, zero_div, zero_sub,
    neg_eq_zero]
  rcases hone with ⟨h2, h3⟩ | ⟨h3, h2⟩
  · rw [hsep x e₂ e₃ rfl he23 h2 h3, hc0, zero_div]
  · rw [hsep x e₃ e₂ (Set.pair_comm _ _) he23.symm h3 h2, hℓ32, hc0, zero_div]

/-- DV19, §6.7, Case {w2-r1} (L4085). For a vertex `A₀` above `w₀` with `r₀(A₀) = 1` and
`nd(A₀) = 3`, label `Neigh_nd(A₀) = {e₁, e₂, e₃}` with `e₁`, `e₂` above one edge and `e₃` above
the other. Then `k₁ + k₂ = |A₀| = k₃`. -/
theorem R1.nd3_sizes (h : M₀.IsLimit M) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus) (A₀ : V(M₀.graph))
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃) :
    M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val = M₀.vertexIndex A₀ ∧
      M₀.vertexIndex A₀ = M₀.edgeIndex e₃.val := by
  classical
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hreq := DTMorphism.DanglingNoGlue.r_eq M₀.toDTMorphism hdngM₀ A₀
  set φ := M₀.toDTMorphism
  -- indices of edges at `A₀` above one edge of `T₀` add up to at most `|A₀|`
  have hsum : ∀ S : Finset E(M₀.graph), (∀ e ∈ S, e ∈ M₀.graph.ndEdges A₀.val) →
      ∀ s, (∀ e ∈ S, φ.edgeMap e = s) → S.Nonempty →
      ∑ e ∈ S, φ.edgeIndex e ≤ φ.vertexIndex A₀ := by
    rintro S hS s hs ⟨e₀, he₀⟩
    have hts : (T.contract {t.val}).Inc s.val (φ.vertexMap A₀).val := by
      rw [← hs e₀ he₀]; exact φ.map_inc (hS e₀ he₀).1
    exact φ.sum_edgeIndex_le_vertexIndex hts S fun e he ↦ ⟨(hS e he).1, hs e he⟩
  have hk : ∀ e : E(M₀.graph), (φ.edgeIndex e : ℤ) = M₀.edgeIndex e := fun _ ↦ rfl
  have hA : (φ.vertexIndex A₀ : ℤ) = M₀.vertexIndex A₀ := rfl
  have hone : ∀ e : M₀.graph.ndEdges A₀.val, φ.edgeIndex e.val ≤ φ.vertexIndex A₀ := fun e ↦ by
    have := hsum {e.val} (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact e.prop)
      (φ.edgeMap e) (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]) ⟨e, Finset.mem_singleton_self _⟩
    rwa [Finset.sum_singleton] at this
  have htwo : ∀ a b : M₀.graph.ndEdges A₀.val, a.val ≠ b.val → φ.edgeMap a = φ.edgeMap b →
      φ.edgeIndex a.val + φ.edgeIndex b.val ≤ φ.vertexIndex A₀ := fun a b hab hφab ↦ by
    have := hsum {a.val, b.val}
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact a.prop
        · rw [Finset.mem_singleton.mp hx]; exact b.prop)
      (φ.edgeMap b)
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hφab
        · rw [Finset.mem_singleton.mp hx])
      ⟨a.val, Finset.mem_insert_self _ _⟩
    rwa [Finset.sum_pair hab] at this
  -- Lemma 54: `1 = r₀(A₀) = 1 + 2|A₀| - k₁ - k₂ - k₃`, with `k₁ + k₂ ≤ |A₀|` and `k₃ ≤ |A₀|`.
  obtain ⟨h12, h13, h23⟩ := he
  have h12' : e₁.val ≠ e₂.val := fun h' ↦ h12 (Subtype.ext h')
  have h13' : e₁.val ≠ e₃.val := fun h' ↦ h13 (Subtype.ext h')
  have h23' : e₂.val ≠ e₃.val := fun h' ↦ h23 (Subtype.ext h')
  have hN3 : M₀.graph.ndEdges A₀.val = {e₁.val, e₂.val, e₃.val} := by
    refine (Set.eq_of_subset_of_ncard_le (by
      rintro _ (rfl | rfl | rfl)
      exacts [e₁.prop, e₂.prop, e₃.prop]) ?_ (Set.toFinite _)).symm
    rw [Set.ncard_eq_three.mpr ⟨_, _, _, h12', h13', h23', rfl⟩, ← ndDegree_eq_ncard_ndEdges, hnd]
  have hanot : e₁.val ∉ ({e₂.val, e₃.val} : Set E(M₀.graph)) := by
    rintro (h' | h')
    exacts [h12' h', h13' h']
  rw [hN3, finsum_mem_insert _ hanot (Set.toFinite _), finsum_mem_pair h23', hr, hnd] at hreq
  have hp := htwo e₁ e₂ h12' hφ.1
  have hq := hone e₃
  have := hk e₁.val
  have := hk e₂.val
  have := hk e₃.val
  push_cast at hreq
  omega

/-- DV19, §6.7, Case {w2-r1-nd2} (L4159). For a vertex `A₀` above `w₀` with `r₀(A₀) = 1` and
`Neigh_nd(A₀) = {e₂, e₃}`, `|e₂| ≤ |e₃|`: `e₂`, `e₃` lie above different edges and
`|A₀| = k₃ = k₂ + 1`. -/
theorem R1.nd2_sizes (h : M₀.IsLimit M) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus) (A₀ : V(M₀.graph))
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 2)
    (e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃)
    (hle : M₀.edgeIndex e₂.val ≤ M₀.edgeIndex e₃.val) :
    M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.vertexIndex A₀ = M₀.edgeIndex e₃.val ∧ M₀.edgeIndex e₃.val = M₀.edgeIndex e₂.val + 1 := by
  classical
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hreq := DTMorphism.DanglingNoGlue.r_eq M₀.toDTMorphism hdngM₀ A₀
  set φ := M₀.toDTMorphism
  -- indices of edges at `A₀` above one edge of `T₀` add up to at most `|A₀|`
  have hsum : ∀ S : Finset E(M₀.graph), (∀ e ∈ S, e ∈ M₀.graph.ndEdges A₀.val) →
      ∀ s, (∀ e ∈ S, φ.edgeMap e = s) → S.Nonempty →
      ∑ e ∈ S, φ.edgeIndex e ≤ φ.vertexIndex A₀ := by
    rintro S hS s hs ⟨e₀, he₀⟩
    have hts : (T.contract {t.val}).Inc s.val (φ.vertexMap A₀).val := by
      rw [← hs e₀ he₀]; exact φ.map_inc (hS e₀ he₀).1
    exact φ.sum_edgeIndex_le_vertexIndex hts S fun e he ↦ ⟨(hS e he).1, hs e he⟩
  have hk : ∀ e : E(M₀.graph), (φ.edgeIndex e : ℤ) = M₀.edgeIndex e := fun _ ↦ rfl
  have hA : (φ.vertexIndex A₀ : ℤ) = M₀.vertexIndex A₀ := rfl
  have hone : ∀ e : M₀.graph.ndEdges A₀.val, φ.edgeIndex e.val ≤ φ.vertexIndex A₀ := fun e ↦ by
    have := hsum {e.val} (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact e.prop)
      (φ.edgeMap e) (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]) ⟨e, Finset.mem_singleton_self _⟩
    rwa [Finset.sum_singleton] at this
  have htwo : ∀ a b : M₀.graph.ndEdges A₀.val, a.val ≠ b.val → φ.edgeMap a = φ.edgeMap b →
      φ.edgeIndex a.val + φ.edgeIndex b.val ≤ φ.vertexIndex A₀ := fun a b hab hφab ↦ by
    have := hsum {a.val, b.val}
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact a.prop
        · rw [Finset.mem_singleton.mp hx]; exact b.prop)
      (φ.edgeMap b)
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hφab
        · rw [Finset.mem_singleton.mp hx])
      ⟨a.val, Finset.mem_insert_self _ _⟩
    rwa [Finset.sum_pair hab] at this
  -- Lemma 54: `1 = r₀(A₀) = 2|A₀| - k₂ - k₃`. Above one edge, `k₂ + k₃ ≤ |A₀|` forces `|A₀| = 1`
  -- and `k₂ + k₃ = 1`, impossible; above two edges, `k₂, k₃ ≤ |A₀|`.
  have he' : e₂.val ≠ e₃.val := fun h' ↦ he (Subtype.ext h')
  have hN2 : M₀.graph.ndEdges A₀.val = {e₂.val, e₃.val} := by
    refine (Set.eq_of_subset_of_ncard_le (by rintro _ (rfl | rfl); exacts [e₂.prop, e₃.prop])
      ?_ (Set.toFinite _)).symm
    rw [Set.ncard_pair he', ← ndDegree_eq_ncard_ndEdges, hnd]
  rw [hN2, finsum_mem_pair he', hr, hnd] at hreq
  have h2 := hone e₂
  have h3 := hone e₃
  have := hk e₂.val
  have := hk e₃.val
  have := φ.edgeIndex_pos e₂.val
  have := φ.edgeIndex_pos e₃.val
  push_cast at hreq
  have hne : φ.edgeMap e₂ ≠ φ.edgeMap e₃ := fun h' ↦ by
    have := htwo e₂ e₃ he' h'
    omega
  refine ⟨hne, ?_, ?_⟩ <;> omega

/-- DV19, §6.7, Case {w2-r1-nd3} (C, Figure 37). At the end `x` of the contracted edge, the
member's tree is `T_∅` (`x` gets none or both of the edges at `w₀`) or `T₂` (one), and its
picture at the `r₀ = 1` vertex `A₀` is one of the listed ones: on `T₂`, `Ã` above the end of
`e₁`, `e₂` gives `{(k₃, ℓ₃)}`, and `Ã` above the end of `e₃` gives `{(k₁, ℓ₁), (k₂, ℓ₂)}`. The
paper does not exclude `T_∅` explicitly. -/
theorem R1.Nd3.picture_mem (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧ P.edgeData = {(M₀.edgeIndex e₃.val, ℓ e₃.val)})
      ∨ ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
        P.edgeData = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)}) := by
  exact R1.Nd3.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N hN f hf x hx hP

/-- DV19, §6.7, Case {w2-r1-nd3} (L4155 / L4226). Over the two members, with different pictures
at `A₀`, the contributions of `A₀` add up to `σ₀(J_{A₀}, 2) + σ₀(J_{A₀}, 3)`, the sum over
`Neigh_nd(A₀)`. -/
theorem R1.Nd3.sum_contribution (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (N : Fin 2 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (P : Fin 2 → LocalPicture M₀ A₀ m) (hP : ∀ q, (N q).HasPictureVia (f q) A₀ (P q))
    (hne : (P 0).edgeData ≠ (P 1).edgeData) (c : Fin m → ℝ) :
    ∑ q, (P q).contribution c = ∑ᶠ e ∈ M₀.graph.ndEdges A₀.val, c (ℓ e) / M₀.edgeIndex e := by
  -- By {w2-r1-nd3} C each picture is `{(k₃, ℓ₃)}` or `{(k₁, ℓ₁), (k₂, ℓ₂)}`; they differ, so the
  -- two contributions add up to the sum over `Neigh_nd(A₀) = {e₁, e₂, e₃}`.
  classical
  have hpic : ∀ q, (P q).edgeData = {(M₀.edgeIndex e₃.val, ℓ e₃.val)} ∨
      (P q).edgeData = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)} :=
    fun q ↦ by
      obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (N q).edge.prop
      exact (R1.Nd3.picture_mem h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ (N q) (hN q)
        (f q) (hf q) ⟨a, hab.left_mem⟩ hab.inc_left (hP q)).imp (·.2) (·.2)
  obtain ⟨h12, h13, h23⟩ := he
  have h12' : e₁.val ≠ e₂.val := fun h' ↦ h12 (Subtype.ext h')
  have h13' : e₁.val ≠ e₃.val := fun h' ↦ h13 (Subtype.ext h')
  have h23' : e₂.val ≠ e₃.val := fun h' ↦ h23 (Subtype.ext h')
  have hN3 : M₀.graph.ndEdges A₀.val = {e₁.val, e₂.val, e₃.val} := by
    refine (Set.eq_of_subset_of_ncard_le (by
      rintro _ (rfl | rfl | rfl)
      exacts [e₁.prop, e₂.prop, e₃.prop]) ?_ (Set.toFinite _)).symm
    rw [Set.ncard_eq_three.mpr ⟨_, _, _, h12', h13', h23', rfl⟩, ← ndDegree_eq_ncard_ndEdges, hnd]
  have hanot : e₁.val ∉ ({e₂.val, e₃.val} : Set E(M₀.graph)) := by
    rintro (h' | h')
    exacts [h12' h', h13' h']
  rw [hN3, finsum_mem_insert _ hanot (Set.toFinite _), finsum_mem_pair h23', Fin.sum_univ_two,
    LocalPicture.contribution_eq_edgeData, LocalPicture.contribution_eq_edgeData]
  rcases hpic 0 with h0 | h0 <;> rcases hpic 1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · rw [h0, h1]
    simp only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.sum_cons]
    ring
  · rw [h0, h1]
    simp only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.sum_cons]
    ring
  · exact absurd (h0.trans h1.symm) hne

/-- DV19, §6.7, Case {w2-r1-nd2} (C, Figure 38). At the end `x` of the contracted edge, the member's
tree is `T_∅` (`x` gets none or both of the edges at `w₀`) or `T₂` (one), and its picture at the `r₀
= 1` vertex `A₀` is one of the listed ones: on `T₂`, `{(k₂ + 1, ℓ₂)}` or `{(k₂, ℓ₂)}`. -/
theorem R1.Nd2.picture_mem (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 2)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ : M₀.graph.ndEdges A₀.val)
    (hφ : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hk : M₀.edgeIndex e₃.val = M₀.edgeIndex e₂.val + 1)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧ P.edgeData = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)})
      ∨ ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
        P.edgeData = {(M₀.edgeIndex e₂.val, ℓ e₂.val)}) := by
  exact R1.Nd2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ hφ hk N hN f hf x hx hP

/-- DV19, §6.7, Case {w2-r1-nd2} (L4155 / L4226). Over the two members, with different pictures
at `A₀`, the contributions of `A₀` add up to `σ₀(J_{A₀}, 2) + σ₀(J_{A₀}, 3)`, the sum over
`Neigh_nd(A₀)`. -/
theorem R1.Nd2.sum_contribution (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 2)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ : M₀.graph.ndEdges A₀.val)
    (hφ : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hk : M₀.edgeIndex e₃.val = M₀.edgeIndex e₂.val + 1)
    (N : Fin 2 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (P : Fin 2 → LocalPicture M₀ A₀ m) (hP : ∀ q, (N q).HasPictureVia (f q) A₀ (P q))
    (hne : (P 0).edgeData ≠ (P 1).edgeData) (c : Fin m → ℝ) :
    ∑ q, (P q).contribution c = ∑ᶠ e ∈ M₀.graph.ndEdges A₀.val, c (ℓ e) / M₀.edgeIndex e := by
  -- By {w2-r1-nd2} C each picture is `{(k₂ + 1, ℓ₂)}` or `{(k₂, ℓ₂)}`; they differ, so the two
  -- contributions are `c(ℓ₂)/(k₂ + 1) + c(ℓ₂)/k₂`, the sum over `{e₂, e₃}` (`k₃ = k₂ + 1`, and
  -- `ℓ₃ = ℓ₂`: `A₀` is divalent in the core).
  classical
  have hpic : ∀ q, (P q).edgeData = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)} ∨
      (P q).edgeData = {(M₀.edgeIndex e₂.val, ℓ e₂.val)} := fun q ↦ by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (N q).edge.prop
    exact (R1.Nd2.picture_mem h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ hφ hk (N q) (hN q) (f q)
      (hf q) ⟨a, hab.left_mem⟩ hab.inc_left (hP q)).imp (·.2) (·.2)
  have he23 : e₂.val ≠ e₃.val := fun h' ↦ hφ (congrArg M₀.toDTMorphism.edgeMap h')
  have hN2 : M₀.graph.ndEdges A₀.val = {e₂.val, e₃.val} := by
    refine (Set.eq_of_subset_of_ncard_le (by rintro _ (rfl | rfl); exacts [e₂.prop, e₃.prop])
      ?_ (Set.toFinite _)).symm
    rw [Set.ncard_pair he23, ← ndDegree_eq_ncard_ndEdges, hnd]
  have hℓ32 : ℓ e₃.val = ℓ e₂.val :=
    label_eq_of_ndDegree_eq_two h hg ℓ hℓ hnd e₃.prop e₂.prop
  rw [hN2, finsum_mem_pair he23, hℓ32, hk, Fin.sum_univ_two,
    LocalPicture.contribution_eq_edgeData, LocalPicture.contribution_eq_edgeData]
  rcases hpic 0 with h0 | h0 <;> rcases hpic 1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · rw [h0, h1]
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
    push_cast
    ring
  · rw [h0, h1]
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
  · exact absurd (h0.trans h1.symm) hne

/-- DV19, §6.7, Case {w2-r1}: `ch w₀ = 2`, so besides the two vertices `A₀ ≠ B₀` above `w₀`
with `r₀ = 1`, every vertex above `w₀` has `r₀ = 0`. -/
theorem r_eq_zero_of_ne_of_ne (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {A₀ B₀ C₀ : V(M₀.graph)} (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hB₀ : M₀.toDTMorphism.vertexMap B₀ = contractVertex {t.val} u)
    (hC₀ : M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u) (hAB : A₀ ≠ B₀)
    (hCA : C₀ ≠ A₀) (hCB : C₀ ≠ B₀) (hrA : M₀.toDTMorphism.r A₀ = 1)
    (hrB : M₀.toDTMorphism.r B₀ = 1) : M₀.toDTMorphism.r C₀ = 0 := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have := Fintype.ofFinite V(M₀.graph)
  have hC := h.change_add_degree huv hg hM.isChangeMinimal
  rw [hw] at hC
  have hch : M₀.toDTMorphism.change (contractVertex {t.val} u) = 2 := by
    push_cast at hC
    omega
  set φ := M₀.toDTMorphism
  have hle : φ.r A₀ + φ.r B₀ + φ.r C₀ ≤ φ.change (φ.vertexMap A₀) := by
    rw [DTMorphism.change, finsum_cond_eq_sum_of_cond_iff _
      (t := Finset.univ.filter fun C ↦ φ.vertexMap C = φ.vertexMap A₀) fun _ ↦ by
        rw [Finset.mem_filter]
        exact ⟨fun h' ↦ ⟨Finset.mem_univ _, h'⟩, fun h' ↦ h'.2⟩]
    have hs : ({A₀, B₀, C₀} : Finset V(M₀.graph)) ⊆
        Finset.univ.filter fun C ↦ φ.vertexMap C = φ.vertexMap A₀ := fun C hC ↦ by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · rfl
      · rw [hB₀, hA₀]
      · rw [hC₀, hA₀]
    have hA : A₀ ∉ ({B₀, C₀} : Finset V(M₀.graph)) := by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact fun h' ↦ h'.elim hAB fun h'' ↦ hCA h''.symm
    calc φ.r A₀ + φ.r B₀ + φ.r C₀ = ∑ C ∈ ({A₀, B₀, C₀} : Finset V(M₀.graph)), φ.r C := by
          rw [Finset.sum_insert hA, Finset.sum_pair hCB.symm]
          ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun C _ _ ↦ φ.r_nonneg C
  rw [hA₀, hch, hrA, hrB] at hle
  have := φ.r_nonneg C₀
  omega

/-- DV19, §6.7, Case {w2-r1-nd3} (L4085): at a vertex `A₀` above `w₀` with `r₀(A₀) = 1` and three
non-dangling edges, two of them lie above one edge of `T₀` and the third above the other. By
Lemma 54 `k₁ + k₂ + k₃ = 2|A₀|`, while edges above one edge of `T₀` add up to at most `|A₀|`; and
`w₀` has only two edges. -/
theorem R1.exists_nd3_edges (h : M₀.IsLimit M) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (A₀ : V(M₀.graph))
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3) :
    ∃ e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val, (e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃) ∧
      (M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
        M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃) := by
  classical
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  set φ := M₀.toDTMorphism
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Set.ncard_eq_three.mp
    (show (M₀.graph.ndEdges A₀.val).ncard = 3 by rw [← ndDegree_eq_ncard_ndEdges, hnd])
  have hreq := DTMorphism.r_eq_of_ndEdges_eq_triple φ hdngM₀ hxy hxz hyz hxyz
  rw [hr] at hreq
  have hxm : x ∈ M₀.graph.ndEdges A₀.val := by rw [hxyz]; exact Set.mem_insert _ _
  have hym : y ∈ M₀.graph.ndEdges A₀.val := by
    rw [hxyz]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hzm : z ∈ M₀.graph.ndEdges A₀.val := by
    rw [hxyz]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have hmem : ∀ e ∈ M₀.graph.ndEdges A₀.val, φ.edgeMap e ∈ W4.edgesAt t u := fun e he ↦ by
    have := φ.map_inc he.1
    rw [hA₀] at this
    exact this
  -- not all three above one edge of `T₀`
  have hnot3 : ¬ (φ.edgeMap x = φ.edgeMap y ∧ φ.edgeMap y = φ.edgeMap z) := by
    rintro ⟨h1, h2⟩
    have hts := φ.map_inc hzm.1
    have := φ.sum_edgeIndex_le_vertexIndex hts {x, y, z} (by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      exacts [⟨hxm.1, h1.trans h2⟩, ⟨hym.1, h2⟩, ⟨hzm.1, rfl⟩])
    rw [Finset.sum_insert (by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact fun h' ↦ h'.elim hxy hxz), Finset.sum_pair hyz] at this
    have hpos := M₀.vertexIndex_pos A₀
    have hA : (φ.vertexIndex A₀ : ℤ) = M₀.vertexIndex A₀ := rfl
    have hkx : (φ.edgeIndex x : ℤ) = M₀.edgeIndex x := rfl
    have hky : (φ.edgeIndex y : ℤ) = M₀.edgeIndex y := rfl
    have hkz : (φ.edgeIndex z : ℤ) = M₀.edgeIndex z := rfl
    have hle : M₀.edgeIndex x + (M₀.edgeIndex y + M₀.edgeIndex z) ≤ M₀.vertexIndex A₀ := this
    omega
  -- `w₀` has two edges
  have hnotdist : ¬ (φ.edgeMap x ≠ φ.edgeMap y ∧ φ.edgeMap x ≠ φ.edgeMap z ∧
      φ.edgeMap y ≠ φ.edgeMap z) := by
    rintro ⟨h1, h2, h3⟩
    have hsub : ({φ.edgeMap x, φ.edgeMap y, φ.edgeMap z} : Set _) ⊆ W4.edgesAt t u := by
      rintro _ (rfl | rfl | rfl)
      exacts [hmem _ hxm, hmem _ hym, hmem _ hzm]
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_eq_three.mpr ⟨_, _, _, h1, h2, h3, rfl⟩, W3.ncard_edgesAt, hw] at this
    omega
  have hne : ∀ {a b : E(M₀.graph)} {ha : a ∈ M₀.graph.ndEdges A₀.val}
      {hb : b ∈ M₀.graph.ndEdges A₀.val}, a ≠ b →
      (⟨a, ha⟩ : M₀.graph.ndEdges A₀.val) ≠ ⟨b, hb⟩ := fun hab h' ↦ hab (congrArg Subtype.val h')
  by_cases h1 : φ.edgeMap x = φ.edgeMap y
  · exact ⟨⟨x, hxm⟩, ⟨y, hym⟩, ⟨z, hzm⟩, ⟨hne hxy, hne hxz, hne hyz⟩, h1,
      fun h2 ↦ hnot3 ⟨h1, h2⟩⟩
  · by_cases h2 : φ.edgeMap x = φ.edgeMap z
    · exact ⟨⟨x, hxm⟩, ⟨z, hzm⟩, ⟨y, hym⟩, ⟨hne hxz, hne hxy, hne hyz.symm⟩, h2,
        fun h3 ↦ h1 (h2.trans h3)⟩
    · have h3 : φ.edgeMap y = φ.edgeMap z := by
        by_contra h3
        exact hnotdist ⟨h1, h2, h3⟩
      exact ⟨⟨y, hym⟩, ⟨z, hzm⟩, ⟨x, hxm⟩, ⟨hne hyz, hne hxy.symm, hne hxz.symm⟩, h3,
        fun h4 ↦ h2 h4.symm⟩

/-- DV19, §6.7, Case {w2-r1}: a vertex `A₀` above `w₀` with `r₀(A₀) = 1` is in Case {w2-r1-nd3}
(three non-dangling edges, two above one edge of `T₀`) or Case {w2-r1-nd2} (two, above different
edges, with `k₃ = k₂ + 1`). -/
theorem R1.exists_edges (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (A₀ : V(M₀.graph))
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) :
    (M₀.graph.ndDegree A₀.val = 3 ∧ ∃ e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val,
      (e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃) ∧
      (M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
        M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)) ∨
    (M₀.graph.ndDegree A₀.val = 2 ∧ ∃ e₂ e₃ : M₀.graph.ndEdges A₀.val,
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
        M₀.edgeIndex e₃.val = M₀.edgeIndex e₂.val + 1) := by
  have hd := not_isDanglingVertex_of_r_ne_zero h huv hM hg hA₀ (by rw [hr]; norm_num)
  have h1 := h.ndDegree_mem hM hg hH A₀
  have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph A₀.prop hd
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
  rcases h1 with h1 | h1 | h1
  · omega
  · right
    refine ⟨h1, ?_⟩
    obtain ⟨x, y, hxy, hxy'⟩ := Set.ncard_eq_two.mp
      (show (M₀.graph.ndEdges A₀.val).ncard = 2 by rw [← ndDegree_eq_ncard_ndEdges, h1])
    have hx : x ∈ M₀.graph.ndEdges A₀.val := by rw [hxy']; exact Set.mem_insert _ _
    have hy : y ∈ M₀.graph.ndEdges A₀.val := by rw [hxy']; exact Set.mem_insert_of_mem _ rfl
    rcases le_total (M₀.edgeIndex x) (M₀.edgeIndex y) with hle | hle
    · obtain ⟨hφ, -, hk⟩ := R1.nd2_sizes h hM hg A₀ hr h1 ⟨x, hx⟩ ⟨y, hy⟩
        (fun h' ↦ hxy (congrArg Subtype.val h')) hle
      exact ⟨_, _, hφ, hk⟩
    · obtain ⟨hφ, -, hk⟩ := R1.nd2_sizes h hM hg A₀ hr h1 ⟨y, hy⟩ ⟨x, hx⟩
        (fun h' ↦ hxy (congrArg Subtype.val h').symm) hle
      exact ⟨_, _, hφ, hk⟩
  · exact .inl ⟨h1, R1.exists_nd3_edges h hM hg hw A₀ hA₀ hr h1⟩

/-- DV19, §6.7, Case {w2-r1}: a member of `P*(M₀)` with a picture above a vertex `A₀` with
`r₀(A₀) = 1` is on `T₂`: each end of its contracted edge gets exactly one of the two edges at
`w₀`. This is the first conjunct of the C rows {w2-r1-nd3} and {w2-r1-nd2}. -/
theorem R1.ncard_side_eq_one (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) : (N.side f x ∩ W4.edgesAt t u).ncard = 1 := by
  rcases R1.exists_edges h huv hM hg hH hw A₀ hA₀ hr with
    ⟨hnd, e₁, e₂, e₃, he, hφ⟩ | ⟨hnd, e₂, e₃, hφ, hk⟩
  · exact (R1.Nd3.picture_mem h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N hN f hf x hx
      hP).elim (·.1) (·.1)
  · exact (R1.Nd2.picture_mem h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ hφ hk N hN f hf x hx
      hP).elim (·.1) (·.1)

/-- DV19, §6.7, Case {w2-r1} ("this holds for `A₀` and `B₀`", L4230): two members of `P*(M₀)`
with different pictures above a vertex `A₀` with `r₀(A₀) = 1` contribute
`σ₀(J_{A₀}, 2) + σ₀(J_{A₀}, 3)` together, whichever of {w2-r1-nd3}, {w2-r1-nd2} holds. -/
theorem R1.sum_contribution (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (N : Fin 2 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (P : Fin 2 → LocalPicture M₀ A₀ m) (hP : ∀ q, (N q).HasPictureVia (f q) A₀ (P q))
    (hne : (P 0).edgeData ≠ (P 1).edgeData) (c : Fin m → ℝ) :
    ∑ q, (P q).contribution c = ∑ᶠ e ∈ M₀.graph.ndEdges A₀.val, c (ℓ e) / M₀.edgeIndex e := by
  rcases R1.exists_edges h huv hM hg hH hw A₀ hA₀ hr with
    ⟨hnd, e₁, e₂, e₃, he, hφ⟩ | ⟨hnd, e₂, e₃, hφ, hk⟩
  · exact R1.Nd3.sum_contribution h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N hN f hf P hP
      hne c
  · exact R1.Nd2.sum_contribution h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ hφ hk N hN f hf P hP
      hne c

/-- DV19, §6.7, Case {w2-r1}, the term `s` (L4232): on `T₂`, where each end `x`, `y` of the
contracted edge gets one edge at `w₀`, an `r₀ = 0` vertex contributes the same at both ends
(`contribution_r0`), so twice its contribution is the sum over all its non-dangling edges. -/
theorem two_mul_contribution_r0 (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 0) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hx1 : (N.side f x ∩ W4.edgesAt t u).ncard ≤ 1)
    (hy1 : (N.side f y ∩ W4.edgesAt t u).ncard ≤ 1)
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) (c : Fin m → ℝ) :
    2 * P.contribution c = ∑ᶠ e ∈ M₀.graph.ndEdges A₀.val, c (ℓ e) / M₀.edgeIndex e := by
  have hside : ∀ e ∈ M₀.graph.ndEdges A₀.val, (M₀.toDTMorphism.edgeMap e ∈ N.side f y ↔
      M₀.toDTMorphism.edgeMap e ∉ N.side f x) := fun e he ↦ by
    have hs := M₀.toDTMorphism.map_inc he.1
    rw [hA₀] at hs
    exact CompatibleMember.mem_side_iff_not_mem_side h huv hg hM.isChangeMinimal N hN.1.2.2.1 f
      hxy hs
  have hsplit : {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x} ∪
      {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f y} =
      M₀.graph.ndEdges A₀.val := by
    ext e
    refine ⟨fun he ↦ he.elim (·.1) (·.1), fun he ↦ ?_⟩
    by_cases hex : M₀.toDTMorphism.edgeMap e ∈ N.side f x
    · exact .inl ⟨he, hex⟩
    · exact .inr ⟨he, (hside e he).mpr hex⟩
  have hdisj : Disjoint
      {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f x}
      {e ∈ M₀.graph.ndEdges A₀.val | M₀.toDTMorphism.edgeMap e ∈ N.side f y} :=
    Set.disjoint_left.mpr fun e hx hy ↦ (hside e hy.1).mp hy.2 hx.2
  rw [two_mul]
  nth_rewrite 1 [contribution_r0 h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ N hN f hf x hxy.inc_left hx1 hP c]
  rw [contribution_r0 h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ N hN f hf y hxy.inc_right hy1 hP c,
    ← finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _), hsplit]

/-- DV19, §6.7, Case {w2-r1}, Eq. (10) (L4230–4237). Let `A₀ ≠ B₀` be the two vertices above
`w₀` with `r₀ = 1` (`ch w₀ = 2`). For two members whose pictures at `A₀` differ and whose pictures
at `B₀` differ, `det A^(1) + det A^(2) = 0`. The analysis of `B₀` is "entirely analogous" to that
of `A₀`. -/
theorem R1.balance (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {L : M.Labelling m m} (A₀ B₀ : V(M₀.graph))
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hB₀ : M₀.toDTMorphism.vertexMap B₀ = contractVertex {t.val} u) (hAB : A₀ ≠ B₀)
    (hrA : M₀.toDTMorphism.r A₀ = 1) (hrB : M₀.toDTMorphism.r B₀ = 1)
    (N : Fin 2 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (P : Fin 2 → LocalPicture M₀ A₀ m) (hP : ∀ q, (N q).HasPictureVia (f q) A₀ (P q))
    (Q : Fin 2 → LocalPicture M₀ B₀ m) (hQ : ∀ q, (N q).HasPictureVia (f q) B₀ (Q q))
    (hPne : (P 0).edgeData ≠ (P 1).edgeData) (hQne : (Q 0).edgeData ≠ (Q 1).edgeData) :
    ∑ q, (N q).labelling.matrix.det = 0 := by
  -- The paper's Eq. (10): `det A^(q) = ∑_{C₀} σ^(q)(J_{C₀}, 1)` (Lemma 84). Above `A₀` and `B₀` the
  -- two members give `σ₀(J_{A₀}, 2) + σ₀(J_{A₀}, 3)` (resp. `B₀`); both members are on `T₂`, so
  -- each `r₀ = 0` vertex `C₀` contributes half its `σ₀(J_{C₀}, 2) + σ₀(J_{C₀}, 3)` per member (the
  -- term `s`); vertices not above `w₀`, or dangling, give `0`. The total is `σ₀(2) + σ₀(3) = 0`.
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have := Fintype.ofFinite V(M₀.graph)
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hgM : 2 ≤ M.graph.genus := IsFD.two_le_genus hM
  set c := L.matrix.adjugate (L.tree t) with hc
  -- the labels `ℓ e₀` of the edges of `H(M)` through the edges of `G₀`
  set ℓ : E(M₀.graph) → Fin m := fun e₀ ↦
    if hx : ∃ hh : E(combinatorialType M.graph), h.edgeOver e₀.val ∈ hh.val then
      L.source hx.choose else L.tree t with hℓdef
  have hℓ' : ∀ e : E(M₀.graph), ¬ M₀.graph.IsDanglingEdge e.val →
      ∃ hh : E(combinatorialType M.graph), h.edgeOver e.val ∈ hh.val ∧ L.source hh = ℓ e := by
    intro e he
    have hx : ∃ hh : E(combinatorialType M.graph), h.edgeOver e.val ∈ hh.val := by
      have hd : ¬ M.graph.IsDanglingEdge (h.edgeOver e.val) :=
        fun hd ↦ he ((h.isDanglingEdge_edgeOver_iff hg _).mp hd)
      have hmE : h.edgeOver e.val ∈ E(M.graph.deleteDangling) := by
        rw [edgeSet_deleteDangling]; exact ⟨M.mem_edgeSet_graph' _, hd⟩
      exact ⟨⟨_, chain_mem_edgeSet_combinatorialType M.connected_graph hgM hmE⟩,
        mem_chain_self hmE⟩
    refine ⟨hx.choose, hx.choose_spec, ?_⟩
    simp only [hℓdef, hx, ↓reduceDIte]
  have hℓA : ∀ A₀ : V(M₀.graph), ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ hh : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          hh.val ∧ L.source hh = ℓ e := by
    intro A₀ e he j hj
    obtain ⟨hh, hmem, hl⟩ := hℓ' e he.2
    refine ⟨hh, ?_, hl⟩
    have : h.edgeOver e.val = ⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ := by
      obtain ⟨⟨s', q⟩, hs'⟩ := e
      dsimp only at hj ⊢
      subst hj
      rfl
    rw [← this]
    exact hmem
  -- the member side: `det A^(q) = ∑_{C₀} σ^(q)(J_{f(C₀)}, 1)`
  have hgN : ∀ q, (N q).limit.graph.genus = (N q).datum.graph.genus :=
    fun q ↦ (N q).genus_limit hM hg (hN q) (f q)
  have hdet : ∀ q, (N q).labelling.matrix.det = ∑ᶠ C₀ : V(M₀.graph),
      (N q).labelling.sigma c ((N q).edgesAboveInto ((f q).toGraphIso.vertexEquiv C₀)) := by
    intro q
    rw [(N q).det_eq_sigma hg (hgN q), (N q).sigma_eq_finsum_edgesAboveInto]
    exact (finsum_comp_equiv (f q).toGraphIso.vertexEquiv).symm
  have hlink : ∀ q, ∃ x y : V((N q).tree), (N q).tree.IsLink (N q).edge.val x.val y.val := by
    intro q
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (N q).edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  -- vertices not above `w₀`, or dangling, contribute `0`
  have hzero : ∀ q (C₀ : V(M₀.graph)), (M₀.graph.IsDanglingVertex C₀.val ∨
      M₀.toDTMorphism.vertexMap C₀ ≠ contractVertex {t.val} u) →
      (N q).labelling.sigma c ((N q).edgesAboveInto ((f q).toGraphIso.vertexEquiv C₀)) = 0 := by
    intro q C₀ hC
    obtain ⟨x, y, hxy⟩ := hlink q
    have := (N q).sigma_edgesAboveInto_eq ((f q).toGraphIso.vertexEquiv C₀) (n := 0) Fin.elim0
      (fun i ↦ i.elim0) (fun z ↦ ?_)
      Fin.elim0 (fun i ↦ i.elim0) Fin.elim0 (fun i ↦ i.elim0) c
    · simpa using this
    · constructor
      · rintro ⟨i, -⟩
        exact i.elim0
      · rintro ⟨hz, hnd⟩
        exfalso
        obtain ⟨hC'nd, hC'map⟩ := (N q).of_mem_edgesAboveInto (hgN q) hz hnd hxy.inc_left
        rcases hC with hd | hne
        · exact hC'nd (((N q).isDanglingVertex_vertexEquiv_iff (f q) C₀).mpr hd)
        · apply hne
          rw [(N q).vertexMap_vertexEquiv, ← (N q).vertexEquiv_eq_contractVertex h huv hg
            hM.isChangeMinimal (hN q).1.2.2.1 (f q) hxy] at hC'map
          exact (f q).tree.vertexEquiv.injective hC'map
  -- Case {w2-r1}: both members are on `T₂`
  have hT2 : ∀ q (x : V((N q).tree)), (N q).tree.Inc (N q).edge.val x.val →
      ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = 1 := fun q x hx ↦
    R1.ncard_side_eq_one h huv hM hg hH' hw A₀ hA₀ hrA ℓ (hℓA A₀) (N q) (hN q) (f q) (hf q) x hx
      (hP q)
  simp only [hdet]
  rw [Finset.sum_congr rfl fun q _ ↦ finsum_eq_sum_of_fintype _, Finset.sum_comm,
    ← finsum_eq_sum_of_fintype, ← W4.sum_ndEdges_eq_zero (u := u) h hg ℓ hℓ']
  refine finsum_congr fun C₀ ↦ ?_
  rw [finsum_eq_if]
  by_cases hW : C₀ ∈ {C₀ : V(M₀.graph) | M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u}
  · have hC₀ : M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u := hW
    simp only [hW, ↓reduceIte]
    by_cases hCA : C₀ = A₀
    · -- Cases {w2-r1-nd3} and {w2-r1-nd2} at `A₀`
      subst hCA
      rw [Finset.sum_congr rfl fun q _ ↦ (hP q).sigma_eq c]
      exact R1.sum_contribution h huv hM hg hH' hw C₀ hA₀ hrA ℓ (hℓA C₀) N hN f hf P hP hPne c
    by_cases hCB : C₀ = B₀
    · -- the same at `B₀` ("entirely analogous")
      subst hCB
      rw [Finset.sum_congr rfl fun q _ ↦ (hQ q).sigma_eq c]
      exact R1.sum_contribution h huv hM hg hH' hw C₀ hB₀ hrB ℓ (hℓA C₀) N hN f hf Q hQ hQne c
    by_cases hd : M₀.graph.IsDanglingVertex C₀.val
    · -- a dangling `C₀`: no member edges and no non-dangling edges of `G₀`
      rw [Finset.sum_eq_zero fun q _ ↦ hzero q C₀ (.inl hd)]
      symm
      refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
      rw [finsum_eq_if]
      split_ifs with he
      · exfalso
        have hee : e.val ∈ E(M₀.graph.deleteDangling) := by
          rw [edgeSet_deleteDangling]; exact ⟨e.prop, he.2⟩
        exact not_isDanglingVertex_of_inc hee he.1 hd
      · rfl
    · -- an `r₀ = 0` vertex: the term `s`, once per member
      have hr := r_eq_zero_of_ne_of_ne h huv hM hg hw hA₀ hB₀ hC₀ hAB hCA hCB hrA hrB
      have hnd3 : M₀.graph.ndDegree C₀.val ≤ 3 := by
        have h1 := h.ndDegree_mem hM hg hH' C₀
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
        omega
      have hPic := fun q ↦ IsLimit.exists_hasPictureVia_of_r_eq_zero h huv hM hg C₀ hC₀ hr hd hnd3
        (N q) (hN q) (f q)
      choose P' hP' using hPic
      rw [Finset.sum_congr rfl fun q _ ↦ (hP' q).sigma_eq c]
      have h2 : ∀ q, 2 * (P' q).contribution c =
          ∑ᶠ e ∈ M₀.graph.ndEdges C₀.val, c (ℓ e) / M₀.edgeIndex e := fun q ↦ by
        obtain ⟨x, y, hxy⟩ := hlink q
        exact two_mul_contribution_r0 h huv hM hg hH' hw C₀ hC₀ hr ℓ (hℓA C₀) (N q) (hN q) (f q)
          (hf q) hxy (hT2 q x hxy.inc_left).le (hT2 q y hxy.inc_right).le (hP' q) c
      rw [Fin.sum_univ_two]
      linarith [h2 0, h2 1]
  · simp only [hW, ↓reduceIte]
    exact Finset.sum_eq_zero fun q _ ↦ hzero q C₀ (.inr hW)

section Members

/-! The E rows (`members_exist`) build members with `CompatibleMember.regrow`, whose base tree
lives on `Option` of the vertex and edge types of `T`: they are stated for `α β : Type`, like
`CompatibleMember` itself. The members are built in Constructions/W2Members. -/

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

/-- DV19, §6.7, Case {w2-r1-nd3} (E, L4087–4155, Figure 37). Every listed picture occurs: for each
listed pair (tree, `edgeData`), with `τ = 0` for `T_∅` and `τ = 1` for `T₂`, there is a member on
that tree with that picture at `A₀`. -/
theorem R1.Nd3.members_exist (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  exact R1.Nd3.exists_member h huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ τ D hτD

/-- DV19, §6.7, Case {w2-r1-nd2} (E, L4159–4226, Figure 38). Every listed picture occurs: for each
listed pair (tree, `edgeData`), with `τ = 0` for `T_∅` and `τ = 1` for `T₂`, there is a member on
that tree with that picture at `A₀`. -/
theorem R1.Nd2.members_exist (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  exact R1.Nd2.exists_member h huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₂ e₃ hφ hk τ D hτD

/-- DV19, §6.7, Case {w2-r2-nd3-P} (E, L3922–4021, Figure 35). Every listed picture occurs: for each
listed pair (tree, `edgeData`), with `τ = 0` for `T_∅` and `τ = 1` for `T₂`, there is a member on
that tree with that picture at `A₀`. -/
theorem R2.P.members_exist (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  exact R2.P.exists_member h huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hP' τ D hτD

/-- DV19, §6.7, Case {w2-r2-nd2-P} (E, L4034–4082, Figure 36). Every listed picture occurs: for each
listed pair (tree, `edgeData`), with `τ = 0` for `T_∅` and `τ = 1` for `T₂`, there is a member on
that tree with that picture at `A₀`. -/
theorem R2.Nd2P.members_exist (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  exact R2.Nd2P.exists_member h huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₂ e₃ hφ hk τ D hτD

/-- DV19, §6.7, Case {w2-r2-nd3-M-kk} (E, L3812–3917, Figure 34). Every listed picture occurs: for
each
listed pair (tree, `edgeData`), with `τ = 0` for `T_∅` and `τ = 1` for `T₂`, there is a member on
that tree with that picture at `A₀`. -/
theorem R2.Mkk.members_exist (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  exact R2.Mkk.exists_member h huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' hk τ D hτD

/-- DV19, §6.7, Case {w2-r2-nd3-M-11} (E, L3617–3709, Figure 32). Every listed picture occurs: for
each
listed pair (tree, `edgeData`), with `τ = 0` for `T_∅` and `τ = 1` for `T₂`, there is a member on
that tree with that picture at `A₀`. -/
theorem R2.M11.members_exist (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  exact R2.M11.exists_member h huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' hk τ D hτD

/-- DV19, §6.7, Case {w2-r2-nd3-M-1k} (E, L3714–3807, Figure 33). Every listed picture occurs: for
each
listed pair (tree, `edgeData`), with `τ = 0` for `T_∅` and `τ = 1` for `T₂`, there is a member on
that tree with that picture at `A₀`. -/
theorem R2.M1k.members_exist (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  exact R2.M1k.exists_member h huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' hk τ D hτD

end Members

end W2

end GluingDatum

end DV19
