/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W2Members

/-!
# The pictures of Case {w2}

DV19, §6.7, Case {w2}, part C: for a member of `P*(M₀)` with a picture `P` at the vertex `A₀`
above `w₀` (`val w₀ = 2`), the tree at the contracted edge and the edge data of `P` are among
those listed in the leaves. Each export proves the conclusion of `picture_mem` row of
Constructions/W2, which closes it.

## Main results

* `DV19.GluingDatum.IsLimit.inc_of_inc_edgeOver`: an edge of `G₀` is at `A₀` if the edge of `G`
  over it is at a vertex contracting to `A₀`.
* `DV19.GluingDatum.W2.fibre_kit`: the vertices and edges of a picture, the edges of the member
  over the non-dangling edges at `A₀`, and what Lemmas 54, 85 and Prop. 57 say about them.
* `DV19.GluingDatum.W2.ncard_side_add_two`, `.one_add_ncard_side_le_degree`: the two ends of the
  contracted edge.
* `DV19.GluingDatum.W2.R1.Nd2.picture_pos`, `.R1.Nd3.picture_pos`: the pictures of Case {w2-r1}
  with the end over which the vertex `Ã` with `r = 1` lies (L4230).
* `DV19.GluingDatum.W2.R1.Nd2.picture_cases`, `.R1.Nd3.picture_cases`,
  `.R2.Nd2P.picture_cases`: Cases {w2-r1-nd2}, {w2-r1-nd3}, {w2-r2-nd2-P}.
* `DV19.GluingDatum.W2.R2.nd3_cases`: the case analysis of Case {w2-r2-nd3} (Base I, II.1,
  II.2), and from it `.R2.M11.picture_cases`, `.R2.M1k.picture_cases`, `.R2.Mkk.picture_cases`,
  `.R2.P.picture_cases`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

section LimitInc

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

/-- An edge of `G₀` is at `A₀` if the edge of `G` over it is at a vertex contracting to `A₀`. -/
theorem IsLimit.inc_of_inc_edgeOver (h : M₀.IsLimit M)
    {z₀ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)} {B : V(M.graph)}
    {A₀ : V(M₀.graph)} (hB : ContractsTo M₀ M B A₀) (hinc : M.graph.Inc (h.edgeOver z₀) B.val) :
    M₀.graph.Inc z₀ A₀.val := by
  obtain ⟨C, hl⟩ := hinc
  have hl' : (M.graph.contract (M.edgesAbove t)).IsLink (h.edgeOver z₀) (Quot.mk _ B.val)
      (Quot.mk _ C) := contract_isLink.mpr ⟨⟨B.val, C, hl, rfl, rfl⟩, (h.edgeOver_mem _).2⟩
  have := ((h.isLink_contractBelow_iff z₀ _ _).mpr hl').inc_left
  rwa [h.contractBelow_mk, (h.contractsTo_iff_below_eq B A₀).mp hB] at this

end LimitInc

section PictureHelpers

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {m : ℕ}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A₀ : V(M₀.graph)}

/-- The edge data of a picture with one edge. -/
theorem LocalPicture.edgeData_of_length_eq_one (P : LocalPicture M₀ A₀ m) (h1 : P.length = 1) :
    P.edgeData = {(P.edgeSize ⟨0, by omega⟩, P.edgeLabel ⟨0, by omega⟩)} := by
  unfold LocalPicture.edgeData
  have huniv : (Finset.univ : Finset (Fin P.length)) = {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (show i.val = 0 by have := i.isLt; omega)
  rw [huniv]
  rfl

/-- The edge data of a picture with two edges. -/
theorem LocalPicture.edgeData_of_length_eq_two (P : LocalPicture M₀ A₀ m) (h2 : P.length = 2) :
    P.edgeData = {(P.edgeSize ⟨0, by omega⟩, P.edgeLabel ⟨0, by omega⟩),
      (P.edgeSize ⟨1, by omega⟩, P.edgeLabel ⟨1, by omega⟩)} := by
  classical
  unfold LocalPicture.edgeData
  have huniv : (Finset.univ : Finset (Fin P.length)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Nat.lt_or_ge i.val 1 with hi | hi
    · exact .inl (Fin.ext (show i.val = 0 by omega))
    · exact .inr (Fin.ext (show i.val = 1 by have := i.isLt; omega))
  rw [huniv, Finset.insert_val_of_notMem (by simp [Fin.ext_iff]), Multiset.map_cons,
    Finset.singleton_val, Multiset.map_singleton]
  rfl

end PictureHelpers

/-- Three different non-dangling edges at a vertex: `nd ≥ 3`. -/
theorem W2.three_le_ndDegree {α β : Type*} {G : Graph α β} [Finite E(G)] {x : α}
    {a b c : E(G)} (ha : a ∈ G.ndEdges x) (hb : b ∈ G.ndEdges x) (hc : c ∈ G.ndEdges x)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ G.ndDegree x := by
  rw [ndDegree_eq_ncard_ndEdges]
  have h3 : ({a, b, c} : Set E(G)) ⊆ G.ndEdges x := by
    rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ha, hb, hc⟩
  have := Set.ncard_le_ncard h3 (Set.toFinite _)
  rwa [Set.ncard_eq_three.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩] at this

/-- In a path `B 0 – e 0 – B 1 – ⋯`, the edge `e i` meets exactly `B i` and `B (i + 1)`. -/
theorem W2.inc_path_iff {α β : Type*} {G : Graph α β} {n : ℕ} {B : Fin (n + 1) → V(G)}
    (hBi : Function.Injective B) {e : Fin n → E(G)}
    (hlink : ∀ i, G.IsLink (e i).val (B i.castSucc).val (B i.succ).val) (i : Fin n)
    (k : Fin (n + 1)) : G.Inc (e i).val (B k).val ↔ k = i.castSucc ∨ k = i.succ := by
  constructor
  · intro hk
    rcases hk.eq_or_eq_of_isLink (hlink i) with h' | h'
    · exact .inl (hBi (Subtype.ext h'))
    · exact .inr (hBi (Subtype.ext h'))
  · rintro (rfl | rfl)
    · exact (hlink i).inc_left
    · exact (hlink i).inc_right

/-- Three different elements of a set of three elements are all of it. -/
theorem W2.eq_or_eq_or_eq_of_ncard_eq_three {γ : Type*} {S : Set γ} (h3 : S.ncard = 3)
    {a b c : S} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : S) : z = a ∨ z = b ∨ z = c := by
  by_contra hz
  push Not at hz
  have hsub : ({a.val, b.val, c.val, z.val} : Set γ) ⊆ S := by
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [a.prop, b.prop, c.prop, z.prop]
  have hfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  have := Set.ncard_le_ncard hsub hfin
  have hv : ∀ {p q : S}, p ≠ q → p.val ≠ q.val := fun h' h'' ↦ h' (Subtype.ext h'')
  rw [Set.ncard_insert_of_notMem (by simp [hv hab, hv hac, hv hz.1.symm]),
    Set.ncard_insert_of_notMem (by simp [hv hbc, hv hz.2.1.symm]),
    Set.ncard_pair (hv hz.2.2.symm)] at this
  omega

/-- Of two elements making up `E`, exactly one in `S`: `S ∩ E` has one element. -/
theorem W2.ncard_inter_eq_one {γ : Type*} {S E : Set γ} {a b : γ}
    (hE : ∀ s, s ∈ E ↔ s = a ∨ s = b) (h : a ∈ S ↔ b ∉ S) : (S ∩ E).ncard = 1 := by
  by_cases ha : a ∈ S
  · have : S ∩ E = {a} := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, hE]
      constructor
      · rintro ⟨hs, rfl | rfl⟩
        · rfl
        · exact absurd hs (h.mp ha)
      · rintro rfl
        exact ⟨ha, .inl rfl⟩
    rw [this, Set.ncard_singleton]
  · have hb : b ∈ S := by
      by_contra hb
      exact ha (h.mpr hb)
    have : S ∩ E = {b} := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, hE]
      constructor
      · rintro ⟨hs, rfl | rfl⟩
        · exact absurd hs ha
        · rfl
      · rintro rfl
        exact ⟨hb, .inr rfl⟩
    rw [this, Set.ncard_singleton]

/-- Three different elements of a set of three elements make it up. -/
theorem W2.eq_triple_of_ncard_eq_three {γ : Type*} {S : Set γ} (h3 : S.ncard = 3) {a b c : γ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    S = {a, b, c} := by
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_of_ncard_pos (by omega))).symm
  · rintro _ (rfl | rfl | rfl)
    exacts [ha, hb, hc]
  · rw [h3, Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩]

section Rbound

variable {α' β' : Type*} {T' : Graph α' β'} [T'.Loopless] [Finite E(T')] {d : ℕ}

/-- Lemma 54 (dangling-no-glue): if every non-dangling edge at `A` lies above one edge `t'` of
the tree, then `r(A) ≥ nd(A) - 2 + |A|` (those edges have at most `|A|` sheets in all). -/
theorem W2.r_ge_of_ndEdges_eq (D : GluingDatum T' d) (hdng : D.toDTMorphism.DanglingNoGlue)
    (A : V(D.graph)) {t' : E(T')} (ht' : T'.Inc t'.val (D.toDTMorphism.vertexMap A).val)
    (hall : ∀ e ∈ D.graph.ndEdges A.val, D.toDTMorphism.edgeMap e = t') :
    (D.graph.ndDegree A.val : ℤ) - 2 + D.vertexIndex A ≤ D.toDTMorphism.r A := by
  classical
  have : Finite V(T') := D.finite_vertexSet.to_subtype
  have : Finite E(D.graph) := by rw [edgeSet_graph]; infer_instance
  rw [DTMorphism.DanglingNoGlue.r_eq _ hdng A,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have := D.toDTMorphism.sum_edgeIndex_le_vertexIndex ht'
    (Set.toFinite (D.graph.ndEdges A.val)).toFinset fun e he ↦
      ⟨((Set.Finite.mem_toFinset _).mp he).1, hall e ((Set.Finite.mem_toFinset _).mp he)⟩
  change (_ : ℤ) - 2 + 2 * (D.vertexIndex A : ℤ) - _ ≥ _
  have h2 : ((∑ e ∈ (Set.toFinite (D.graph.ndEdges A.val)).toFinset,
      D.toDTMorphism.edgeIndex e : ℕ) : ℤ) ≤ D.vertexIndex A := by exact_mod_cast this
  push_cast at h2 ⊢
  linarith

end Rbound

namespace W2

section Kit

open W3

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

/-- DV19, §6.5–§6.7: the data of a member `N` of `P*(M₀)` and a picture `P` of it at a
non-dangling vertex `A₀` above `w₀` (`nd(A₀) ≤ 3`): the other end `y` of the contracted edge, the
vertices `B k` and edges `e₀ i` of the picture (a path, its edges joining `x` to `y`), and the edges
`gl ε` of `G^(q)` over the non-dangling edges `ε` at `A₀`. Every non-dangling edge at a `B k` is
an `e₀ i` or a `gl ε`; each `gl ε` meets exactly one `B k`, on the side of `φ₀(ε)`; Lemma 85 and
the sum of `r` over the fibre; and the label of a picture edge at a divalent vertex. -/
theorem fibre_kit (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hndA : ¬ M₀.graph.IsDanglingVertex A₀.val) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    ∃ (y : V(N.tree)) (B : Fin (P.length + 1) → V(N.datum.graph))
      (e₀ : Fin P.length → E(N.datum.graph)) (gl : M₀.graph.ndEdges A₀.val → E(N.datum.graph)),
      N.tree.IsLink N.edge.val x.val y.val ∧
      Function.Injective B ∧ Function.Injective e₀ ∧ Function.Injective gl ∧
      (∀ i : Fin P.length, N.datum.graph.IsLink (e₀ i).val (B i.castSucc).val (B i.succ).val) ∧
      (∀ i : Fin P.length, N.datum.edgeIndex (e₀ i) = P.edgeSize i) ∧
      (∀ k : Fin (P.length + 1), (B k).val.1 = x ∨ (B k).val.1 = y) ∧
      (∀ i : Fin P.length, (B i.castSucc).val.1 ≠ (B i.succ).val.1) ∧
      (∀ k : Fin (P.length + 1), 2 ≤ N.datum.graph.ndDegree (B k).val ∧
        N.datum.graph.ndDegree (B k).val ≤ M₀.graph.ndDegree A₀.val) ∧
      (∑ k, ((N.datum.graph.ndDegree (B k).val : ℤ) - 2) =
        (M₀.graph.ndDegree A₀.val : ℤ) - 2) ∧
      (∑ k, N.datum.toDTMorphism.r (B k) = M₀.toDTMorphism.r A₀) ∧
      (∀ ε : M₀.graph.ndEdges A₀.val, ∃ k, N.datum.graph.Inc (gl ε).val (B k).val) ∧
      (∀ (ε : M₀.graph.ndEdges A₀.val) (k k' : Fin (P.length + 1)),
        N.datum.graph.Inc (gl ε).val (B k).val →
        N.datum.graph.Inc (gl ε).val (B k').val → k = k') ∧
      (∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
        N.datum.graph.Inc (gl ε).val (B k).val →
        (M₀.toDTMorphism.edgeMap ε ∈ N.side f x ↔ (B k).val.1 = x)) ∧
      (∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
        N.datum.graph.Inc (gl ε).val (B k).val →
          M₀.toDTMorphism.edgeMap ε ∈ N.side f (B k).val.1) ∧
      (∀ ε : M₀.graph.ndEdges A₀.val, N.datum.edgeIndex (gl ε) = M₀.edgeIndex ε.val) ∧
      (∀ ε : M₀.graph.ndEdges A₀.val, ¬ N.datum.graph.IsDanglingEdge (gl ε).val) ∧
      (∀ i : Fin P.length, ¬ N.datum.graph.IsDanglingEdge (e₀ i).val) ∧
      (∀ ε ε' : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε = M₀.toDTMorphism.edgeMap ε' ↔
        N.datum.toDTMorphism.edgeMap (gl ε) = N.datum.toDTMorphism.edgeMap (gl ε')) ∧
      (∀ i i' : Fin P.length,
        N.datum.toDTMorphism.edgeMap (e₀ i) = N.datum.toDTMorphism.edgeMap (e₀ i')) ∧
      (∀ (i : Fin P.length) (ε : M₀.graph.ndEdges A₀.val),
        N.datum.toDTMorphism.edgeMap (e₀ i) ≠ N.datum.toDTMorphism.edgeMap (gl ε)) ∧
      (∀ (k : Fin (P.length + 1)) (z : E(N.datum.graph)), z ∈ N.datum.graph.ndEdges (B k).val →
        (∃ i, z = e₀ i) ∨ (∃ ε, z = gl ε)) ∧
      (∀ (i : Fin P.length) (k : Fin (P.length + 1)) (ε : M₀.graph.ndEdges A₀.val),
        N.datum.graph.ndDegree (B k).val = 2 →
        N.datum.graph.Inc (e₀ i).val (B k).val → N.datum.graph.Inc (gl ε).val (B k).val →
        P.edgeLabel i = ℓ ε.val) ∧
      (∀ k : Fin (P.length + 1), (∀ ε : M₀.graph.ndEdges A₀.val,
        ¬ N.datum.graph.Inc (gl ε).val (B k).val) → 2 ≤ N.datum.toDTMorphism.r (B k)) ∧
      (∀ (i i' : Fin P.length) (k : Fin (P.length + 1)),
        N.datum.graph.ndDegree (B k).val = 2 → N.datum.graph.Inc (e₀ i).val (B k).val →
        N.datum.graph.Inc (e₀ i').val (B k).val → P.edgeLabel i = P.edgeLabel i') ∧
      (∀ k : Fin (P.length + 1),
        N.limit.ContractsTo N.datum (B k) (f.toGraphIso.vertexEquiv A₀)) ∧
      (∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)) (z : V(N.tree)),
        N.tree.Inc N.edge.val z.val → N.datum.graph.Inc (gl ε).val (B k).val →
        (M₀.toDTMorphism.edgeMap ε ∈ N.side f z ↔ (B k).val.1 = z)) ∧
      (∀ ε : M₀.graph.ndEdges A₀.val, N.datum.graph.Inc (gl ε).val (B (P.attach ε)).val) ∧
      (∀ ε : M₀.graph.ndEdges A₀.val,
        (gl ε).val = N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε.val).val) ∧
      (∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
        ¬ N.datum.graph.IsDanglingVertex A.val) := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  obtain ⟨y', hxy⟩ := hx
  set y : V(N.tree) := ⟨y', hxy.right_mem⟩
  have hxy : N.tree.IsLink N.edge.val x.val y.val := hxy
  set A' := f.toGraphIso.vertexEquiv A₀ with hA'def
  have hA' : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hndgA' : ¬ N.limit.graph.IsDanglingVertex A'.val := by
    rw [N.isDanglingVertex_vertexEquiv_iff]; exact hndA
  have hP' := hP
  obtain ⟨B, e₀, hBi, hei, hBr, her, hlink, hvs, hes, hlab, hatt⟩ := hP'
  have hBfib : ∀ k, (B k).val ∈ V(ndFibre N.limit N.datum A') := fun k ↦ by
    obtain ⟨hc, hd⟩ := (hBr (B k)).mp ⟨k, rfl⟩
    exact ⟨hd, (B k).prop, hc⟩
  have hndB : ∀ k, 2 ≤ N.datum.graph.ndDegree (B k).val ∧
      N.datum.graph.ndDegree (B k).val ≤ M₀.graph.ndDegree A₀.val := fun k ↦ by
    have h1 := ndDegree_le_of_mem_ndFibre N.isLimit hgN _ hndgA' (hBfib k)
    have h2 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B k).prop
      (hBfib k).1
    rw [N.ndDegree_vertexEquiv] at h1
    exact ⟨h2, h1⟩
  have hV : V(ndFibre N.limit N.datum A') = Set.range fun k ↦ (B k).val := by
    ext A
    constructor
    · rintro ⟨hd, hA, hc⟩
      obtain ⟨k, hk⟩ := (hBr ⟨A, hA⟩).mpr ⟨hc, hd⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact hBfib k
  have hsum85 : ∑ k, ((N.datum.graph.ndDegree (B k).val : ℤ) - 2) =
      (M₀.graph.ndDegree A₀.val : ℤ) - 2 := by
    have h85 := ndDegree_eq_finsum N.isLimit hgN A' hndgA'
    rw [hV, finsum_mem_range (fun k k' hkk ↦ hBi (Subtype.ext hkk)),
      finsum_eq_sum_of_fintype, N.ndDegree_vertexEquiv] at h85
    omega
  -- `r` sums over the fibre to `r₀(A₀)`: the other vertices contracting to `A'` are dangling
  have hrsum : ∑ k, N.datum.toDTMorphism.r (B k) = M₀.toDTMorphism.r A₀ := by
    have h1 := N.isLimit.r_eq_finsum hxy hgN A' hA'
    rw [f.r_toGraphIso] at h1
    rw [h1]
    have hr0 : ∀ A : V(N.datum.graph), N.datum.graph.IsDanglingVertex A.val →
        N.datum.toDTMorphism.r A = 0 := fun A hd ↦ by
      have h2 := DTMorphism.DanglingNoGlue.r_eq _ hdngN A
      have h3 := ndDegree_eq_zero_of_isDanglingVertex hd
      have h4 := hdngN.1 A hd
      have h5 : N.datum.graph.ndEdges A.val = ∅ := by
        rw [← Set.ncard_eq_zero (Set.toFinite _), ← ndDegree_eq_ncard_ndEdges, h3]
      rw [h2, h3, h4, h5]
      simp
    have hsplit : ∑ᶠ (A : V(N.datum.graph)) (_ : ContractsTo N.limit N.datum A A'),
        N.datum.toDTMorphism.r A =
        ∑ᶠ (A : V(N.datum.graph)) (_ : A ∈ Set.range B), N.datum.toDTMorphism.r A := by
      refine finsum_congr fun A ↦ ?_
      by_cases hA : A ∈ Set.range B
      · have hc : ContractsTo N.limit N.datum A A' := ((hBr A).mp hA).1
        rw [finsum_eq_if, finsum_eq_if, ite_eq_left hc, ite_eq_left hA]
      · rw [finsum_eq_if, finsum_eq_if, ite_eq_right hA]
        split_ifs with hc
        · exact hr0 A (by
            by_contra hd
            exact hA ((hBr A).mpr ⟨hc, hd⟩))
        · rfl
    rw [hsplit, finsum_mem_range hBi, finsum_eq_sum_of_fintype]
  -- the edges of `G^(q)` over the non-dangling edges at `A₀`
  set gl : M₀.graph.ndEdges A₀.val → E(N.datum.graph) := fun ε ↦
    ⟨N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε.val).val, N.datum.mem_edgeSet_graph' _⟩
    with hgldef
  have hgsize : ∀ ε : M₀.graph.ndEdges A₀.val, N.datum.edgeIndex (gl ε) = M₀.edgeIndex ε.val :=
    fun ε ↦ (N.isLimit.edgeIndex_edgeOver _).trans (f.edgeIndex_toGraphIso ε.val)
  have hginj : Function.Injective gl := fun ε ε' h' ↦ Subtype.ext
    (f.toGraphIso.edgeEquiv.injective (Subtype.ext
      (N.isLimit.edgeOver_injective (congrArg Subtype.val h'))))
  have hgnd : ∀ ε : M₀.graph.ndEdges A₀.val, ¬ N.datum.graph.IsDanglingEdge (gl ε).val :=
    fun ε hd ↦ ε.prop.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph ε.val).mp
      ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
  have hgt : ∀ ε, (gl ε).val.1 ≠ N.edge := fun ε h' ↦ (f.tree.edgeEquiv ε.val.val.1).prop.2
    (Set.mem_singleton_iff.mpr (congrArg Subtype.val h'))
  -- `gl ε` meets the vertex `B (P.attach ε)` of the picture
  have hattB : ∀ ε : M₀.graph.ndEdges A₀.val,
      N.datum.graph.Inc (gl ε).val (B (P.attach ε)).val := by
    intro ε
    obtain ⟨⟨⟨s', c⟩, hsc⟩, hε'⟩ := ε
    obtain ⟨j, rfl⟩ := Quotient.exists_rep c
    exact hatt _ (f.tree.edgeEquiv s') (f.edgePerm s' j) rfl
  have he₀t : ∀ i, (e₀ i).val.1 = N.edge := fun i ↦ ((her (e₀ i)).mp ⟨i, rfl⟩).1.1
  have hnd0 : ∀ i, ¬ N.datum.graph.IsDanglingEdge (e₀ i).val := fun i ↦ ((her (e₀ i)).mp ⟨i, rfl⟩).2
  have hover : ∀ ε : M₀.graph.ndEdges A₀.val, ∃ k : Fin (P.length + 1),
      N.datum.graph.Inc (gl ε).val (B k).val := by
    intro ε
    have hinc' : N.limit.graph.Inc (f.toGraphIso.edgeEquiv ε.val).val A'.val :=
      (f.toGraphIso.map_inc_iff ε.val A₀).mpr ε.prop.1
    obtain ⟨C, hC, hCinc⟩ := N.isLimit.exists_inc_edgeOver hinc'
    have hmemE : (gl ε).val ∈ E(N.datum.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]; exact ⟨hCinc.edge_mem, hgnd ε⟩
    obtain ⟨k, hk⟩ : C ∈ Set.range B :=
      (hBr C).mpr ⟨hC, not_isDanglingVertex_of_inc hmemE hCinc⟩
    exact ⟨k, hk ▸ hCinc⟩
  have hxy' : ∀ k : Fin (P.length + 1), (B k).val.1 = x ∨ (B k).val.1 = y := fun k ↦
    IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' ((hBr (B k)).mp ⟨k, rfl⟩).1
  have hxney : x ≠ y := fun h' ↦ hxy.ne (congrArg Subtype.val h')
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  have hside : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (gl ε).val (B k).val → M₀.toDTMorphism.edgeMap ε ∈ N.side f (B k).val.1 :=
    fun ε k hk ↦ (N.datum.graph_inc.mp hk).1
  have hsidex : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
      N.datum.graph.Inc (gl ε).val (B k).val →
        (M₀.toDTMorphism.edgeMap ε ∈ N.side f x ↔ (B k).val.1 = x) := by
    intro ε k hk
    constructor
    · intro hεx
      rcases hxy' k with h' | h'
      · exact h'
      · have := hside ε k hk
        rw [h'] at this
        exact absurd hεx ((N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy (hat ε)).mp this)
    · intro h'
      have := hside ε k hk
      rwa [h'] at this
  have hguniq : ∀ (ε : M₀.graph.ndEdges A₀.val) (k k' : Fin (P.length + 1)),
      N.datum.graph.Inc (gl ε).val (B k).val → N.datum.graph.Inc (gl ε).val (B k').val →
      k = k' := by
    intro ε k k' hk hk'
    by_contra hne
    have hBne : (B k).val ≠ (B k').val := fun h' ↦ hne (hBi (Subtype.ext h'))
    have hl : N.datum.graph.IsLink (gl ε).val (B k).val (B k').val := by
      obtain ⟨C, hC⟩ := hk
      rcases hk'.eq_or_eq_of_isLink hC with h' | h'
      · exact absurd h'.symm hBne
      · rw [← h'] at hC; exact hC
    have hlT := (N.datum.graph_isLink.mp hl).1
    have hT := N.datum.isTree
    have : N.tree.Loopless := hT.isForest.loopless
    rcases hxy' k with hk1 | hk1 <;> rcases hxy' k' with hk2 | hk2
    · rw [hk1, hk2] at hlT; exact hlT.ne rfl
    · rw [hk1, hk2] at hlT
      exact hgt ε (Subtype.ext (hT.isForest.eq_of_isLink hxy hlT))
    · rw [hk1, hk2] at hlT
      exact hgt ε (Subtype.ext (hT.isForest.eq_of_isLink hxy hlT.symm))
    · rw [hk1, hk2] at hlT; exact hlT.ne rfl
  have hmapg : ∀ ε ε' : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε =
      M₀.toDTMorphism.edgeMap ε' ↔
        N.datum.toDTMorphism.edgeMap (gl ε) = N.datum.toDTMorphism.edgeMap (gl ε') := by
    intro ε ε'
    change ε.val.val.1 = ε'.val.val.1 ↔ ofContractEdge (f.tree.edgeEquiv ε.val.val.1) =
      ofContractEdge (f.tree.edgeEquiv ε'.val.val.1)
    constructor
    · intro h'
      rw [h']
    · intro h'
      have h'' := congrArg (fun e : E(N.tree) ↦ e.val) h'
      exact f.tree.edgeEquiv.injective (Subtype.ext h'')
  have hmap0 : ∀ i i', N.datum.toDTMorphism.edgeMap (e₀ i) =
      N.datum.toDTMorphism.edgeMap (e₀ i') := fun i i' ↦ (he₀t i).trans (he₀t i').symm
  have hmap0g : ∀ i ε, N.datum.toDTMorphism.edgeMap (e₀ i) ≠
      N.datum.toDTMorphism.edgeMap (gl ε) := fun i ε h' ↦ hgt ε ((he₀t i).symm.trans h').symm
  -- the non-dangling edges at a vertex of the picture
  have hcls : ∀ (k : Fin (P.length + 1)) (z : E(N.datum.graph)),
      z ∈ N.datum.graph.ndEdges (B k).val → (∃ i, z = e₀ i) ∨ (∃ ε, z = gl ε) := by
    intro k z hz
    have hc : ContractsTo N.limit N.datum (B k) A' := ((hBr (B k)).mp ⟨k, rfl⟩).1
    by_cases hzt : z.val.1 = N.edge
    · obtain ⟨i, hi⟩ := (her z).mpr ⟨⟨hzt, B k, hz.1, hc⟩, hz.2⟩
      exact .inl ⟨i, hi.symm⟩
    · have hzF : z.val ∈ E(N.datum.graph.contract (N.datum.edgesAbove N.edge)) :=
        ⟨by simp [edgeSet_graph], fun h' ↦ hzt h'⟩
      obtain ⟨z₀, hz₀⟩ := N.isLimit.exists_edgeOver_eq hzF
      have hinc₀ : N.limit.graph.Inc z₀ A'.val :=
        N.isLimit.inc_of_inc_edgeOver hc (hz₀ ▸ hz.1)
      set ζ : E(N.limit.graph) := ⟨z₀, N.limit.mem_edgeSet_graph' _⟩
      set ε₀ := f.toGraphIso.edgeEquiv.symm ζ with hε₀
      have hζ : f.toGraphIso.edgeEquiv ε₀ = ζ := f.toGraphIso.edgeEquiv.apply_symm_apply ζ
      have hε₀inc : M₀.graph.Inc ε₀.val A₀.val :=
        (f.toGraphIso.map_inc_iff ε₀ A₀).mp (by rw [hζ]; exact hinc₀)
      have hε₀nd : ¬ M₀.graph.IsDanglingEdge ε₀.val := fun hd ↦ hz.2 (by
        rw [← hz₀]
        refine (N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mpr ?_
        have := (f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph ε₀).mpr hd
        rwa [hζ] at this)
      refine .inr ⟨⟨ε₀, hε₀inc, hε₀nd⟩, Subtype.ext ?_⟩
      change z.val = N.isLimit.edgeOver (f.toGraphIso.edgeEquiv ε₀).val
      rw [hζ, ← hz₀]
  -- at a vertex with `nd = 2`, the picture edge and `gl ε` lie on one chain: one label
  have hlb : ∀ (i : Fin P.length) (k : Fin (P.length + 1)) (ε : M₀.graph.ndEdges A₀.val),
      N.datum.graph.ndDegree (B k).val = 2 →
      N.datum.graph.Inc (e₀ i).val (B k).val → N.datum.graph.Inc (gl ε).val (B k).val →
      P.edgeLabel i = ℓ ε.val := by
    intro i k ε hk2 hi hε
    obtain ⟨j, hj⟩ := Quotient.exists_rep ε.val.val.2
    obtain ⟨hh, hhm, hhl⟩ := hℓ ε.val ε.prop j hj
    obtain ⟨h₂, he₂, hl₂⟩ := hlab i
    rw [← hl₂, ← hhl]
    refine (hf.2 hh h₂ ε.val.val.1 j hhm ?_).symm
    have hNE : (gl ε).val = ⟨ofContractEdge (f.tree.edgeEquiv ε.val.val.1),
        Quotient.mk _ (f.edgePerm ε.val.val.1 j)⟩ := by
      obtain ⟨⟨⟨s', c⟩, hsc⟩, hε'⟩ := ε
      change Quotient.mk _ j = c at hj
      subst hj
      rfl
    have hdeg : N.datum.graph.deleteDangling.degree (B k).val = 2 := by
      rw [degree_eq_incidenceCount]; exact hk2
    rw [val_eq_chain_of_mem he₂, ← hNE]
    exact mem_chain_of_inc hdeg (deleteDangling_inc_iff.mpr ⟨hi, hnd0 i⟩)
      (deleteDangling_inc_iff.mpr ⟨hε, hgnd ε⟩)
  have hends : ∀ i : Fin P.length, (B i.castSucc).val.1 ≠ (B i.succ).val.1 := by
    intro i h'
    have hl' := (N.datum.graph_isLink.mp (hlink i)).1
    rw [he₀t i, h'] at hl'
    exact hl'.ne rfl
  -- a vertex without an edge over `E(w₀)` has only edges over `t₁`: `r ≥ 2`
  have hnolift : ∀ k : Fin (P.length + 1), (∀ ε : M₀.graph.ndEdges A₀.val,
      ¬ N.datum.graph.Inc (gl ε).val (B k).val) → 2 ≤ N.datum.toDTMorphism.r (B k) := by
    intro k hk
    have hall : ∀ z ∈ N.datum.graph.ndEdges (B k).val,
        N.datum.toDTMorphism.edgeMap z = N.edge := by
      intro z hz
      rcases hcls k z hz with ⟨i, rfl⟩ | ⟨ε, rfl⟩
      · exact he₀t i
      · exact absurd hz.1 (hk ε)
    have hinct : N.tree.Inc N.edge.val (N.datum.toDTMorphism.vertexMap (B k)).val := by
      change N.tree.Inc N.edge.val (B k).val.1.val
      rcases hxy' k with h' | h' <;> rw [h']
      · exact hxy.inc_left
      · exact hxy.inc_right
    have hr := r_ge_of_ndEdges_eq N.datum hdngN (B k) hinct hall
    have h2 := (hndB k).1
    have hnt : (N.datum.graph.ndEdges (B k).val).Nontrivial :=
      Set.one_lt_ncard_iff_nontrivial.mp (by rw [← ndDegree_eq_ncard_ndEdges]; omega)
    obtain ⟨p, hp, q, hq, hpq⟩ := hnt
    have hsz := N.datum.toDTMorphism.edgeIndex_add_le_vertexIndex hp.1 hq.1 hpq
      ((hall p hp).trans (hall q hq).symm)
    have := N.datum.toDTMorphism.edgeIndex_pos p
    have := N.datum.toDTMorphism.edgeIndex_pos q
    change (_ : ℤ) - 2 + (N.datum.toDTMorphism.vertexIndex (B k) : ℤ) ≤ _ at hr
    omega
  -- two picture edges at an `nd = 2` vertex lie in one edge of `H`: one label
  have hlb2 : ∀ (i i' : Fin P.length) (k : Fin (P.length + 1)),
      N.datum.graph.ndDegree (B k).val = 2 → N.datum.graph.Inc (e₀ i).val (B k).val →
      N.datum.graph.Inc (e₀ i').val (B k).val → P.edgeLabel i = P.edgeLabel i' := by
    intro i i' k hk2 hi hi'
    obtain ⟨h₂, he₂, hl₂⟩ := hlab i
    obtain ⟨h₂', he₂', hl₂'⟩ := hlab i'
    have hdeg : N.datum.graph.deleteDangling.degree (B k).val = 2 := by
      rw [degree_eq_incidenceCount]; exact hk2
    have hh : h₂ = h₂' := Subtype.ext (by
      rw [val_eq_chain_of_mem he₂, val_eq_chain_of_mem he₂']
      exact (chain_eq_of_mem (mem_chain_of_inc hdeg (deleteDangling_inc_iff.mpr ⟨hi, hnd0 i⟩)
        (deleteDangling_inc_iff.mpr ⟨hi', hnd0 i'⟩))).symm)
    rw [← hl₂, ← hl₂', hh]
  -- the vertices lie above `A₀`, and a lift is on the side of the end of its vertex
  have hBc : ∀ k : Fin (P.length + 1),
      N.limit.ContractsTo N.datum (B k) (f.toGraphIso.vertexEquiv A₀) :=
    fun k ↦ ((hBr (B k)).mp ⟨k, rfl⟩).1
  have hsideAt : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)) (z : V(N.tree)),
      N.tree.Inc N.edge.val z.val → N.datum.graph.Inc (gl ε).val (B k).val →
      (M₀.toDTMorphism.edgeMap ε ∈ N.side f z ↔ (B k).val.1 = z) := by
    intro ε k z hz hk
    rcases hz.eq_or_eq_of_isLink hxy with hzx | hzy
    · rw [show z = x from Subtype.ext hzx]
      exact hsidex ε k hk
    · rw [show z = y from Subtype.ext hzy,
        N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy (hat ε), hsidex ε k hk]
      have hyx : y ≠ x := fun h' ↦ hxy.ne (congrArg Subtype.val h').symm
      rcases hxy' k with h' | h' <;> rw [h']
      · exact ⟨fun h'' ↦ absurd rfl h'', fun h'' ↦ absurd h''.symm hyx⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hyx⟩
  exact ⟨y, B, e₀, gl, hxy, hBi, hei, hginj, hlink, hes, hxy', hends, hndB, hsum85, hrsum, hover,
    hguniq, hsidex, hside, hgsize, hgnd, hnd0, hmapg, hmap0, hmap0g, hcls, hlb, hnolift, hlb2,
    hBc, hsideAt, hattB, fun _ ↦ rfl, hBr⟩

omit [Fintype E(T)] in
/-- DV19, §6.7, Case {w2}: the two ends of the contracted edge of a member share the two edges at
`w₀`. -/
theorem ncard_side_add_two (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hcm : M.toDTMorphism.IsChangeMinimal) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (hN : N.datum.toDTMorphism.IsChangeMinimal) (f : M₀.Iso N.limit) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) :
    (N.side f x ∩ W4.edgesAt t u).ncard + (N.side f y ∩ W4.edgesAt t u).ncard = 2 := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hsplit : ∀ s ∈ W4.edgesAt t u, (s ∈ N.side f y ↔ s ∉ N.side f x) := fun s hs ↦
    N.mem_side_iff_not_mem_side h huv hg hcm hN f hxy hs
  have hunion : (N.side f x ∩ W4.edgesAt t u) ∪ (N.side f y ∩ W4.edgesAt t u) =
      W4.edgesAt t u := by
    ext s
    constructor
    · rintro (⟨-, hs⟩ | ⟨-, hs⟩) <;> exact hs
    · intro hs
      by_cases hsx : s ∈ N.side f x
      · exact .inl ⟨hsx, hs⟩
      · exact .inr ⟨(hsplit s hs).mpr hsx, hs⟩
  have hdisj : Disjoint (N.side f x ∩ W4.edgesAt t u) (N.side f y ∩ W4.edgesAt t u) :=
    Set.disjoint_left.mpr fun s ⟨hsx, hs⟩ ⟨hsy, _⟩ ↦ (hsplit s hs).mp hsy hsx
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion, ncard_edgesAt, hw]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- An end `z` of the contracted edge of a member has the contracted edge and the edges of its
side: its valency is at least `1 + |side ∩ E(w₀)|`. -/
theorem one_add_ncard_side_le_degree {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (f : M₀.Iso N.limit) (z : V(N.tree)) (hz : N.tree.Inc N.edge.val z.val) :
    1 + (N.side f z ∩ W4.edgesAt t u).ncard ≤ N.tree.degree z.val := by
  classical
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  set ι : E(T.contract {t.val}) → N.E := fun s ↦ (ofContractEdge (f.tree.edgeEquiv s)).val
  have hι : Function.Injective ι := fun s s' h' ↦
    f.tree.edgeEquiv.injective (Subtype.ext h')
  have hsub : insert N.edge.val (ι '' (N.side f z ∩ W4.edgesAt t u)) ⊆
      N.tree.incidenceSet z.val := by
    rintro _ (rfl | ⟨s, ⟨hs, -⟩, rfl⟩)
    · exact hz
    · exact hs
  have hnot : N.edge.val ∉ ι '' (N.side f z ∩ W4.edgesAt t u) := by
    rintro ⟨s, -, hs⟩
    exact (f.tree.edgeEquiv s).prop.2 (Set.mem_singleton_iff.mpr hs)
  have := Set.ncard_le_ncard hsub (N.tree.finite_incidenceSet z.val)
  rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
    Set.ncard_image_of_injective _ hι, ← incidenceCount_def, ← degree_eq_incidenceCount] at this
  omega

/-- DV19, §6.7, Case {w2-r1-nd2} (C, L4159–4226, Figure 38), with the position of `Ã`. The fibre
over `A₀` has two vertices, the ends of the one picture edge `e'`, one over each end of the
contracted edge (so the member is on `T₂`), carrying `f(e₂)` and `f(e₃)`; `e'` has the label of
`e₂` (the vertex at `f(e₂)` is divalent) and size `k₂ + 1` or `k₂` as the vertex at `f(e₃)` or at
`f(e₂)` has `r = 0`. So the picture is
`{(k₂ + 1, ℓ₂)}` exactly when the vertex `Ã` with `r = 1` lies over the end that gets `φ₀(e₂)`
(L4230: "`φ^(q)(Ã)` determines the gluing datum"). -/
theorem R1.Nd2.picture_pos (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
    (N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
      (P.edgeData = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)} ∨
        P.edgeData = {(M₀.edgeIndex e₂.val, ℓ e₂.val)}) ∧
      ∃ B : V(N.datum.graph), N.limit.ContractsTo N.datum B (f.toGraphIso.vertexEquiv A₀) ∧
        N.datum.toDTMorphism.r B = 1 ∧
        N.tree.Inc N.edge.val (N.datum.toDTMorphism.vertexMap B).val ∧
        (P.edgeData = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)} ↔
          M₀.toDTMorphism.edgeMap e₂ ∈ N.side f (N.datum.toDTMorphism.vertexMap B)) := by
  classical
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have : Finite E(N.datum.graph) := by
    have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
    rw [edgeSet_graph]; infer_instance
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₂.prop.2 (hd.2 _ e₂.prop.1)
  obtain ⟨y, B, e₀, gl, hxy, hBi, hei, hgi, hlink, hes, hxy', hends, hndB, h85, hrs, hover,
    hguniq, hsidex, hside, hgsize, hgnd, hnd0, hmapg, hmap0, hmap0g, hcls, hlb, hnolift, -, hBc,
    hsideAt, -, -, -⟩ :=
    fibre_kit h huv hM hg A₀ hA₀ hndA ℓ hℓ N hN f hf x hx hP
  have hnd2 : ∀ k, N.datum.graph.ndDegree (B k).val = 2 := fun k ↦ by
    have := hndB k; omega
  rw [hr] at hrs
  have hrle : ∀ k, N.datum.toDTMorphism.r (B k) ≤ 1 := fun k ↦ by
    rw [← hrs]
    exact Finset.single_le_sum (fun j _ ↦ N.datum.toDTMorphism.r_nonneg (B j)) (Finset.mem_univ k)
  have hinj : ∀ k, Set.InjOn N.datum.toDTMorphism.edgeMap (N.datum.graph.ndEdges (B k).val) := by
    intro k
    rcases (show N.datum.toDTMorphism.r (B k) = 0 ∨ N.datum.toDTMorphism.r (B k) = 1 by
        have := hrle k; have := N.datum.toDTMorphism.r_nonneg (B k); omega) with h0 | h1
    · exact (DTMorphism.local_r0_nd2 hcmN hdngN h0 (hnd2 k)).1
    · exact (DTMorphism.local_r1_nd2 hcmN hdngN h1 (hnd2 k)).1
  have hzinc : ∀ z : V(N.tree), z = x ∨ z = y → N.tree.Inc N.edge.val z.val := by
    rintro z (rfl | rfl)
    · exact hx
    · exact hxy.inc_right
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  obtain ⟨k2, hk2⟩ := hover e₂
  obtain ⟨k3, hk3⟩ := hover e₃
  -- the picture has exactly one edge
  have hlen : P.length = 1 := by
    rcases Nat.lt_or_ge P.length 1 with h0 | h1
    · exfalso
      have hall : ∀ k k' : Fin (P.length + 1), k = k' := fun k k' ↦ Fin.ext (by omega)
      have hr1 : N.datum.toDTMorphism.r (B k2) = 1 := by
        rw [← hrs, Finset.sum_eq_single k2 (fun j _ hj ↦ absurd (hall j k2) hj) (by simp)]
      rw [← hall k3 k2] at hr1
      have hdeg := (DTMorphism.local_r1_nd2 hcmN hdngN hr1 (hnd2 k3)).2.1
      have hsub : ({M₀.toDTMorphism.edgeMap e₂, M₀.toDTMorphism.edgeMap e₃} :
          Set E(T.contract {t.val})) ⊆ N.side f (B k3).val.1 ∩ W4.edgesAt t u := by
        rintro _ (rfl | rfl)
        · exact ⟨hall k2 k3 ▸ hside e₂ k2 hk2, hat e₂⟩
        · exact ⟨hside e₃ k3 hk3, hat e₃⟩
      have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair hφ] at h2
      have h3 := one_add_ncard_side_le_degree (u := u) N f (B k3).val.1 (hzinc _ (hxy' k3))
      change N.tree.degree (B k3).val.1.val = 2 at hdeg
      omega
    · by_contra hne
      have i0 : 0 < P.length := by omega
      set j0 : Fin P.length := ⟨0, by omega⟩
      set j1 : Fin P.length := ⟨1, by omega⟩
      have hmid : j0.succ = j1.castSucc := Fin.ext rfl
      have hne01 : e₀ j0 ≠ e₀ j1 := fun h' ↦ absurd (congrArg Fin.val (hei h')) (by simp [j0, j1])
      have ha : e₀ j0 ∈ N.datum.graph.ndEdges (B j0.succ).val := ⟨(hlink j0).inc_right, hnd0 j0⟩
      have hb : e₀ j1 ∈ N.datum.graph.ndEdges (B j0.succ).val :=
        ⟨hmid ▸ (hlink j1).inc_left, hnd0 j1⟩
      exact hne01 (hinj _ ha hb (hmap0 j0 j1))
  -- the two vertices, one at `f(e₂)`, the other at `f(e₃)`, on different ends
  set i : Fin P.length := ⟨0, by omega⟩
  have hk01 : ∀ k : Fin (P.length + 1), k = i.castSucc ∨ k = i.succ := fun k ↦ by
    rcases Nat.lt_or_ge k.val 1 with hk' | hk'
    · exact .inl (Fin.ext (by rw [Fin.val_castSucc]; change k.val = 0; omega))
    · exact .inr (Fin.ext (by rw [Fin.val_succ]; change k.val = 0 + 1; have := k.isLt; omega))
  have hne01 : i.castSucc ≠ i.succ := fun h' ↦ absurd (congrArg Fin.val h') (by simp)
  have hinc0 : ∀ k, N.datum.graph.Inc (e₀ i).val (B k).val := fun k ↦ by
    rcases hk01 k with rfl | rfl
    · exact (hlink i).inc_left
    · exact (hlink i).inc_right
  have h23 : gl e₂ ≠ gl e₃ := fun h' ↦ hφ (by rw [hgi h'])
  have hk23 : k2 ≠ k3 := by
    rintro rfl
    have := three_le_ndDegree ⟨hinc0 k2, hnd0 i⟩ ⟨hk2, hgnd e₂⟩ ⟨hk3, hgnd e₃⟩
      (fun h' ↦ hmap0g i e₂ (congrArg _ h')) (fun h' ↦ hmap0g i e₃ (congrArg _ h')) h23
    rw [hnd2] at this
    omega
  have hsum2 : N.datum.toDTMorphism.r (B k2) + N.datum.toDTMorphism.r (B k3) = 1 := by
    have hcover : ∀ k, k = k2 ∨ k = k3 := by
      intro k
      rcases hk01 k with hk | hk <;> rcases hk01 k2 with h2 | h2 <;>
        rcases hk01 k3 with h3 | h3 <;>
        first
          | exact .inl (hk.trans h2.symm)
          | exact .inr (hk.trans h3.symm)
          | exact absurd (h2.trans h3.symm) hk23
    have huniv : (Finset.univ : Finset (Fin (P.length + 1))) = {k2, k3} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hcover k
    rw [← hrs, huniv, Finset.sum_pair hk23]
  -- one edge of `E(w₀)` on each side
  have hside1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1 := by
    have hends' : (B k2).val.1 ≠ (B k3).val.1 := by
      rcases hk01 k2 with h2 | h2 <;> rcases hk01 k3 with h3 | h3
      · exact absurd (h2.trans h3.symm) hk23
      · rw [h2, h3]; exact hends i
      · rw [h2, h3]; exact (hends i).symm
      · exact absurd (h2.trans h3.symm) hk23
    have hI := inc_iff_of_degree_two hw (hat e₂) (hat e₃) hφ
    have hyx : y ≠ x := fun h' ↦ hxy.ne (congrArg Subtype.val h').symm
    rcases hxy' k2 with h2 | h2
    · have h3 : (B k3).val.1 = y := (hxy' k3).resolve_left fun h' ↦ hends' (h2.trans h'.symm)
      have : N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₂} := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hs, hsE⟩
          rcases (hI s).mp hsE with rfl | rfl
          · rfl
          · exact absurd ((hsidex e₃ k3 hk3).mp hs) (by rw [h3]; exact hyx)
        · rintro rfl
          exact ⟨(hsidex e₂ k2 hk2).mpr h2, hat e₂⟩
      rw [this, Set.ncard_singleton]
    · have h3 : (B k3).val.1 = x := (hxy' k3).resolve_right fun h' ↦ hends' (h2.trans h'.symm)
      have : N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₃} := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hs, hsE⟩
          rcases (hI s).mp hsE with rfl | rfl
          · exact absurd ((hsidex e₂ k2 hk2).mp hs) (by rw [h2]; exact hyx)
          · rfl
        · rintro rfl
          exact ⟨(hsidex e₃ k3 hk3).mpr h3, hat e₃⟩
      rw [this, Set.ncard_singleton]
  -- the edge data
  have hlab2 : P.edgeLabel i = ℓ e₂.val := hlb i k2 e₂ (hnd2 k2) (hinc0 k2) hk2
  have hED : P.edgeData = {(P.edgeSize i, P.edgeLabel i)} := P.edgeData_of_length_eq_one hlen
  rcases (show N.datum.toDTMorphism.r (B k2) = 0 ∨ N.datum.toDTMorphism.r (B k2) = 1 by
      have := hrle k2; have := N.datum.toDTMorphism.r_nonneg (B k2); omega) with h0 | h1
  · -- `r = 0` at the vertex of `f(e₂)`: `|e'| = k₂`
    have hsz := (DTMorphism.local_r0_nd2 hcmN hdngN h0 (hnd2 k2)).2.2
    have hs : P.edgeSize i = M₀.edgeIndex e₂.val := by
      rw [← hes i, ← hgsize e₂]
      exact (hsz (e₀ i) ⟨hinc0 k2, hnd0 i⟩).trans (hsz (gl e₂) ⟨hk2, hgnd e₂⟩).symm
    have hD : P.edgeData = {(M₀.edgeIndex e₂.val, ℓ e₂.val)} := by rw [hED, hs, hlab2]
    have hr3 : N.datum.toDTMorphism.r (B k3) = 1 := by omega
    have hXY : ({(M₀.edgeIndex e₂.val, ℓ e₂.val)} : Multiset (ℕ × Fin m)) ≠
        {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)} := by simp
    have hends23 : (B k2).val.1 ≠ (B k3).val.1 := by
      rcases hk01 k2 with h2 | h2 <;> rcases hk01 k3 with h3 | h3
      · exact absurd (h2.trans h3.symm) hk23
      · rw [h2, h3]; exact hends i
      · rw [h2, h3]; exact (hends i).symm
      · exact absurd (h2.trans h3.symm) hk23
    have hz3 := hzinc _ (hxy' k3)
    exact ⟨hside1, .inr hD, B k3, hBc k3, hr3, hz3, fun h' ↦ absurd (hD.symm.trans h') hXY,
      fun h' ↦ absurd ((hsideAt e₂ k2 _ hz3 hk2).mp h') hends23⟩
  · -- `r = 0` at the vertex of `f(e₃)`: `|e'| = k₃ = k₂ + 1`
    have h0 : N.datum.toDTMorphism.r (B k3) = 0 := by omega
    have hsz := (DTMorphism.local_r0_nd2 hcmN hdngN h0 (hnd2 k3)).2.2
    have hs : P.edgeSize i = M₀.edgeIndex e₂.val + 1 := by
      rw [← hk, ← hes i, ← hgsize e₃]
      exact (hsz (e₀ i) ⟨hinc0 k3, hnd0 i⟩).trans (hsz (gl e₃) ⟨hk3, hgnd e₃⟩).symm
    have hD : P.edgeData = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)} := by rw [hED, hs, hlab2]
    exact ⟨hside1, .inl hD, B k2, hBc k2, h1, hzinc _ (hxy' k2), fun _ ↦ hside e₂ k2 hk2,
      fun _ ↦ hD⟩

/-- DV19, §6.7, Case {w2-r1-nd2} (C, Figure 38): the conclusion of `W2.R1.Nd2.picture_mem`
(without its unused `hH`), from `R1.Nd2.picture_pos`. -/
theorem R1.Nd2.picture_cases (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  obtain ⟨h1, h2, -⟩ := R1.Nd2.picture_pos h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ hφ hk N hN f
    hf x hx hP
  rcases h2 with h2 | h2
  exacts [.inl ⟨h1, h2⟩, .inr ⟨h1, h2⟩]

/-- DV19, §6.7, Case {w2-r1-nd3} (C, L4087–4155, Figure 37), with the position of `Ã`. The member
is on `T₂`. If `f(e₁)`, `f(e₂)` meet
one vertex, it is `Ã` (case (r1-nd3)) with one picture edge, to the vertex at `f(e₃)` (case
(r0-nd2)): picture `{(k₃, ℓ₃)}`. Otherwise `Ã` carries `f(e₃)` and two picture edges, to the
vertices at `f(e₁)` and `f(e₂)` (case (r0-nd2)): picture `{(k₁, ℓ₁), (k₂, ℓ₂)}`. So the picture is
`{(k₃, ℓ₃)}` exactly when `Ã` lies over the end that gets `φ₀(e₁) = φ₀(e₂)`. -/
theorem R1.Nd3.picture_pos (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
    (N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
      (P.edgeData = {(M₀.edgeIndex e₃.val, ℓ e₃.val)} ∨
        P.edgeData = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)}) ∧
      ∃ B : V(N.datum.graph), N.limit.ContractsTo N.datum B (f.toGraphIso.vertexEquiv A₀) ∧
        N.datum.toDTMorphism.r B = 1 ∧
        N.tree.Inc N.edge.val (N.datum.toDTMorphism.vertexMap B).val ∧
        (P.edgeData = {(M₀.edgeIndex e₃.val, ℓ e₃.val)} ↔
          M₀.toDTMorphism.edgeMap e₁ ∈ N.side f (N.datum.toDTMorphism.vertexMap B)) := by
  classical
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have : Finite E(N.datum.graph) := by
    have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
    rw [edgeSet_graph]; infer_instance
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₁.prop.2 (hd.2 _ e₁.prop.1)
  obtain ⟨y, B, e₀, gl, hxy, hBi, hei, hgi, hlink, hes, hxy', hends, hndB, h85, hrs, hover,
    hguniq, hsidex, hside, hgsize, hgnd, hnd0, hmapg, hmap0, hmap0g, hcls, hlb, hnolift, -, hBc,
    hsideAt, -, -, -⟩ :=
    fibre_kit h huv hM hg A₀ hA₀ hndA ℓ hℓ N hN f hf x hx hP
  rw [hr] at hrs
  rw [hnd] at h85 hndB
  have hrle : ∀ k, N.datum.toDTMorphism.r (B k) ≤ 1 := fun k ↦ by
    rw [← hrs]
    exact Finset.single_le_sum (fun j _ ↦ N.datum.toDTMorphism.r_nonneg (B j)) (Finset.mem_univ k)
  have hr01 : ∀ k, N.datum.toDTMorphism.r (B k) = 0 ∨ N.datum.toDTMorphism.r (B k) = 1 :=
    fun k ↦ by have := hrle k; have := N.datum.toDTMorphism.r_nonneg (B k); omega
  -- the other vertices have `r = 0`, resp. `nd = 2`
  have hrother : ∀ k k', k ≠ k' → N.datum.toDTMorphism.r (B k) = 1 →
      N.datum.toDTMorphism.r (B k') = 0 := fun k k' hkk' hk ↦ by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k, k'})
      (f := fun j ↦ N.datum.toDTMorphism.r (B j)) fun j _ _ ↦ N.datum.toDTMorphism.r_nonneg _
    rw [Finset.sum_pair hkk', hrs, hk] at this
    have := N.datum.toDTMorphism.r_nonneg (B k')
    omega
  have hndother : ∀ k k', k ≠ k' → N.datum.graph.ndDegree (B k).val = 3 →
      N.datum.graph.ndDegree (B k').val = 2 := fun k k' hkk' hk ↦ by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k, k'})
      (f := fun j ↦ ((N.datum.graph.ndDegree (B j).val : ℤ) - 2)) fun j _ _ ↦ by
        have := (hndB j).1; omega
    rw [Finset.sum_pair hkk', h85, hk] at this
    have := (hndB k').1
    omega
  -- injectivity of the tree map at every vertex but one in case (r1-nd3)
  have hinj : ∀ k, Set.InjOn N.datum.toDTMorphism.edgeMap (N.datum.graph.ndEdges (B k).val) ∨
      (N.datum.toDTMorphism.r (B k) = 1 ∧ N.datum.graph.ndDegree (B k).val = 3) := by
    intro k
    rcases (show N.datum.graph.ndDegree (B k).val = 2 ∨ N.datum.graph.ndDegree (B k).val = 3 by
        have := hndB k; omega) with h2 | h3 <;> rcases hr01 k with h0 | h1
    · exact .inl (DTMorphism.local_r0_nd2 hcmN hdngN h0 h2).1
    · exact .inl (DTMorphism.local_r1_nd2 hcmN hdngN h1 h2).1
    · exact .inl (DTMorphism.local_r0_nd3 hcmN hdngN h0 h3).1
    · exact .inr ⟨h1, h3⟩
  have hzinc : ∀ z : V(N.tree), z = x ∨ z = y → N.tree.Inc N.edge.val z.val := by
    rintro z (rfl | rfl)
    · exact hx
    · exact hxy.inc_right
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  have hI := inc_iff_of_degree_two hw (hat e₂) (hat e₃) hφ.2
  have hyx : y ≠ x := fun h' ↦ hxy.ne (congrArg Subtype.val h').symm
  -- lifts with the same target sit over the same end
  have hsameEnd : ∀ (ε ε' : M₀.graph.ndEdges A₀.val) (k k' : Fin (P.length + 1)),
      M₀.toDTMorphism.edgeMap ε = M₀.toDTMorphism.edgeMap ε' →
      N.datum.graph.Inc (gl ε).val (B k).val → N.datum.graph.Inc (gl ε').val (B k').val →
      (B k).val.1 = (B k').val.1 := by
    intro ε ε' k k' hεε' hk hk'
    have h1 := hsidex ε k hk
    have h2 := hsidex ε' k' hk'
    rw [hεε'] at h1
    rcases hxy' k with hk1 | hk1 <;> rcases hxy' k' with hk2 | hk2
    · rw [hk1, hk2]
    · exact absurd (h2.mp (h1.mpr hk1)) (by rw [hk2]; exact hyx)
    · exact absurd (h1.mp (h2.mpr hk2)) (by rw [hk1]; exact hyx)
    · rw [hk1, hk2]
  -- a side count of one, from a lift of each target on different ends
  have hside1 : ∀ ka kb : Fin (P.length + 1), N.datum.graph.Inc (gl e₂).val (B ka).val →
      N.datum.graph.Inc (gl e₃).val (B kb).val → (B ka).val.1 ≠ (B kb).val.1 →
      (N.side f x ∩ W4.edgesAt t u).ncard = 1 := by
    intro ka kb hka hkb hab
    rcases hxy' ka with h2 | h2
    · have h3 : (B kb).val.1 = y := (hxy' kb).resolve_left fun h' ↦ hab (h2.trans h'.symm)
      have : N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₂} := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hs, hsE⟩
          rcases (hI s).mp hsE with rfl | rfl
          · rfl
          · exact absurd ((hsidex e₃ kb hkb).mp hs) (by rw [h3]; exact hyx)
        · rintro rfl
          exact ⟨(hsidex e₂ ka hka).mpr h2, hat e₂⟩
      rw [this, Set.ncard_singleton]
    · have h3 : (B kb).val.1 = x := (hxy' kb).resolve_right fun h' ↦ hab (h2.trans h'.symm)
      have : N.side f x ∩ W4.edgesAt t u = {M₀.toDTMorphism.edgeMap e₃} := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hs, hsE⟩
          rcases (hI s).mp hsE with rfl | rfl
          · exact absurd ((hsidex e₂ ka hka).mp hs) (by rw [h2]; exact hyx)
          · rfl
        · rintro rfl
          exact ⟨(hsidex e₃ kb hkb).mpr h3, hat e₃⟩
      rw [this, Set.ncard_singleton]
  have hpic := inc_path_iff hBi hlink
  have h12g : gl e₁ ≠ gl e₂ := fun h' ↦ he.1 (hgi h')
  have h13g : gl e₁ ≠ gl e₃ := fun h' ↦ he.2.1 (hgi h')
  have h23g : gl e₂ ≠ gl e₃ := fun h' ↦ he.2.2 (hgi h')
  have hmap12 := (hmapg e₁ e₂).mp hφ.1
  have hmap23 : N.datum.toDTMorphism.edgeMap (gl e₂) ≠ N.datum.toDTMorphism.edgeMap (gl e₃) :=
    fun h' ↦ hφ.2 ((hmapg e₂ e₃).mpr h')
  obtain ⟨k1, hk1⟩ := hover e₁
  obtain ⟨k2, hk2⟩ := hover e₂
  obtain ⟨k3, hk3⟩ := hover e₃
  have hεall : ∀ ε : M₀.graph.ndEdges A₀.val, ε = e₁ ∨ ε = e₂ ∨ ε = e₃ :=
    eq_or_eq_or_eq_of_ncard_eq_three (by rw [← ndDegree_eq_ncard_ndEdges, hnd]) he.1 he.2.1 he.2.2
  -- the vertex of a lift
  have hlift : ∀ ε k, N.datum.graph.Inc (gl ε).val (B k).val →
      (ε = e₁ ∧ k = k1) ∨ (ε = e₂ ∧ k = k2) ∨ (ε = e₃ ∧ k = k3) := by
    intro ε k hk
    rcases hεall ε with rfl | rfl | rfl
    · exact .inl ⟨rfl, hguniq _ k k1 hk hk1⟩
    · exact .inr (.inl ⟨rfl, hguniq _ k k2 hk hk2⟩)
    · exact .inr (.inr ⟨rfl, hguniq _ k k3 hk hk3⟩)
  -- the degree of an end with both edges of `E(w₀)`
  have hdeg3 : ∀ k k', (B k).val.1 = (B k').val.1 → N.datum.graph.Inc (gl e₂).val (B k).val →
      N.datum.graph.Inc (gl e₃).val (B k').val → 3 ≤ N.tree.degree (B k).val.1.val := by
    intro k k' hkk' hk hk'
    have hsub : ({M₀.toDTMorphism.edgeMap e₂, M₀.toDTMorphism.edgeMap e₃} :
        Set E(T.contract {t.val})) ⊆ N.side f (B k).val.1 ∩ W4.edgesAt t u := by
      rintro _ (rfl | rfl)
      · exact ⟨hside e₂ k hk, hat e₂⟩
      · exact ⟨hkk' ▸ hside e₃ k' hk', hat e₃⟩
    have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hφ.2] at h2
    have h3 := one_add_ncard_side_le_degree (u := u) N f (B k).val.1 (hzinc _ (hxy' k))
    omega
  by_cases h12 : k1 = k2
  · -- `f(e₁)`, `f(e₂)` at one vertex `Ã`, in case (r1-nd3), with one picture edge
    rw [← h12] at hk2
    have hnot : ¬ Set.InjOn N.datum.toDTMorphism.edgeMap (N.datum.graph.ndEdges (B k1).val) :=
      fun hinj' ↦ h12g (hinj' ⟨hk1, hgnd e₁⟩ ⟨hk2, hgnd e₂⟩ hmap12)
    obtain ⟨hr1, hnd3⟩ := (hinj k1).resolve_left hnot
    obtain ⟨-, -, -, -, -, -, -, -, -, hdeg, -⟩ := DTMorphism.local_r1_nd3 hcmN hdngN hr1 hnd3
    have hk31 : k3 ≠ k1 := by
      rintro rfl
      have := hdeg3 k3 k3 rfl hk2 hk3
      change N.tree.degree (B k3).val.1.val = 2 at hdeg
      omega
    have hcover : ∀ k, k = k1 ∨ k = k3 := by
      intro k
      by_contra hk
      push Not at hk
      have hnd2 := hndother k1 k (Ne.symm hk.1) hnd3
      have hr0 := hrother k1 k (Ne.symm hk.1) hr1
      have hinjk := (DTMorphism.local_r0_nd2 hcmN hdngN hr0 hnd2).1
      have hnt : (N.datum.graph.ndEdges (B k).val).Nontrivial :=
        Set.one_lt_ncard_iff_nontrivial.mp (by rw [← ndDegree_eq_ncard_ndEdges]; omega)
      obtain ⟨p, hp, q, hq, hpq⟩ := hnt
      have hpic' : ∀ z ∈ N.datum.graph.ndEdges (B k).val, ∃ i, z = e₀ i := by
        intro z hz
        rcases hcls k z hz with hzi | ⟨ε, rfl⟩
        · exact hzi
        · rcases hlift ε k hz.1 with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
          · exact absurd h' hk.1
          · exact absurd (h'.trans h12.symm) hk.1
          · exact absurd h' hk.2
      obtain ⟨i, rfl⟩ := hpic' p hp
      obtain ⟨i', rfl⟩ := hpic' q hq
      exact hpq (hinjk hp hq (hmap0 i i'))
    have hlen : P.length = 1 := by
      rcases Nat.lt_or_ge P.length 1 with h0 | h1
      · exact absurd (Fin.ext (by omega) : k3 = k1) hk31
      · by_contra hne
        have h0' := hcover ⟨0, by omega⟩
        have h1' := hcover ⟨1, by omega⟩
        have h2' := hcover ⟨2, by omega⟩
        rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
        all_goals first
          | exact absurd (congrArg Fin.val (h0'.trans h1'.symm)) (by simp)
          | exact absurd (congrArg Fin.val (h0'.trans h2'.symm)) (by simp)
          | exact absurd (congrArg Fin.val (h1'.trans h2'.symm)) (by simp)
    set i : Fin P.length := ⟨0, by omega⟩
    have hk01 : ∀ k : Fin (P.length + 1), k = i.castSucc ∨ k = i.succ := fun k ↦ by
      rcases Nat.lt_or_ge k.val 1 with hk' | hk'
      · exact .inl (Fin.ext (by rw [Fin.val_castSucc]; change k.val = 0; omega))
      · exact .inr (Fin.ext (by rw [Fin.val_succ]; change k.val = 0 + 1; have := k.isLt; omega))
    have hinc0 : ∀ k, N.datum.graph.Inc (e₀ i).val (B k).val := fun k ↦
      (hpic i k).mpr (hk01 k)
    have hends13 : (B k1).val.1 ≠ (B k3).val.1 := by
      rcases hk01 k1 with h1 | h1 <;> rcases hk01 k3 with h3 | h3
      · exact absurd (h3.trans h1.symm) hk31
      · rw [h1, h3]; exact hends i
      · rw [h1, h3]; exact (hends i).symm
      · exact absurd (h3.trans h1.symm) hk31
    have hr03 := hrother k1 k3 (Ne.symm hk31) hr1
    have hnd23 := hndother k1 k3 (Ne.symm hk31) hnd3
    have hsz := (DTMorphism.local_r0_nd2 hcmN hdngN hr03 hnd23).2.2
    have hs : P.edgeSize i = M₀.edgeIndex e₃.val := by
      rw [← hes i, ← hgsize e₃]
      exact (hsz (e₀ i) ⟨hinc0 k3, hnd0 i⟩).trans (hsz (gl e₃) ⟨hk3, hgnd e₃⟩).symm
    have hl : P.edgeLabel i = ℓ e₃.val := hlb i k3 e₃ hnd23 (hinc0 k3) hk3
    have hD : P.edgeData = {(M₀.edgeIndex e₃.val, ℓ e₃.val)} := by
      rw [P.edgeData_of_length_eq_one hlen]
      exact congrArg _ (Prod.ext hs hl)
    exact ⟨hside1 k1 k3 hk2 hk3 hends13, .inl hD, B k1, hBc k1, hr1, hzinc _ (hxy' k1),
      fun _ ↦ hside e₁ k1 hk1, fun _ ↦ hD⟩
  · -- `f(e₁)`, `f(e₂)` at different vertices: the vertex with `nd = 3` is `Ã`
    obtain ⟨ks, hks⟩ : ∃ k, N.datum.graph.ndDegree (B k).val = 3 := by
      by_contra hno
      push Not at hno
      have : ∑ k, ((N.datum.graph.ndDegree (B k).val : ℤ) - 2) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by have := hndB k; have := hno k; omega
      omega
    -- the three edges at `B ks`
    have hthree : ∀ (p q r' : E(N.datum.graph)), N.datum.graph.ndEdges (B ks).val = {p, q, r'} →
        p ≠ q → p ≠ r' → q ≠ r' → ∀ z, z = p ∨ z = q ∨ z = r' →
          z ∈ N.datum.graph.ndEdges (B ks).val := by
      intro p q r' hS _ _ _ z hz
      rw [hS]
      rcases hz with rfl | rfl | rfl <;> simp
    rcases hr01 ks with h0 | h1
    · -- (r0-nd3) at `B ks` is impossible: it would carry a picture edge, an edge over `α` and
      -- `f(e₃)`, so the other end of the picture edge has no lift and `r ≥ 2`
      exfalso
      obtain ⟨hinjs, -, -⟩ := DTMorphism.local_r0_nd3 hcmN hdngN h0 hks
      rw [ndDegree_eq_ncard_ndEdges, Set.ncard_eq_three] at hks
      obtain ⟨p, q, r', hpq, hpr, hqr, hS⟩ := hks
      have hmem := hthree p q r' hS hpq hpr hqr
      -- the edge maps of `p, q, r'` are different: one picture edge, one lift over `α`, `f(e₃)`
      have hne : ∀ z z', z ∈ N.datum.graph.ndEdges (B ks).val →
          z' ∈ N.datum.graph.ndEdges (B ks).val → z ≠ z' →
          N.datum.toDTMorphism.edgeMap z ≠ N.datum.toDTMorphism.edgeMap z' :=
        fun z z' hz hz' hzz' h' ↦ hzz' (hinjs hz hz' h')
      -- some picture edge `e₀ i` at `B ks`, and `f(e₃)` at `B ks`
      obtain ⟨i, hi⟩ : ∃ i, N.datum.graph.Inc (e₀ i).val (B ks).val := by
        by_contra hno
        push Not at hno
        have hl : ∀ z ∈ N.datum.graph.ndEdges (B ks).val, ∃ ε, z = gl ε := fun z hz ↦
          (hcls ks z hz).resolve_left fun ⟨i, hi⟩ ↦ hno i (hi ▸ hz.1)
        obtain ⟨εp, rfl⟩ := hl p (hmem p (.inl rfl))
        obtain ⟨εq, rfl⟩ := hl q (hmem q (.inr (.inl rfl)))
        obtain ⟨εr, rfl⟩ := hl r' (hmem r' (.inr (.inr rfl)))
        -- three lifts at one vertex: two of them are over `α`
        rcases hεall εp with rfl | rfl | rfl <;> rcases hεall εq with rfl | rfl | rfl <;>
          rcases hεall εr with rfl | rfl | rfl
        all_goals first
          | exact hpq rfl | exact hpr rfl | exact hqr rfl
          | exact hne _ _ (hmem _ (.inl rfl)) (hmem _ (.inr (.inl rfl))) hpq hmap12
          | exact hne _ _ (hmem _ (.inr (.inl rfl))) (hmem _ (.inl rfl)) hpq.symm hmap12
          | exact hne _ _ (hmem _ (.inl rfl)) (hmem _ (.inr (.inr rfl))) hpr hmap12
          | exact hne _ _ (hmem _ (.inr (.inr rfl))) (hmem _ (.inl rfl)) hpr.symm hmap12
          | exact hne _ _ (hmem _ (.inr (.inl rfl))) (hmem _ (.inr (.inr rfl))) hqr hmap12
          | exact hne _ _ (hmem _ (.inr (.inr rfl))) (hmem _ (.inr (.inl rfl))) hqr.symm hmap12
      -- the three edge maps at `B ks` are those of a picture edge, of `f(e₁)` and of `f(e₃)`
      set vP := N.datum.toDTMorphism.edgeMap (e₀ i)
      set vA := N.datum.toDTMorphism.edgeMap (gl e₁)
      set vB := N.datum.toDTMorphism.edgeMap (gl e₃)
      have hval : ∀ z ∈ N.datum.graph.ndEdges (B ks).val,
          N.datum.toDTMorphism.edgeMap z = vP ∨ N.datum.toDTMorphism.edgeMap z = vA ∨
            (N.datum.toDTMorphism.edgeMap z = vB ∧ z = gl e₃) := by
        intro z hz
        rcases hcls ks z hz with ⟨i', rfl⟩ | ⟨ε, rfl⟩
        · exact .inl (hmap0 i' i)
        · rcases hεall ε with rfl | rfl | rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inl hmap12.symm)
          · exact .inr (.inr ⟨rfl, rfl⟩)
      have hcard3 : ({N.datum.toDTMorphism.edgeMap p, N.datum.toDTMorphism.edgeMap q,
          N.datum.toDTMorphism.edgeMap r'} : Finset E(N.tree)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne p q (hmem p (.inl rfl)) (hmem q (.inr (.inl rfl))) hpq,
              hne p r' (hmem p (.inl rfl)) (hmem r' (.inr (.inr rfl))) hpr⟩),
          Finset.card_pair (hne q r' (hmem q (.inr (.inl rfl))) (hmem r' (.inr (.inr rfl))) hqr)]
      have himg : ({N.datum.toDTMorphism.edgeMap p, N.datum.toDTMorphism.edgeMap q,
          N.datum.toDTMorphism.edgeMap r'} : Finset E(N.tree)) = {vP, vA, vB} := by
        refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl
          · rcases hval p (hmem p (.inl rfl)) with h' | h' | ⟨h', -⟩ <;> simp [h']
          · rcases hval q (hmem q (.inr (.inl rfl))) with h' | h' | ⟨h', -⟩ <;> simp [h']
          · rcases hval r' (hmem r' (.inr (.inr rfl))) with h' | h' | ⟨h', -⟩ <;> simp [h']
        · rw [hcard3]
          exact Finset.card_le_three
      -- so `f(e₃)` and `f(e₁)` or `f(e₂)` meet `B ks`
      have hB : vB ∈ ({N.datum.toDTMorphism.edgeMap p, N.datum.toDTMorphism.edgeMap q,
          N.datum.toDTMorphism.edgeMap r'} : Finset E(N.tree)) := by rw [himg]; simp
      have hA : vA ∈ ({N.datum.toDTMorphism.edgeMap p, N.datum.toDTMorphism.edgeMap q,
          N.datum.toDTMorphism.edgeMap r'} : Finset E(N.tree)) := by rw [himg]; simp
      have hpicne : ∀ z ∈ N.datum.graph.ndEdges (B ks).val, N.datum.toDTMorphism.edgeMap z = vB →
          z = gl e₃ := fun z hz h' ↦ by
        rcases hval z hz with h'' | h'' | ⟨-, h''⟩
        · exact absurd (h''.symm.trans h') (hmap0g i e₃)
        · exact absurd (hmap12.symm.trans (h''.symm.trans h')) hmap23
        · exact h''
      obtain ⟨zB, hzB, hzBv⟩ : ∃ z ∈ N.datum.graph.ndEdges (B ks).val,
          N.datum.toDTMorphism.edgeMap z = vB := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hB
        rcases hB with h' | h' | h'
        exacts [⟨p, hmem p (.inl rfl), h'.symm⟩, ⟨q, hmem q (.inr (.inl rfl)), h'.symm⟩,
          ⟨r', hmem r' (.inr (.inr rfl)), h'.symm⟩]
      obtain ⟨zA, hzA, hzAv⟩ : ∃ z ∈ N.datum.graph.ndEdges (B ks).val,
          N.datum.toDTMorphism.edgeMap z = vA := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with h' | h' | h'
        exacts [⟨p, hmem p (.inl rfl), h'.symm⟩, ⟨q, hmem q (.inr (.inl rfl)), h'.symm⟩,
          ⟨r', hmem r' (.inr (.inr rfl)), h'.symm⟩]
      have h3s : N.datum.graph.Inc (gl e₃).val (B ks).val := (hpicne zB hzB hzBv) ▸ hzB.1
      -- an edge over `α` at `B ks`: `f(e₁)` or `f(e₂)`
      obtain ⟨εA, hεA, hεAa⟩ : ∃ εA : M₀.graph.ndEdges A₀.val,
          N.datum.graph.Inc (gl εA).val (B ks).val ∧
            M₀.toDTMorphism.edgeMap εA = M₀.toDTMorphism.edgeMap e₂ := by
        rcases hcls ks zA hzA with ⟨i', rfl⟩ | ⟨ε, rfl⟩
        · exact absurd ((hmap0 i' i).symm.trans hzAv) (hmap0g i e₁)
        · rcases hεall ε with rfl | rfl | rfl
          · exact ⟨_, hzA.1, hφ.1⟩
          · exact ⟨_, hzA.1, rfl⟩
          · exact absurd (hmap12.symm.trans hzAv.symm) hmap23
      -- both edges at `w₀` on the side of `B ks`, none on the other side
      have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
      have hadd := ncard_side_add_two h huv hcmM hg hw N hcmN f hxy
      have h2s : 2 ≤ (N.side f (B ks).val.1 ∩ W4.edgesAt t u).ncard := by
        have hsub : ({M₀.toDTMorphism.edgeMap e₂, M₀.toDTMorphism.edgeMap e₃} :
            Set E(T.contract {t.val})) ⊆ N.side f (B ks).val.1 ∩ W4.edgesAt t u := by
          rintro _ (rfl | rfl)
          · exact ⟨hεAa ▸ hside εA ks hεA, hat e₂⟩
          · exact ⟨hside e₃ ks h3s, hat e₃⟩
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rwa [Set.ncard_pair hφ.2] at this
      -- the other end of the picture edge `e₀ i` has no lift
      obtain ⟨k', hk'ne, hk'i⟩ : ∃ k', (B k').val.1 ≠ (B ks).val.1 ∧
          N.datum.graph.Inc (e₀ i).val (B k').val := by
        rcases (hpic i ks).mp hi with h' | h'
        · exact ⟨i.succ, by rw [h']; exact (hends i).symm, (hlink i).inc_right⟩
        · exact ⟨i.castSucc, by rw [h']; exact hends i, (hlink i).inc_left⟩
      have h0' : (N.side f (B k').val.1 ∩ W4.edgesAt t u).ncard = 0 := by
        rcases hxy' ks with hs | hs <;> rcases hxy' k' with hs' | hs'
        · exact absurd (hs'.trans hs.symm) hk'ne
        · rw [hs] at h2s; rw [hs']; omega
        · rw [hs] at h2s; rw [hs']; omega
        · exact absurd (hs'.trans hs.symm) hk'ne
      have hnol : ∀ ε : M₀.graph.ndEdges A₀.val, ¬ N.datum.graph.Inc (gl ε).val (B k').val :=
        fun ε hε ↦ by
          rw [Set.ncard_eq_zero (Set.toFinite _)] at h0'
          exact (Set.eq_empty_iff_forall_notMem.mp h0') _ ⟨hside ε k' hε, hat ε⟩
      have := hnolift k' hnol
      have := hrle k'
      omega
    · -- (r1-nd3) at `B ks`: two picture edges and one lift
      obtain ⟨x₁, x₂, x₃, hS, h12', h13', h23', hm12, hm13, -, hsz12, hsz3⟩ :=
        DTMorphism.local_r1_nd3 hcmN hdngN h1 hks
      have hmem : ∀ z, z = x₁ ∨ z = x₂ ∨ z = x₃ → z ∈ N.datum.graph.ndEdges (B ks).val := by
        intro z hz
        rw [hS]
        rcases hz with rfl | rfl | rfl <;> simp
      -- `x₁`, `x₂` are picture edges: two lifts over `α` at `B ks` would give `k1 = k2`
      have hpicx : ∀ z z', z ≠ z' → z ∈ N.datum.graph.ndEdges (B ks).val →
          z' ∈ N.datum.graph.ndEdges (B ks).val →
          N.datum.toDTMorphism.edgeMap z = N.datum.toDTMorphism.edgeMap z' → ∃ i, z = e₀ i := by
        intro z z' hzz' hz hz' hm
        rcases hcls ks z hz with hzi | ⟨ε, rfl⟩
        · exact hzi
        · exfalso
          rcases hcls ks z' hz' with ⟨i', rfl⟩ | ⟨ε', rfl⟩
          · exact hmap0g i' ε hm.symm
          · have hεε' : ε ≠ ε' := fun h' ↦ hzz' (h' ▸ rfl)
            have hφεε' := (hmapg ε ε').mpr hm
            have hφ3 : ∀ ε'' : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε'' =
                M₀.toDTMorphism.edgeMap e₃ → ε'' = e₃ := fun ε'' h'' ↦ by
              rcases hεall ε'' with rfl | rfl | rfl
              · exact absurd (hφ.1.symm.trans h'') hφ.2
              · exact absurd h'' hφ.2
              · rfl
            rcases hlift ε ks hz.1 with ⟨hε, hk⟩ | ⟨hε, hk⟩ | ⟨hε, -⟩
            · rcases hlift ε' ks hz'.1 with ⟨hε', -⟩ | ⟨-, hk'⟩ | ⟨hε', -⟩
              · exact hεε' (hε.trans hε'.symm)
              · exact h12 (hk.symm.trans hk')
              · exact hεε' ((hφ3 ε (hφεε'.trans (hε' ▸ rfl))).trans hε'.symm)
            · rcases hlift ε' ks hz'.1 with ⟨-, hk'⟩ | ⟨hε', -⟩ | ⟨hε', -⟩
              · exact h12 (hk'.symm.trans hk)
              · exact hεε' (hε.trans hε'.symm)
              · exact hεε' ((hφ3 ε (hφεε'.trans (hε' ▸ rfl))).trans hε'.symm)
            · exact hεε' (hε.trans (hφ3 ε' (hφεε'.symm.trans (hε ▸ rfl))).symm)
      obtain ⟨i₁, rfl⟩ := hpicx x₁ x₂ h12' (hmem _ (.inl rfl)) (hmem _ (.inr (.inl rfl))) hm12
      obtain ⟨i₂, rfl⟩ := hpicx x₂ (e₀ i₁) (Ne.symm h12') (hmem _ (.inr (.inl rfl)))
        (hmem _ (.inl rfl)) hm12.symm
      -- `x₃` is a lift
      obtain ⟨εs, rfl⟩ : ∃ ε, x₃ = gl ε := by
        rcases hcls ks x₃ (hmem _ (.inr (.inr rfl))) with ⟨i₃, rfl⟩ | hε
        · exact absurd (hmap0 i₁ i₃) hm13
        · exact hε
      have hi12 : i₁ ≠ i₂ := fun h' ↦ h12' (h' ▸ rfl)
      -- the other vertices: `nd = 2`, `r = 0`, at most one picture edge
      have hother : ∀ k, k ≠ ks → ∀ i i', N.datum.graph.Inc (e₀ i).val (B k).val →
          N.datum.graph.Inc (e₀ i').val (B k).val → i = i' := by
        intro k hk i i' hi hi'
        have hinjk := (DTMorphism.local_r0_nd2 hcmN hdngN (hrother ks k (Ne.symm hk) h1)
          (hndother ks k (Ne.symm hk) hks)).1
        exact hei (hinjk ⟨hi, hnd0 i⟩ ⟨hi', hnd0 i'⟩ (hmap0 i i'))
      -- so the path has two edges, with `B ks` in the middle
      have hlen : P.length = 2 := by
        rcases Nat.lt_or_ge P.length 2 with hl | hl
        · exact absurd (Fin.ext (by omega) : i₁ = i₂) hi12
        · by_contra hne
          set c1 : Fin (P.length + 1) := ⟨1, by omega⟩
          set c2 : Fin (P.length + 1) := ⟨2, by omega⟩
          have hinc : ∀ (c : Fin (P.length + 1)) (j j' : Fin P.length), c = j.succ →
              c = j'.castSucc → j ≠ j' → c ≠ ks → False := fun c j j' hj hj' hjj' hc ↦
            hjj' (hother c hc j j' ((hpic j c).mpr (.inr hj)) ((hpic j' c).mpr (.inl hj')))
          by_cases hc1 : c1 = ks
          · exact hinc c2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.ext rfl) (Fin.ext rfl)
              (by simp [Fin.ext_iff]) (fun h' ↦ absurd (congrArg Fin.val (h'.trans hc1.symm))
                (by simp [c1, c2]))
          · exact hinc c1 ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ext rfl) (Fin.ext rfl)
              (by simp [Fin.ext_iff]) hc1
      -- name the vertices and edges of the path
      set j0 : Fin P.length := ⟨0, by omega⟩
      set j1 : Fin P.length := ⟨1, by omega⟩
      set v0 : Fin (P.length + 1) := ⟨0, by omega⟩
      set v1 : Fin (P.length + 1) := ⟨1, by omega⟩
      set v2 : Fin (P.length + 1) := ⟨2, by omega⟩
      have hv : ∀ k : Fin (P.length + 1), k = v0 ∨ k = v1 ∨ k = v2 := fun k ↦ by
        rcases Nat.lt_or_ge k.val 1 with h' | h'
        · exact .inl (Fin.ext (show k.val = 0 by omega))
        · rcases Nat.lt_or_ge k.val 2 with h'' | h''
          · exact .inr (.inl (Fin.ext (show k.val = 1 by omega)))
          · exact .inr (.inr (Fin.ext (show k.val = 2 by have := k.isLt; omega)))
      have hj : ∀ j : Fin P.length, j = j0 ∨ j = j1 := fun j ↦ by
        rcases Nat.lt_or_ge j.val 1 with h' | h'
        · exact .inl (Fin.ext (show j.val = 0 by omega))
        · exact .inr (Fin.ext (show j.val = 1 by have := j.isLt; omega))
      have h00 : j0.castSucc = v0 := Fin.ext rfl
      have h01 : j0.succ = v1 := Fin.ext rfl
      have h10 : j1.castSucc = v1 := Fin.ext rfl
      have h11 : j1.succ = v2 := Fin.ext rfl
      have hv01 : v0 ≠ v1 := by simp [v0, v1, Fin.ext_iff]
      have hv02 : v0 ≠ v2 := by simp [v0, v2, Fin.ext_iff]
      have hv12 : v1 ≠ v2 := by simp [v1, v2, Fin.ext_iff]
      have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
      -- `B ks` meets both edges, so it is `v1`
      have hks1 : ks = v1 := by
        have hA := (hpic i₁ ks).mp (hmem _ (.inl rfl)).1
        have hB := (hpic i₂ ks).mp (hmem _ (.inr (.inl rfl))).1
        rcases hj i₁ with h₁ | h₁ <;> rcases hj i₂ with h₂ | h₂
        · exact absurd (h₁.trans h₂.symm) hi12
        · rw [h₁, h00, h01] at hA; rw [h₂, h10, h11] at hB
          rcases hA with hA | hA <;> rcases hB with hB | hB
          · exact absurd (hA.symm.trans hB) hv01
          · exact absurd (hA.symm.trans hB) hv02
          · exact hA
          · exact hA
        · rw [h₁, h10, h11] at hA; rw [h₂, h00, h01] at hB
          rcases hA with hA | hA <;> rcases hB with hB | hB
          · exact hA
          · exact hA
          · exact absurd (hB.symm.trans hA) hv02
          · exact absurd (hB.symm.trans hA) hv12
        · exact absurd (h₁.trans h₂.symm) hi12
      clear hthree hpicx
      rw [hks1] at hks h1 hS hmem hother
      -- the edges at the leaves of the path
      have hinc0 : N.datum.graph.Inc (e₀ j0).val (B v0).val := h00 ▸ (hlink j0).inc_left
      have hinc2 : N.datum.graph.Inc (e₀ j1).val (B v2).val := h11 ▸ (hlink j1).inc_right
      -- the lifts: `f(e₁)`, `f(e₂)` on the leaves, `f(e₃)` in the middle
      have hk1v : k1 ≠ v1 := by
        intro h'
        rw [h'] at hk1
        have hk2' : k2 = v0 ∨ k2 = v2 := by
          rcases hv k2 with h4 | h4 | h4
          · exact .inl h4
          · exact absurd (h'.trans h4.symm) h12
          · exact .inr h4
        have := hsameEnd e₁ e₂ v1 k2 hφ.1 hk1 hk2
        rcases hk2' with rfl | rfl
        · rw [← h00, ← h01] at this; exact hends j0 this.symm
        · rw [← h10, ← h11] at this; exact hends j1 this
      have hk2v : k2 ≠ v1 := by
        intro h'
        rw [h'] at hk2
        have hk1' : k1 = v0 ∨ k1 = v2 := by
          rcases hv k1 with h4 | h4 | h4
          · exact .inl h4
          · exact absurd h4 hk1v
          · exact .inr h4
        have := hsameEnd e₁ e₂ k1 v1 hφ.1 hk1 hk2
        rcases hk1' with rfl | rfl
        · rw [← h00, ← h01] at this; exact hends j0 this
        · rw [← h10, ← h11] at this; exact hends j1 this.symm
      have hleaf : ∀ k, k ≠ v1 → ∀ j, N.datum.graph.Inc (e₀ j).val (B k).val →
          N.datum.graph.Inc (gl e₃).val (B k).val → ∀ ε, ε ≠ e₃ →
            N.datum.graph.Inc (gl ε).val (B k).val → False := by
        intro k hk j hjk h3k ε hε hεk
        have := three_le_ndDegree ⟨hjk, hnd0 j⟩ ⟨h3k, hgnd e₃⟩ ⟨hεk, hgnd ε⟩
          (fun h' ↦ hmap0g j e₃ (congrArg _ h')) (fun h' ↦ hmap0g j ε (congrArg _ h'))
          (fun h' ↦ hε (hgi h').symm)
        rw [hndother v1 k (Ne.symm hk) hks] at this
        omega
      have hk3v : k3 = v1 := by
        rcases hv k3 with h' | h' | h'
        · exfalso
          rcases hv k1 with h4 | h4 | h4
          · exact hleaf v0 hv01 j0 hinc0 (h' ▸ hk3) e₁ he.2.1 (h4 ▸ hk1)
          · exact hk1v h4
          · rcases hv k2 with h5 | h5 | h5
            · exact hleaf v0 hv01 j0 hinc0 (h' ▸ hk3) e₂ he.2.2 (h5 ▸ hk2)
            · exact hk2v h5
            · exact h12 (h4.trans h5.symm)
        · exact h'
        · exfalso
          rcases hv k1 with h4 | h4 | h4
          · rcases hv k2 with h5 | h5 | h5
            · exact h12 (h4.trans h5.symm)
            · exact hk2v h5
            · exact hleaf v2 hv12.symm j1 hinc2 (h' ▸ hk3) e₂ he.2.2 (h5 ▸ hk2)
          · exact hk1v h4
          · exact hleaf v2 hv12.symm j1 hinc2 (h' ▸ hk3) e₁ he.2.1 (h4 ▸ hk1)
      -- the leaves: `r = 0`, `nd = 2`, one picture edge and one lift, of the same size
      have hleafdata : ∀ (k : Fin (P.length + 1)) (j : Fin P.length) (ε : M₀.graph.ndEdges A₀.val),
          k ≠ v1 → N.datum.graph.Inc (e₀ j).val (B k).val → N.datum.graph.Inc (gl ε).val (B k).val →
          (P.edgeSize j, P.edgeLabel j) = (M₀.edgeIndex ε.val, ℓ ε.val) := by
        intro k j ε hk hjk hεk
        have hnd2 := hndother v1 k (Ne.symm hk) hks
        have hsz := (DTMorphism.local_r0_nd2 hcmN hdngN (hrother v1 k (Ne.symm hk) h1) hnd2).2.2
        refine Prod.ext ?_ (hlb j k ε hnd2 hjk hεk)
        rw [← hes j, ← hgsize ε]
        exact (hsz (e₀ j) ⟨hjk, hnd0 j⟩).trans (hsz (gl ε) ⟨hεk, hgnd ε⟩).symm
      have hED := P.edgeData_of_length_eq_two hlen
      have hne0 : (B v0).val.1 ≠ (B v1).val.1 := by rw [← h00, ← h01]; exact hends j0
      have hne2 : (B v2).val.1 ≠ (B v1).val.1 := by rw [← h10, ← h11]; exact (hends j1).symm
      have hsd : (N.side f x ∩ W4.edgesAt t u).ncard = 1 := by
        rcases hv k2 with h' | h' | h'
        · exact hside1 k2 k3 hk2 hk3 (by rw [h', hk3v]; exact hne0)
        · exact absurd h' hk2v
        · exact hside1 k2 k3 hk2 hk3 (by rw [h', hk3v]; exact hne2)
      have hD : P.edgeData =
          {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)} := by
        rw [hED]
        change ({(P.edgeSize j0, P.edgeLabel j0), (P.edgeSize j1, P.edgeLabel j1)} :
          Multiset _) = _
        rcases hv k1 with h₁ | h₁ | h₁
        · rcases hv k2 with h₂ | h₂ | h₂
          · exact absurd (h₁.trans h₂.symm) h12
          · exact absurd h₂ hk2v
          · rw [hleafdata v0 j0 e₁ hv01 hinc0 (h₁ ▸ hk1),
              hleafdata v2 j1 e₂ hv12.symm hinc2 (h₂ ▸ hk2)]
        · exact absurd h₁ hk1v
        · rcases hv k2 with h₂ | h₂ | h₂
          · rw [hleafdata v0 j0 e₂ hv01 hinc0 (h₂ ▸ hk2),
              hleafdata v2 j1 e₁ hv12.symm hinc2 (h₁ ▸ hk1)]
            exact Multiset.pair_comm _ _
          · exact absurd h₂ hk2v
          · exact absurd (h₁.trans h₂.symm) h12
      have hXY : ({(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)} :
          Multiset (ℕ × Fin m)) ≠ {(M₀.edgeIndex e₃.val, ℓ e₃.val)} := fun h' ↦ by
        have := congrArg Multiset.card h'
        simp at this
      have hz1 := hzinc _ (hxy' v1)
      have hends1 : (B k1).val.1 ≠ (B v1).val.1 := by
        rcases hv k1 with h' | h' | h'
        · rw [h']; exact hne0
        · exact absurd h' hk1v
        · rw [h']; exact hne2
      exact ⟨hsd, .inr hD, B v1, hBc v1, h1, hz1, fun h' ↦ absurd (hD.symm.trans h') hXY,
        fun h' ↦ absurd ((hsideAt e₁ k1 _ hz1 hk1).mp h') hends1⟩


/-- DV19, §6.7, Case {w2-r1-nd3} (C, Figure 37): the conclusion of `W2.R1.Nd3.picture_mem`
(without its unused `hH`), from `R1.Nd3.picture_pos`. -/
theorem R1.Nd3.picture_cases (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  obtain ⟨h1, h2, -⟩ := R1.Nd3.picture_pos h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N hN f
    hf x hx hP
  rcases h2 with h2 | h2
  exacts [.inl ⟨h1, h2⟩, .inr ⟨h1, h2⟩]
/-- DV19, §6.7, Case {w2-r2-nd2-P} (C, Figure 36): the conclusion of `W2.R2.Nd2P.picture_mem`
(without its unused `hH`). A vertex inside the path carries two picture edges over the contracted
edge, so it has `r = 2` (Prop. 57); hence the path has at most two edges. With two, the middle
vertex gives sizes `1` and so `k₂ = 1 = k₃`; with none, the single vertex would carry both edges
at `w₀`. So the path has one edge, both its vertices are in case (r1-nd2), and the picture is
`{(k₂ + 1, ℓ₂)}` on `T₂`. -/
theorem R2.Nd2P.picture_cases (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  classical
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have : Finite E(N.datum.graph) := by
    have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
    rw [edgeSet_graph]; infer_instance
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₂.prop.2 (hd.2 _ e₂.prop.1)
  obtain ⟨y, B, e₀, gl, hxy, hBi, hei, hgi, hlink, hes, hxy', hends, hndB, h85, hrs, hover,
    hguniq, hsidex, hside, hgsize, hgnd, hnd0, hmapg, hmap0, hmap0g, hcls, hlb, hnolift, -, -, -, -,
    -, -⟩ :=
    fibre_kit h huv hM hg A₀ hA₀ hndA ℓ hℓ N hN f hf x hx hP
  have hnd2 : ∀ k, N.datum.graph.ndDegree (B k).val = 2 := fun k ↦ by
    have := hndB k; omega
  rw [hr] at hrs
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  have hyx : y ≠ x := fun h' ↦ hxy.ne (congrArg Subtype.val h').symm
  have hI := inc_iff_of_degree_two hw (hat e₂) (hat e₃) hφ
  have hside1 : ∀ ka kb : Fin (P.length + 1), N.datum.graph.Inc (gl e₂).val (B ka).val →
      N.datum.graph.Inc (gl e₃).val (B kb).val → (B ka).val.1 ≠ (B kb).val.1 →
      (N.side f x ∩ W4.edgesAt t u).ncard = 1 := by
    intro ka kb hka hkb hab
    refine ncard_inter_eq_one hI ?_
    rw [hsidex e₂ ka hka, hsidex e₃ kb hkb]
    rcases hxy' ka with h2 | h2 <;> rcases hxy' kb with h3 | h3
    · exact absurd (h2.trans h3.symm) hab
    · rw [h2, h3]; exact ⟨fun _ ↦ hyx, fun _ ↦ rfl⟩
    · rw [h2, h3]; exact ⟨fun h' ↦ absurd h' hyx, fun h' ↦ absurd rfl h'⟩
    · exact absurd (h2.trans h3.symm) hab
  have hrle : ∀ k, N.datum.toDTMorphism.r (B k) ≤ 2 := fun k ↦ by
    rw [← hrs]
    exact Finset.single_le_sum (fun j _ ↦ N.datum.toDTMorphism.r_nonneg (B j)) (Finset.mem_univ k)
  have hpair : ∀ k k', k ≠ k' →
      N.datum.toDTMorphism.r (B k) + N.datum.toDTMorphism.r (B k') ≤ 2 := fun k k' hkk' ↦ by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k, k'})
      (f := fun j ↦ N.datum.toDTMorphism.r (B j)) fun j _ _ ↦ N.datum.toDTMorphism.r_nonneg _
    rwa [Finset.sum_pair hkk', hrs] at this
  -- two edges with one image force `r = 2`
  have hr2 : ∀ k (z z' : E(N.datum.graph)), z ∈ N.datum.graph.ndEdges (B k).val →
      z' ∈ N.datum.graph.ndEdges (B k).val → z ≠ z' →
      N.datum.toDTMorphism.edgeMap z = N.datum.toDTMorphism.edgeMap z' →
      N.datum.toDTMorphism.r (B k) = 2 := by
    intro k z z' hz hz' hzz' hm
    have := hrle k
    have := N.datum.toDTMorphism.r_nonneg (B k)
    rcases (show N.datum.toDTMorphism.r (B k) = 0 ∨ N.datum.toDTMorphism.r (B k) = 1 ∨
        N.datum.toDTMorphism.r (B k) = 2 by omega) with h0 | h1 | h2
    · exact absurd ((DTMorphism.local_r0_nd2 hcmN hdngN h0 (hnd2 k)).1 hz hz' hm) hzz'
    · exact absurd ((DTMorphism.local_r1_nd2 hcmN hdngN h1 (hnd2 k)).1 hz hz' hm) hzz'
    · exact h2
  -- at an `r = 2` vertex both edges have one image and size one (case (r2))
  have hr2same : ∀ k, N.datum.toDTMorphism.r (B k) = 2 →
      ∀ z ∈ N.datum.graph.ndEdges (B k).val, ∀ z' ∈ N.datum.graph.ndEdges (B k).val,
        N.datum.toDTMorphism.edgeMap z = N.datum.toDTMorphism.edgeMap z' := by
    intro k hk z hz z' hz'
    obtain ⟨-, -, -, z₁, z₂, hS, -, hm, -, -⟩ :=
      DTMorphism.local_r2 hcmN hdngN (.inl (hnd2 k)) hk
    rw [hS] at hz hz'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
    exacts [rfl, hm, hm.symm, rfl]
  have hr2size : ∀ k, N.datum.toDTMorphism.r (B k) = 2 →
      ∀ z ∈ N.datum.graph.ndEdges (B k).val, N.datum.toDTMorphism.edgeIndex z = 1 := by
    intro k hk z hz
    obtain ⟨-, -, -, z₁, z₂, hS, -, -, h1, h2⟩ :=
      DTMorphism.local_r2 hcmN hdngN (.inl (hnd2 k)) hk
    rw [hS] at hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [h1, h2]
  -- no lift at an `r = 2` vertex with a picture edge
  have hr2pic : ∀ k, N.datum.toDTMorphism.r (B k) = 2 → ∀ (i : Fin P.length)
      (ε : M₀.graph.ndEdges A₀.val), N.datum.graph.Inc (e₀ i).val (B k).val →
      ¬ N.datum.graph.Inc (gl ε).val (B k).val := fun k hk i ε hi hε ↦
    hmap0g i ε (hr2same k hk _ ⟨hi, hnd0 i⟩ _ ⟨hε, hgnd ε⟩)
  -- a vertex inside the path has `r = 2`
  have hmid : ∀ (k : Fin (P.length + 1)) (j j' : Fin P.length), k.val = j.val + 1 →
      j'.val = j.val + 1 → N.datum.toDTMorphism.r (B k) = 2 := by
    intro k j j' hkj hjj'
    have hc : k = j.succ := Fin.ext (by rw [Fin.val_succ]; omega)
    have hc' : k = j'.castSucc := Fin.ext (by rw [Fin.val_castSucc]; omega)
    refine hr2 k (e₀ j) (e₀ j') ⟨by rw [hc]; exact (hlink j).inc_right, hnd0 j⟩
      ⟨by rw [hc']; exact (hlink j').inc_left, hnd0 j'⟩ (fun h' ↦ ?_) (hmap0 j j')
    have := congrArg Fin.val (hei h')
    omega
  -- every vertex of a path with an edge meets a picture edge
  have hpicAt : 1 ≤ P.length → ∀ k : Fin (P.length + 1), ∃ j : Fin P.length,
      N.datum.graph.Inc (e₀ j).val (B k).val := by
    intro h1 k
    rcases Nat.lt_or_ge k.val P.length with hk' | hk'
    · refine ⟨⟨k.val, hk'⟩, ?_⟩
      have := (hlink ⟨k.val, hk'⟩).inc_left
      rwa [show (⟨k.val, hk'⟩ : Fin P.length).castSucc = k from Fin.ext rfl] at this
    · refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
      have := (hlink ⟨k.val - 1, by omega⟩).inc_right
      rwa [show (⟨k.val - 1, by omega⟩ : Fin P.length).succ = k from
        Fin.ext (by rw [Fin.val_succ]; change k.val - 1 + 1 = k.val; omega)] at this
  obtain ⟨k2, hk2⟩ := hover e₂
  obtain ⟨k3, hk3⟩ := hover e₃
  have h23 : gl e₂ ≠ gl e₃ := fun h' ↦ hφ (by rw [hgi h'])
  -- the picture has exactly one edge
  have hlen : P.length = 1 := by
    rcases Nat.lt_or_ge P.length 1 with h0 | h1
    · -- one vertex: it carries both lifts, with different images
      exfalso
      have hall : ∀ k k' : Fin (P.length + 1), k = k' := fun k k' ↦ Fin.ext (by omega)
      have hr2' : N.datum.toDTMorphism.r (B k2) = 2 := by
        rw [← hrs, Finset.sum_eq_single k2 (fun j _ hj ↦ absurd (hall j k2) hj) (by simp)]
      exact hφ ((hmapg e₂ e₃).mpr
        (hr2same k2 hr2' _ ⟨hk2, hgnd e₂⟩ _ ⟨hall k3 k2 ▸ hk3, hgnd e₃⟩))
    · by_contra hne
      rcases (show P.length = 2 ∨ 3 ≤ P.length by omega) with h2 | h3
      · -- two edges: the middle vertex has `r = 2` and sizes one, so `k₂ = 1 = k₃`
        obtain ⟨c1, hc1⟩ : ∃ c : Fin (P.length + 1), c.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
        have hrc := hmid c1 ⟨0, by omega⟩ ⟨1, by omega⟩ hc1 rfl
        have hatc : ∀ j : Fin P.length, N.datum.graph.Inc (e₀ j).val (B c1).val := by
          intro j
          rcases (show j.val = 0 ∨ j.val = 1 by omega) with h' | h'
          · rw [show c1 = j.succ from Fin.ext (by rw [Fin.val_succ]; omega)]
            exact (hlink j).inc_right
          · rw [show c1 = j.castSucc from Fin.ext (by rw [Fin.val_castSucc]; omega)]
            exact (hlink j).inc_left
        have hone : ∀ (ε : M₀.graph.ndEdges A₀.val) (k : Fin (P.length + 1)),
            N.datum.graph.Inc (gl ε).val (B k).val → M₀.edgeIndex ε.val = 1 := by
          intro ε k hε
          obtain ⟨j, hj⟩ := hpicAt h1 k
          have hkc : k ≠ c1 := fun h' ↦ hr2pic c1 hrc j ε (hatc j) (h' ▸ hε)
          have hr0 : N.datum.toDTMorphism.r (B k) = 0 := by
            have := hpair k c1 hkc
            have := N.datum.toDTMorphism.r_nonneg (B k)
            omega
          have hsz := (DTMorphism.local_r0_nd2 hcmN hdngN hr0 (hnd2 k)).2.2
          have e1 := (hsz (gl ε) ⟨hε, hgnd ε⟩).trans (hsz (e₀ j) ⟨hj, hnd0 j⟩).symm
          have e2 := hr2size c1 hrc (e₀ j) ⟨hatc j, hnd0 j⟩
          rw [← hgsize ε]
          exact e1.trans e2
        have := hone e₂ k2 hk2
        have := hone e₃ k3 hk3
        omega
      · -- three or more edges: two vertices with `r = 2`
        obtain ⟨c1, hc1⟩ : ∃ c : Fin (P.length + 1), c.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
        obtain ⟨c2, hc2⟩ : ∃ c : Fin (P.length + 1), c.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
        have := hmid c1 ⟨0, by omega⟩ ⟨1, by omega⟩ hc1 rfl
        have := hmid c2 ⟨1, by omega⟩ ⟨2, by omega⟩ hc2 rfl
        have := hpair c1 c2 (fun h' ↦ by have := congrArg Fin.val h'; omega)
        omega
  -- the two vertices, one at `f(e₂)`, the other at `f(e₃)`, on different ends
  set i : Fin P.length := ⟨0, by omega⟩
  have hk01 : ∀ k : Fin (P.length + 1), k = i.castSucc ∨ k = i.succ := fun k ↦ by
    rcases Nat.lt_or_ge k.val 1 with hk' | hk'
    · exact .inl (Fin.ext (by rw [Fin.val_castSucc]; change k.val = 0; omega))
    · exact .inr (Fin.ext (by rw [Fin.val_succ]; change k.val = 0 + 1; have := k.isLt; omega))
  have hinc0 : ∀ k, N.datum.graph.Inc (e₀ i).val (B k).val := fun k ↦ by
    rcases hk01 k with rfl | rfl
    · exact (hlink i).inc_left
    · exact (hlink i).inc_right
  have hk23 : k2 ≠ k3 := by
    rintro rfl
    have := three_le_ndDegree ⟨hinc0 k2, hnd0 i⟩ ⟨hk2, hgnd e₂⟩ ⟨hk3, hgnd e₃⟩
      (fun h' ↦ hmap0g i e₂ (congrArg _ h')) (fun h' ↦ hmap0g i e₃ (congrArg _ h')) h23
    rw [hnd2] at this
    omega
  have hcover : ∀ k, k = k2 ∨ k = k3 := by
    intro k
    rcases hk01 k with hk' | hk' <;> rcases hk01 k2 with h2 | h2 <;>
      rcases hk01 k3 with h3 | h3 <;>
      first
        | exact .inl (hk'.trans h2.symm)
        | exact .inr (hk'.trans h3.symm)
        | exact absurd (h2.trans h3.symm) hk23
  -- neither vertex has `r = 2` (it carries a picture edge and a lift), so both have `r = 1`
  have hrl : ∀ k, N.datum.toDTMorphism.r (B k) ≠ 2 := by
    intro k hk'
    rcases hcover k with rfl | rfl
    · exact hr2pic _ hk' i e₂ (hinc0 _) hk2
    · exact hr2pic _ hk' i e₃ (hinc0 _) hk3
  have hr1 : N.datum.toDTMorphism.r (B k2) = 1 ∧ N.datum.toDTMorphism.r (B k3) = 1 := by
    have huniv : (Finset.univ : Finset (Fin (P.length + 1))) = {k2, k3} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hcover k
    have hsum : N.datum.toDTMorphism.r (B k2) + N.datum.toDTMorphism.r (B k3) = 2 := by
      rw [← hrs, huniv, Finset.sum_pair hk23]
    have := hrle k2
    have := hrle k3
    have := hrl k2
    have := hrl k3
    have := N.datum.toDTMorphism.r_nonneg (B k2)
    have := N.datum.toDTMorphism.r_nonneg (B k3)
    omega
  -- at an (r1-nd2) vertex the two sizes differ by one
  have hdiff : ∀ k, N.datum.toDTMorphism.r (B k) = 1 → ∀ ε : M₀.graph.ndEdges A₀.val,
      N.datum.graph.Inc (gl ε).val (B k).val →
      P.edgeSize i = M₀.edgeIndex ε.val + 1 ∨ M₀.edgeIndex ε.val = P.edgeSize i + 1 := by
    intro k hk' ε hε
    obtain ⟨-, -, z₁, z₂, hS, -, h1, h2⟩ := DTMorphism.local_r1_nd2 hcmN hdngN hk' (hnd2 k)
    have ha : e₀ i ∈ N.datum.graph.ndEdges (B k).val := ⟨hinc0 k, hnd0 i⟩
    have hb : gl ε ∈ N.datum.graph.ndEdges (B k).val := ⟨hε, hgnd ε⟩
    have hne : e₀ i ≠ gl ε := fun h' ↦ hmap0g i ε (congrArg _ h')
    have hs' : P.edgeSize i = N.datum.toDTMorphism.edgeIndex (e₀ i) := (hes i).symm
    have hg' : M₀.edgeIndex ε.val = N.datum.toDTMorphism.edgeIndex (gl ε) := (hgsize ε).symm
    rw [hs', hg']
    rw [hS] at ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha, hb]; omega
    · rw [ha, hb]; omega
    · exact absurd (ha.trans hb.symm) hne
  have hs : P.edgeSize i = M₀.edgeIndex e₂.val + 1 := by
    have := hdiff k2 hr1.1 e₂ hk2
    have := hdiff k3 hr1.2 e₃ hk3
    omega
  have hlab2 : P.edgeLabel i = ℓ e₂.val := hlb i k2 e₂ (hnd2 k2) (hinc0 k2) hk2
  have hends' : (B k2).val.1 ≠ (B k3).val.1 := by
    rcases hk01 k2 with h2 | h2 <;> rcases hk01 k3 with h3 | h3
    · exact absurd (h2.trans h3.symm) hk23
    · rw [h2, h3]; exact hends i
    · rw [h2, h3]; exact (hends i).symm
    · exact absurd (h2.trans h3.symm) hk23
  have hED : P.edgeData = {(P.edgeSize i, P.edgeLabel i)} := P.edgeData_of_length_eq_one hlen
  exact ⟨hside1 k2 k3 hk2 hk3 hends', by rw [hED, hs, hlab2]⟩

/-- DV19, §6.7, Case {w2-r2-nd3} (C, L3617–4021, Figures 32–35): the case analysis shared by the
four rows `M-11`, `M-1k`, `M-kk` and `P` (`r₀ = 2`, `nd = 3`, `φ(e₁) = φ(e₂) ≠ φ(e₃)`). A
picture at `A₀` of a member of `P*(M₀)` is one of:
* Base I (`T_∅`): the path has two edges, its middle vertex is in case (r2), one leaf carries
  `f(e₃)` and one of `f(e₁)`, `f(e₂)` (case (r0-nd3)), the other leaf the other one, `f(e_j)`
  say, of size `1`: the picture is `{(1, ℓ_j), (1, ℓ_j)}`;
* II.1: one edge, from `Ã` with `f(e₁)`, `f(e₂)` (case (r1-nd3)) to the vertex at `f(e₃)`:
  `{(k₁ + k₂, ℓ₃)}`;
* II.2: two edges, `Ã` in the middle with `f(e₃)` (case (r1-nd3)), the leaves at `f(e₁)`, `f(e₂)`,
  one of them in case (r0-nd2): `{(s, ℓ₁), (k₂, ℓ₂)}` or `{(k₁, ℓ₁), (s, ℓ₂)}`, the sizes adding up
  to `k₃`. -/
theorem R2.nd3_cases (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    ((N.side f x ∩ W4.edgesAt t u = ∅ ∨ N.side f x ∩ W4.edgesAt t u = W4.edgesAt t u) ∧
      ((M₀.edgeIndex e₁.val = 1 ∧ M₀.edgeIndex e₂.val = M₀.edgeIndex e₃.val ∧
          P.edgeData = {(1, ℓ e₁.val), (1, ℓ e₁.val)}) ∨
        (M₀.edgeIndex e₂.val = 1 ∧ M₀.edgeIndex e₁.val = M₀.edgeIndex e₃.val ∧
          P.edgeData = {(1, ℓ e₂.val), (1, ℓ e₂.val)})))
    ∨ ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
      P.edgeData = {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)})
    ∨ ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧ ∃ s, 0 < s ∧
      s + M₀.edgeIndex e₂.val = M₀.edgeIndex e₃.val ∧
      P.edgeData = {(s, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)})
    ∨ ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧ ∃ s, 0 < s ∧
      M₀.edgeIndex e₁.val + s = M₀.edgeIndex e₃.val ∧
      P.edgeData = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (s, ℓ e₂.val)}) := by
  classical
  have hcmN : N.datum.toDTMorphism.IsChangeMinimal := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have : Finite E(N.datum.graph) := by
    have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
    rw [edgeSet_graph]; infer_instance
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val := fun hd ↦ e₁.prop.2 (hd.2 _ e₁.prop.1)
  obtain ⟨y, B, e₀, gl, hxy, hBi, hei, hgi, hlink, hes, hxy', hends, hndB, h85, hrs, hover,
    hguniq, hsidex, hside, hgsize, hgnd, hnd0, hmapg, hmap0, hmap0g, hcls, hlb, hnolift, hlb2, -,
    -, -, -, -⟩ :=
    fibre_kit h huv hM hg A₀ hA₀ hndA ℓ hℓ N hN f hf x hx hP
  rw [hr] at hrs
  rw [hnd] at h85 hndB
  have hpic := inc_path_iff hBi hlink
  have hrnn : ∀ k, 0 ≤ N.datum.toDTMorphism.r (B k) := fun k ↦ N.datum.toDTMorphism.r_nonneg _
  have hrle : ∀ k, N.datum.toDTMorphism.r (B k) ≤ 2 := fun k ↦ by
    rw [← hrs]
    exact Finset.single_le_sum (fun j _ ↦ hrnn j) (Finset.mem_univ k)
  have hpair : ∀ k k', k ≠ k' →
      N.datum.toDTMorphism.r (B k) + N.datum.toDTMorphism.r (B k') ≤ 2 := fun k k' hkk' ↦ by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k, k'})
      (f := fun j ↦ N.datum.toDTMorphism.r (B j)) fun j _ _ ↦ hrnn j
    rwa [Finset.sum_pair hkk', hrs] at this
  have hnd23 : ∀ k, N.datum.graph.ndDegree (B k).val = 2 ∨
      N.datum.graph.ndDegree (B k).val = 3 := fun k ↦ by have := hndB k; omega
  have hndother : ∀ k k', k ≠ k' → N.datum.graph.ndDegree (B k).val = 3 →
      N.datum.graph.ndDegree (B k').val = 2 := fun k k' hkk' hk ↦ by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k, k'})
      (f := fun j ↦ ((N.datum.graph.ndDegree (B j).val : ℤ) - 2)) fun j _ _ ↦ by
        have := (hndB j).1; omega
    rw [Finset.sum_pair hkk', h85, hk] at this
    have := (hndB k').1
    omega
  obtain ⟨ks, hks⟩ : ∃ k, N.datum.graph.ndDegree (B k).val = 3 := by
    by_contra hno
    push Not at hno
    have : ∑ k, ((N.datum.graph.ndDegree (B k).val : ℤ) - 2) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by have := hndB k; have := hno k; omega
    omega
  -- case (r2): `nd = 2`, two edges with one image, of size one
  have hr2nd : ∀ k, N.datum.toDTMorphism.r (B k) = 2 →
      N.datum.graph.ndDegree (B k).val = 2 :=
    fun k hk ↦ (DTMorphism.local_r2 hcmN hdngN (hnd23 k) hk).1
  have hr2same : ∀ k, N.datum.toDTMorphism.r (B k) = 2 →
      ∀ z ∈ N.datum.graph.ndEdges (B k).val, ∀ z' ∈ N.datum.graph.ndEdges (B k).val,
        N.datum.toDTMorphism.edgeMap z = N.datum.toDTMorphism.edgeMap z' := by
    intro k hk z hz z' hz'
    obtain ⟨-, -, -, z₁, z₂, hS, -, hm, -, -⟩ := DTMorphism.local_r2 hcmN hdngN (hnd23 k) hk
    rw [hS] at hz hz'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
    exacts [rfl, hm, hm.symm, rfl]
  have hr2size : ∀ k, N.datum.toDTMorphism.r (B k) = 2 →
      ∀ z ∈ N.datum.graph.ndEdges (B k).val, N.datum.toDTMorphism.edgeIndex z = 1 := by
    intro k hk z hz
    obtain ⟨-, -, -, z₁, z₂, hS, -, -, h1, h2⟩ := DTMorphism.local_r2 hcmN hdngN (hnd23 k) hk
    rw [hS] at hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [h1, h2]
  have hr2pic : ∀ k, N.datum.toDTMorphism.r (B k) = 2 → ∀ (i : Fin P.length)
      (ε : M₀.graph.ndEdges A₀.val), N.datum.graph.Inc (e₀ i).val (B k).val →
      ¬ N.datum.graph.Inc (gl ε).val (B k).val := fun k hk i ε hi hε ↦
    hmap0g i ε (hr2same k hk _ ⟨hi, hnd0 i⟩ _ ⟨hε, hgnd ε⟩)
  -- two edges with one image: case (r2) or case (r1-nd3)
  have hnotinj : ∀ k (z z' : E(N.datum.graph)), z ∈ N.datum.graph.ndEdges (B k).val →
      z' ∈ N.datum.graph.ndEdges (B k).val → z ≠ z' →
      N.datum.toDTMorphism.edgeMap z = N.datum.toDTMorphism.edgeMap z' →
      (N.datum.graph.ndDegree (B k).val = 2 ∧ N.datum.toDTMorphism.r (B k) = 2) ∨
        (N.datum.graph.ndDegree (B k).val = 3 ∧ N.datum.toDTMorphism.r (B k) = 1) := by
    intro k z z' hz hz' hzz' hm
    have := hrle k
    have := hrnn k
    rcases hnd23 k with h2 | h3
    · refine .inl ⟨h2, ?_⟩
      rcases (show N.datum.toDTMorphism.r (B k) = 0 ∨ N.datum.toDTMorphism.r (B k) = 1 ∨
          N.datum.toDTMorphism.r (B k) = 2 by omega) with h0 | h1 | h2'
      · exact absurd ((DTMorphism.local_r0_nd2 hcmN hdngN h0 h2).1 hz hz' hm) hzz'
      · exact absurd ((DTMorphism.local_r1_nd2 hcmN hdngN h1 h2).1 hz hz' hm) hzz'
      · exact h2'
    · refine .inr ⟨h3, ?_⟩
      rcases (show N.datum.toDTMorphism.r (B k) = 0 ∨ N.datum.toDTMorphism.r (B k) = 1 ∨
          N.datum.toDTMorphism.r (B k) = 2 by omega) with h0 | h1 | h2'
      · exact absurd ((DTMorphism.local_r0_nd3 hcmN hdngN h0 h3).1 hz hz' hm) hzz'
      · exact h1
      · have := hr2nd k h2'
        omega
  -- a vertex inside the path carries two picture edges
  have hmid : ∀ (k : Fin (P.length + 1)) (j j' : Fin P.length), k.val = j.val + 1 →
      j'.val = j.val + 1 →
      (N.datum.graph.ndDegree (B k).val = 2 ∧ N.datum.toDTMorphism.r (B k) = 2) ∨
        (N.datum.graph.ndDegree (B k).val = 3 ∧ N.datum.toDTMorphism.r (B k) = 1) := by
    intro k j j' hkj hjj'
    have hc : k = j.succ := Fin.ext (by rw [Fin.val_succ]; omega)
    have hc' : k = j'.castSucc := Fin.ext (by rw [Fin.val_castSucc]; omega)
    refine hnotinj k (e₀ j) (e₀ j') ⟨by rw [hc]; exact (hlink j).inc_right, hnd0 j⟩
      ⟨by rw [hc']; exact (hlink j').inc_left, hnd0 j'⟩ (fun h' ↦ ?_) (hmap0 j j')
    have := congrArg Fin.val (hei h')
    omega
  have hpicAt : 1 ≤ P.length → ∀ k : Fin (P.length + 1), ∃ j : Fin P.length,
      N.datum.graph.Inc (e₀ j).val (B k).val := by
    intro h1 k
    rcases Nat.lt_or_ge k.val P.length with hk' | hk'
    · refine ⟨⟨k.val, hk'⟩, ?_⟩
      have := (hlink ⟨k.val, hk'⟩).inc_left
      rwa [show (⟨k.val, hk'⟩ : Fin P.length).castSucc = k from Fin.ext rfl] at this
    · refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
      have := (hlink ⟨k.val - 1, by omega⟩).inc_right
      rwa [show (⟨k.val - 1, by omega⟩ : Fin P.length).succ = k from
        Fin.ext (by rw [Fin.val_succ]; change k.val - 1 + 1 = k.val; omega)] at this
  have hεall : ∀ ε : M₀.graph.ndEdges A₀.val, ε = e₁ ∨ ε = e₂ ∨ ε = e₃ :=
    eq_or_eq_or_eq_of_ncard_eq_three (by rw [← ndDegree_eq_ncard_ndEdges, hnd]) he.1 he.2.1 he.2.2
  have hφ13 : M₀.toDTMorphism.edgeMap e₁ ≠ M₀.toDTMorphism.edgeMap e₃ :=
    fun h' ↦ hφ.2 (hφ.1.symm.trans h')
  -- two different edges at `A₀` with one image are `e₁`, `e₂`
  have hpair12 : ∀ ε ε' : M₀.graph.ndEdges A₀.val, ε ≠ ε' →
      M₀.toDTMorphism.edgeMap ε = M₀.toDTMorphism.edgeMap ε' →
      (ε = e₁ ∧ ε' = e₂) ∨ (ε = e₂ ∧ ε' = e₁) := by
    intro ε ε' hεε' hm
    rcases hεall ε with rfl | rfl | rfl <;> rcases hεall ε' with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hεε'
      | exact .inl ⟨rfl, rfl⟩
      | exact .inr ⟨rfl, rfl⟩
      | exact absurd hm hφ13
      | exact absurd hm.symm hφ13
      | exact absurd hm hφ.2
      | exact absurd hm.symm hφ.2
  have hat : ∀ ε : M₀.graph.ndEdges A₀.val, M₀.toDTMorphism.edgeMap ε ∈ W4.edgesAt t u := by
    intro ε
    have := M₀.toDTMorphism.map_inc ε.prop.1
    rw [hA₀] at this
    exact this
  have hyx : y ≠ x := fun h' ↦ hxy.ne (congrArg Subtype.val h').symm
  have hI := inc_iff_of_degree_two hw (hat e₂) (hat e₃) hφ.2
  have hsameEnd : ∀ (ε ε' : M₀.graph.ndEdges A₀.val) (k k' : Fin (P.length + 1)),
      M₀.toDTMorphism.edgeMap ε = M₀.toDTMorphism.edgeMap ε' →
      N.datum.graph.Inc (gl ε).val (B k).val → N.datum.graph.Inc (gl ε').val (B k').val →
      (B k).val.1 = (B k').val.1 := by
    intro ε ε' k k' hεε' hk hk'
    have h1 := hsidex ε k hk
    have h2 := hsidex ε' k' hk'
    rw [hεε'] at h1
    rcases hxy' k with hk1 | hk1 <;> rcases hxy' k' with hk2 | hk2
    · rw [hk1, hk2]
    · exact absurd (h2.mp (h1.mpr hk1)) (by rw [hk2]; exact hyx)
    · exact absurd (h1.mp (h2.mpr hk2)) (by rw [hk1]; exact hyx)
    · rw [hk1, hk2]
  have hside1 : ∀ ka kb : Fin (P.length + 1), N.datum.graph.Inc (gl e₂).val (B ka).val →
      N.datum.graph.Inc (gl e₃).val (B kb).val → (B ka).val.1 ≠ (B kb).val.1 →
      (N.side f x ∩ W4.edgesAt t u).ncard = 1 := by
    intro ka kb hka hkb hab
    refine ncard_inter_eq_one hI ?_
    rw [hsidex e₂ ka hka, hsidex e₃ kb hkb]
    rcases hxy' ka with h2 | h2 <;> rcases hxy' kb with h3 | h3
    · exact absurd (h2.trans h3.symm) hab
    · rw [h2, h3]; exact ⟨fun _ ↦ hyx, fun _ ↦ rfl⟩
    · rw [h2, h3]; exact ⟨fun h' ↦ absurd h' hyx, fun h' ↦ absurd rfl h'⟩
    · exact absurd (h2.trans h3.symm) hab
  have hsideT0 : ∀ ka kb : Fin (P.length + 1), N.datum.graph.Inc (gl e₂).val (B ka).val →
      N.datum.graph.Inc (gl e₃).val (B kb).val → (B ka).val.1 = (B kb).val.1 →
      (N.side f x ∩ W4.edgesAt t u = ∅ ∨ N.side f x ∩ W4.edgesAt t u = W4.edgesAt t u) := by
    intro ka kb hka hkb hab
    rcases hxy' ka with h' | h'
    · refine .inr (Set.inter_eq_right.mpr fun s hs ↦ ?_)
      rcases (hI s).mp hs with rfl | rfl
      · exact (hsidex e₂ ka hka).mpr h'
      · exact (hsidex e₃ kb hkb).mpr (hab.symm.trans h')
    · refine .inl (Set.eq_empty_iff_forall_notMem.mpr fun s ⟨hs, hsE⟩ ↦ ?_)
      rcases (hI s).mp hsE with rfl | rfl
      · exact hyx (h'.symm.trans ((hsidex e₂ ka hka).mp hs))
      · exact hyx (h'.symm.trans (hab.trans ((hsidex e₃ kb hkb).mp hs)))
  have hpos : ∀ j, 0 < P.edgeSize j := fun j ↦ by
    have := N.datum.toDTMorphism.edgeIndex_pos (e₀ j)
    rw [← hes j]
    exact this
  obtain ⟨k1, hk1⟩ := hover e₁
  obtain ⟨k2, hk2⟩ := hover e₂
  obtain ⟨k3, hk3⟩ := hover e₃
  rcases Nat.lt_or_ge P.length 1 with h0 | h1
  · -- one vertex: `nd = 3` and `r = 2`, against case (r2)
    exfalso
    have hall : ∀ k k' : Fin (P.length + 1), k = k' := fun k k' ↦ Fin.ext (by omega)
    have hrk : N.datum.toDTMorphism.r (B ks) = 2 := by
      rw [← hrs, Finset.sum_eq_single ks (fun j _ hj ↦ absurd (hall j ks) hj) (by simp)]
    have := hr2nd ks hrk
    omega
  rcases (show P.length = 1 ∨ P.length = 2 ∨ 3 ≤ P.length by omega) with hl | hl | hl
  rotate_left 2
  · -- three edges or more: two vertices inside the path, in cases (r2) or (r1-nd3)
    exfalso
    obtain ⟨c1, hc1⟩ : ∃ c : Fin (P.length + 1), c.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
    obtain ⟨c2, hc2⟩ : ∃ c : Fin (P.length + 1), c.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
    have hc12 : c1 ≠ c2 := fun h' ↦ by have := congrArg Fin.val h'; omega
    have := hpair c1 c2 hc12
    rcases hmid c1 ⟨0, by omega⟩ ⟨1, by omega⟩ hc1 rfl with ⟨-, ha⟩ | ⟨ha3, ha⟩ <;>
      rcases hmid c2 ⟨1, by omega⟩ ⟨2, by omega⟩ hc2 rfl with ⟨-, hb⟩ | ⟨hb3, hb⟩
    · omega
    · omega
    · omega
    · have := hndother c1 c2 hc12 ha3
      omega
  · -- one edge: Case II.1, `Ã` carries `f(e₁)`, `f(e₂)`, the other vertex `f(e₃)`
    right; left
    set i : Fin P.length := ⟨0, by omega⟩
    have hk01 : ∀ k : Fin (P.length + 1), k = i.castSucc ∨ k = i.succ := fun k ↦ by
      rcases Nat.lt_or_ge k.val 1 with hk' | hk'
      · exact .inl (Fin.ext (by rw [Fin.val_castSucc]; change k.val = 0; omega))
      · exact .inr (Fin.ext (by rw [Fin.val_succ]; change k.val = 0 + 1; have := k.isLt; omega))
    have hinc0 : ∀ k, N.datum.graph.Inc (e₀ i).val (B k).val := fun k ↦ by
      rcases hk01 k with rfl | rfl
      · exact (hlink i).inc_left
      · exact (hlink i).inc_right
    have hii : ∀ i' : Fin P.length, i' = i := fun i' ↦
      Fin.ext (by have := i'.isLt; have := i.isLt; omega)
    -- every vertex carries a lift, so no vertex is in case (r2)
    have hlift_at : ∀ k, ∃ ε, N.datum.graph.Inc (gl ε).val (B k).val := by
      intro k
      by_contra hno
      push Not at hno
      have := hnolift k hno
      have hr2' : N.datum.toDTMorphism.r (B k) = 2 := by have := hrle k; omega
      obtain ⟨-, -, -, z₁, z₂, hS, hz12, -, -, -⟩ :=
        DTMorphism.local_r2 hcmN hdngN (hnd23 k) hr2'
      have hpz : ∀ z ∈ N.datum.graph.ndEdges (B k).val, z = e₀ i := fun z hz ↦ by
        rcases hcls k z hz with ⟨i', rfl⟩ | ⟨ε, rfl⟩
        · rw [hii i']
        · exact absurd hz.1 (hno ε)
      exact hz12 ((hpz z₁ (by rw [hS]; simp)).trans (hpz z₂ (by rw [hS]; simp)).symm)
    have hrl : ∀ k, N.datum.toDTMorphism.r (B k) ≠ 2 := fun k hk' ↦ by
      obtain ⟨ε, hε⟩ := hlift_at k
      exact hr2pic k hk' i ε (hinc0 k) hε
    obtain ⟨ko, hko, hcover⟩ : ∃ ko, ks ≠ ko ∧ ∀ k, k = ks ∨ k = ko := by
      rcases hk01 ks with h' | h'
      · refine ⟨i.succ, by rw [h']; exact fun h'' ↦ absurd (congrArg Fin.val h'') (by simp),
          fun k ↦ ?_⟩
        rcases hk01 k with h'' | h''
        · exact .inl (h''.trans h'.symm)
        · exact .inr h''
      · refine ⟨i.castSucc, by rw [h']; exact fun h'' ↦ absurd (congrArg Fin.val h'') (by simp),
          fun k ↦ ?_⟩
        rcases hk01 k with h'' | h''
        · exact .inr h''
        · exact .inl (h''.trans h'.symm)
    have hr1 : N.datum.toDTMorphism.r (B ks) = 1 ∧ N.datum.toDTMorphism.r (B ko) = 1 := by
      have huniv : (Finset.univ : Finset (Fin (P.length + 1))) = {ks, ko} := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact hcover k
      have hsum : N.datum.toDTMorphism.r (B ks) + N.datum.toDTMorphism.r (B ko) = 2 := by
        rw [← hrs, huniv, Finset.sum_pair hko]
      have := hrle ks
      have := hrle ko
      have := hrl ks
      have := hrl ko
      have := hrnn ks
      have := hrnn ko
      omega
    have hndo : N.datum.graph.ndDegree (B ko).val = 2 := hndother ks ko hko hks
    obtain ⟨x₁, x₂, x₃, hS, h12', h13', h23', hm12, hm13, -, hsz12, hsz3⟩ :=
      DTMorphism.local_r1_nd3 hcmN hdngN hr1.1 hks
    have hin : ∀ z ∈ N.datum.graph.ndEdges (B ks).val, z = x₁ ∨ z = x₂ ∨ z = x₃ := fun z hz ↦ by
      rw [hS] at hz
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz
    have hmem : ∀ z, z = x₁ ∨ z = x₂ ∨ z = x₃ → z ∈ N.datum.graph.ndEdges (B ks).val := by
      intro z hz
      rw [hS]
      rcases hz with rfl | rfl | rfl <;> simp
    -- `x₁`, `x₂` (one image) are lifts: there is one picture edge
    obtain ⟨ε₁', rfl⟩ : ∃ ε, x₁ = gl ε := by
      rcases hcls ks x₁ (hmem _ (.inl rfl)) with ⟨i₁, rfl⟩ | hε
      · exfalso
        rcases hcls ks x₂ (hmem _ (.inr (.inl rfl))) with ⟨i₂, rfl⟩ | ⟨ε, rfl⟩
        · exact h12' (by rw [hii i₁, hii i₂])
        · exact hmap0g i₁ ε hm12
      · exact hε
    obtain ⟨ε₂', rfl⟩ : ∃ ε, x₂ = gl ε := by
      rcases hcls ks x₂ (hmem _ (.inr (.inl rfl))) with ⟨i₂, rfl⟩ | hε
      · exact absurd hm12.symm (hmap0g i₂ ε₁')
      · exact hε
    have hx3 : e₀ i = x₃ := by
      rcases hin (e₀ i) ⟨hinc0 ks, hnd0 i⟩ with h' | h' | h'
      · exact absurd (congrArg _ h') (hmap0g i ε₁')
      · exact absurd (congrArg _ h') (hmap0g i ε₂')
      · exact h'
    subst hx3
    have hε12 : ε₁' ≠ ε₂' := fun h' ↦ h12' (by rw [h'])
    have hmapM := (hmapg ε₁' ε₂').mpr hm12
    have hs : P.edgeSize i = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val := by
      have a : P.edgeSize i = N.datum.toDTMorphism.edgeIndex (e₀ i) := (hes i).symm
      have b : M₀.edgeIndex ε₁'.val = N.datum.toDTMorphism.edgeIndex (gl ε₁') :=
        (hgsize ε₁').symm
      have c : M₀.edgeIndex ε₂'.val = N.datum.toDTMorphism.edgeIndex (gl ε₂') :=
        (hgsize ε₂').symm
      rcases hpair12 ε₁' ε₂' hε12 hmapM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hk3o : k3 = ko := by
      rcases hcover k3 with h' | h'
      · exfalso
        rcases hin (gl e₃) ⟨h' ▸ hk3, hgnd e₃⟩ with h'' | h'' | h''
        · have := hgi h''
          rcases hpair12 ε₁' ε₂' hε12 hmapM with ⟨h₁, -⟩ | ⟨h₁, -⟩
          · exact he.2.1 (h₁.symm.trans this.symm)
          · exact he.2.2 (h₁.symm.trans this.symm)
        · have := hgi h''
          rcases hpair12 ε₁' ε₂' hε12 hmapM with ⟨-, h₂⟩ | ⟨-, h₂⟩
          · exact he.2.2 (h₂.symm.trans this.symm)
          · exact he.2.1 (h₂.symm.trans this.symm)
        · exact hmap0g i e₃ (congrArg _ h''.symm)
      · exact h'
    have hk2s : N.datum.graph.Inc (gl e₂).val (B ks).val := by
      rcases hpair12 ε₁' ε₂' hε12 hmapM with ⟨-, h₂⟩ | ⟨h₁, -⟩
      · exact h₂ ▸ (hmem _ (.inr (.inl rfl))).1
      · exact h₁ ▸ (hmem _ (.inl rfl)).1
    have hendsko : (B ks).val.1 ≠ (B ko).val.1 := by
      rcases hk01 ks with h₁ | h₁ <;> rcases hk01 ko with h₂ | h₂
      · exact absurd (h₁.trans h₂.symm) hko
      · rw [h₁, h₂]; exact hends i
      · rw [h₁, h₂]; exact (hends i).symm
      · exact absurd (h₁.trans h₂.symm) hko
    have hlab3 : P.edgeLabel i = ℓ e₃.val := hlb i ko e₃ hndo (hinc0 ko) (hk3o ▸ hk3)
    have hED : P.edgeData = {(P.edgeSize i, P.edgeLabel i)} := P.edgeData_of_length_eq_one hl
    exact ⟨hside1 ks ko hk2s (hk3o ▸ hk3) hendsko, by rw [hED, hs, hlab3]⟩
  · -- two edges
    set j0 : Fin P.length := ⟨0, by omega⟩
    set j1 : Fin P.length := ⟨1, by omega⟩
    set v0 : Fin (P.length + 1) := ⟨0, by omega⟩
    set v1 : Fin (P.length + 1) := ⟨1, by omega⟩
    set v2 : Fin (P.length + 1) := ⟨2, by omega⟩
    have hv : ∀ k : Fin (P.length + 1), k = v0 ∨ k = v1 ∨ k = v2 := fun k ↦ by
      rcases Nat.lt_or_ge k.val 1 with h' | h'
      · exact .inl (Fin.ext (show k.val = 0 by omega))
      · rcases Nat.lt_or_ge k.val 2 with h'' | h''
        · exact .inr (.inl (Fin.ext (show k.val = 1 by omega)))
        · exact .inr (.inr (Fin.ext (show k.val = 2 by have := k.isLt; omega)))
    have hj : ∀ j : Fin P.length, j = j0 ∨ j = j1 := fun j ↦ by
      rcases Nat.lt_or_ge j.val 1 with h' | h'
      · exact .inl (Fin.ext (show j.val = 0 by omega))
      · exact .inr (Fin.ext (show j.val = 1 by have := j.isLt; omega))
    have h00 : j0.castSucc = v0 := Fin.ext rfl
    have h01 : j0.succ = v1 := Fin.ext rfl
    have h10 : j1.castSucc = v1 := Fin.ext rfl
    have h11 : j1.succ = v2 := Fin.ext rfl
    have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
    have hpic1 : ∀ j, N.datum.graph.Inc (e₀ j).val (B v1).val := fun j ↦ by
      rcases hj j with rfl | rfl
      · rw [← h01]; exact (hlink j0).inc_right
      · rw [← h10]; exact (hlink j1).inc_left
    have hne0 : (B v0).val.1 ≠ (B v1).val.1 := by rw [← h00, ← h01]; exact hends j0
    have hne2 : (B v2).val.1 ≠ (B v1).val.1 := by rw [← h10, ← h11]; exact (hends j1).symm
    have hleafEnd : ∀ k, k ≠ v1 → (B k).val.1 ≠ (B v1).val.1 := fun k hk ↦ by
      rcases hv k with rfl | rfl | rfl
      · exact hne0
      · exact absurd rfl hk
      · exact hne2
    have hleaf : ∀ k k', k ≠ v1 → k' ≠ v1 → (B k).val.1 = (B k').val.1 := by
      intro k k' hk hk'
      have a := hleafEnd k hk
      have b := hleafEnd k' hk'
      rcases hxy' k with h₁ | h₁ <;> rcases hxy' k' with h₂ | h₂ <;>
        rcases hxy' v1 with h₃ | h₃
      all_goals first
        | exact h₁.trans h₂.symm
        | exact absurd (h₁.trans h₃.symm) a
        | exact absurd (h₂.trans h₃.symm) b
    have hthird : ∀ a b c : Fin (P.length + 1), a ≠ v1 → b ≠ v1 → c ≠ v1 → a ≠ b → c ≠ a →
        c = b := by
      intro a b c ha hb hc hab hca
      rcases hv a with rfl | rfl | rfl <;> rcases hv b with rfl | rfl | rfl <;>
        rcases hv c with rfl | rfl | rfl
      all_goals first
        | rfl
        | exact absurd rfl ha
        | exact absurd rfl hb
        | exact absurd rfl hc
        | exact absurd rfl hab
        | exact absurd rfl hca
    -- a leaf with `nd = 2` carries one lift
    have hfull : ∀ k (ε ε' : M₀.graph.ndEdges A₀.val), N.datum.graph.ndDegree (B k).val = 2 →
        N.datum.graph.Inc (gl ε).val (B k).val → N.datum.graph.Inc (gl ε').val (B k).val →
        ε = ε' := by
      intro k ε ε' h2' hε hε'
      by_contra hne
      obtain ⟨j, hjk⟩ := hpicAt (by omega) k
      have := three_le_ndDegree ⟨hjk, hnd0 j⟩ ⟨hε, hgnd ε⟩ ⟨hε', hgnd ε'⟩
        (fun h'' ↦ hmap0g j ε (congrArg _ h'')) (fun h'' ↦ hmap0g j ε' (congrArg _ h''))
        (fun h'' ↦ hne (hgi h''))
      omega
    rcases hmid v1 j0 j1 rfl rfl with ⟨hnd1, hr1⟩ | ⟨hnd1, hr1⟩
    · -- Base I: the middle vertex in case (r2), the leaves with `r = 0`
      left
      have hr0 : ∀ k, k ≠ v1 → N.datum.toDTMorphism.r (B k) = 0 := fun k hk ↦ by
        have := hpair k v1 hk
        have := hrnn k
        omega
      have hsz1 : ∀ j, N.datum.toDTMorphism.edgeIndex (e₀ j) = 1 := fun j ↦
        hr2size v1 hr1 _ ⟨hpic1 j, hnd0 j⟩
      have hno1 : ∀ ε, ¬ N.datum.graph.Inc (gl ε).val (B v1).val := fun ε ↦
        hr2pic v1 hr1 j0 ε (hpic1 j0)
      have hk1v : k1 ≠ v1 := fun h' ↦ hno1 e₁ (h' ▸ hk1)
      have hk2v : k2 ≠ v1 := fun h' ↦ hno1 e₂ (h' ▸ hk2)
      have hk3v : k3 ≠ v1 := fun h' ↦ hno1 e₃ (h' ▸ hk3)
      -- a lift at an `nd = 2` leaf has size one
      have hone : ∀ ε k, N.datum.graph.Inc (gl ε).val (B k).val →
          N.datum.graph.ndDegree (B k).val = 2 → M₀.edgeIndex ε.val = 1 := by
        intro ε k hε h2'
        have hk : k ≠ v1 := fun h' ↦ hno1 ε (h' ▸ hε)
        obtain ⟨j, hjk⟩ := hpicAt (by omega) k
        have hsz := (DTMorphism.local_r0_nd2 hcmN hdngN (hr0 k hk) h2').2.2
        rw [← hgsize ε]
        exact ((hsz (gl ε) ⟨hε, hgnd ε⟩).trans (hsz (e₀ j) ⟨hjk, hnd0 j⟩).symm).trans (hsz1 j)
      -- at the `nd = 3` leaf (case (r0-nd3)) the two lifts have one size
      have hks_size : ∀ k (ε : M₀.graph.ndEdges A₀.val), N.datum.graph.ndDegree (B k).val = 3 →
          N.datum.graph.Inc (gl ε).val (B k).val → N.datum.graph.Inc (gl e₃).val (B k).val →
          ε ≠ e₃ → M₀.edgeIndex ε.val = M₀.edgeIndex e₃.val := by
        intro k ε h3' hε hε3 hne3
        have hk : k ≠ v1 := fun h' ↦ hno1 ε (h' ▸ hε)
        obtain ⟨j, hjk⟩ := hpicAt (by omega) k
        have n1 : e₀ j ≠ gl ε := fun h'' ↦ hmap0g j ε (congrArg _ h'')
        have n2 : e₀ j ≠ gl e₃ := fun h'' ↦ hmap0g j e₃ (congrArg _ h'')
        have n3 : gl ε ≠ gl e₃ := fun h'' ↦ hne3 (hgi h'')
        have hS := eq_triple_of_ncard_eq_three (S := N.datum.graph.ndEdges (B k).val)
          (by rw [← ndDegree_eq_ncard_ndEdges]; exact h3')
          ⟨hjk, hnd0 j⟩ ⟨hε, hgnd ε⟩ ⟨hε3, hgnd e₃⟩ n1 n2 n3
        have hreq := N.datum.toDTMorphism.r_eq_of_ndEdges_eq_triple hdngN n1 n2 n3 hS
        rw [hr0 k hk] at hreq
        have := N.datum.toDTMorphism.edgeIndex_le_vertexIndex hε
        have := N.datum.toDTMorphism.edgeIndex_le_vertexIndex hε3
        have := hsz1 j
        have b1 : M₀.edgeIndex ε.val = N.datum.toDTMorphism.edgeIndex (gl ε) := (hgsize ε).symm
        have b2 : M₀.edgeIndex e₃.val = N.datum.toDTMorphism.edgeIndex (gl e₃) :=
          (hgsize e₃).symm
        omega
      -- the labels: all picture edges have the label of the lift at the `nd = 2` leaf
      have hlab_all : ∀ ε k, N.datum.graph.Inc (gl ε).val (B k).val →
          N.datum.graph.ndDegree (B k).val = 2 → ∀ j, P.edgeLabel j = ℓ ε.val := by
        intro ε k hε h2' j
        obtain ⟨j', hj'⟩ := hpicAt (by omega) k
        exact (hlb2 j j' v1 hnd1 (hpic1 j) (hpic1 j')).trans (hlb j' k ε h2' hj' hε)
      have hED : P.edgeData = {(1, P.edgeLabel j0), (1, P.edgeLabel j1)} := by
        rw [P.edgeData_of_length_eq_two hl]
        change ({(P.edgeSize j0, P.edgeLabel j0), (P.edgeSize j1, P.edgeLabel j1)} :
          Multiset _) = _
        rw [← hes j0, ← hes j1]
        change ({(N.datum.toDTMorphism.edgeIndex (e₀ j0), P.edgeLabel j0),
          (N.datum.toDTMorphism.edgeIndex (e₀ j1), P.edgeLabel j1)} : Multiset _) = _
        rw [hsz1 j0, hsz1 j1]
      -- `f(e₁)`, `f(e₂)` on different leaves
      have hk12 : k1 ≠ k2 := by
        intro h'
        rw [← h'] at hk2
        rcases hnd23 k1 with h2' | h3'
        · exact he.1 (hfull k1 e₁ e₂ h2' hk1 hk2)
        · have := (DTMorphism.local_r0_nd3 hcmN hdngN (hr0 k1 hk1v) h3').1 ⟨hk1, hgnd e₁⟩
            ⟨hk2, hgnd e₂⟩ ((hmapg e₁ e₂).mp hφ.1)
          exact he.1 (hgi this)
      refine ⟨hsideT0 k2 k3 hk2 hk3 (hleaf k2 k3 hk2v hk3v), ?_⟩
      rcases hnd23 k1 with h2' | h3'
      · -- `f(e₁)` at the `nd = 2` leaf, `f(e₂)` and `f(e₃)` at the other
        left
        have hk31 : k3 ≠ k1 := fun h' ↦ he.2.1 (hfull k1 e₁ e₃ h2' hk1 (h' ▸ hk3))
        have h23k : k3 = k2 := hthird k1 k2 k3 hk1v hk2v hk3v hk12 hk31
        have hk2nd3 : N.datum.graph.ndDegree (B k2).val = 3 := by
          rcases hnd23 k2 with h | h
          · exact absurd (hfull k2 e₂ e₃ h hk2 (h23k ▸ hk3)) he.2.2
          · exact h
        refine ⟨hone e₁ k1 hk1 h2', hks_size k2 e₂ hk2nd3 hk2 (h23k ▸ hk3) he.2.2, ?_⟩
        rw [hED, hlab_all e₁ k1 hk1 h2' j0, hlab_all e₁ k1 hk1 h2' j1]
      · -- `f(e₁)` and `f(e₃)` at the `nd = 3` leaf, `f(e₂)` at the other
        right
        have hk2nd2 : N.datum.graph.ndDegree (B k2).val = 2 := hndother k1 k2 hk12 h3'
        have hk32 : k3 ≠ k2 := fun h' ↦ he.2.2 (hfull k2 e₂ e₃ hk2nd2 hk2 (h' ▸ hk3))
        have h13k : k3 = k1 := hthird k2 k1 k3 hk2v hk1v hk3v (Ne.symm hk12) hk32
        refine ⟨hone e₂ k2 hk2 hk2nd2, hks_size k1 e₁ h3' hk1 (h13k ▸ hk3) he.2.1, ?_⟩
        rw [hED, hlab_all e₂ k2 hk2 hk2nd2 j0, hlab_all e₂ k2 hk2 hk2nd2 j1]
    · -- Case II.2: `Ã` in the middle, in case (r1-nd3), with `f(e₃)`; the leaves have `nd = 2`
      right; right
      have hnd2l : ∀ k, k ≠ v1 → N.datum.graph.ndDegree (B k).val = 2 := fun k hk ↦
        hndother v1 k (Ne.symm hk) hnd1
      obtain ⟨x₁, x₂, x₃, hS, h12', h13', h23', hm12, hm13, -, hsz12, hsz3⟩ :=
        DTMorphism.local_r1_nd3 hcmN hdngN hr1 hnd1
      have hin : ∀ z ∈ N.datum.graph.ndEdges (B v1).val, z = x₁ ∨ z = x₂ ∨ z = x₃ :=
        fun z hz ↦ by
          rw [hS] at hz
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz
      have hmem : ∀ z, z = x₁ ∨ z = x₂ ∨ z = x₃ → z ∈ N.datum.graph.ndEdges (B v1).val := by
        intro z hz
        rw [hS]
        rcases hz with rfl | rfl | rfl <;> simp
      -- `x₁`, `x₂` are the picture edges: if they were lifts, both picture edges would be `x₃`
      have hx12 : (∃ i, x₁ = e₀ i) ∧ ∃ i, x₂ = e₀ i := by
        rcases hcls v1 x₁ (hmem _ (.inl rfl)) with h₁ | ⟨ε₁, rfl⟩ <;>
          rcases hcls v1 x₂ (hmem _ (.inr (.inl rfl))) with h₂ | ⟨ε₂, rfl⟩
        · exact ⟨h₁, h₂⟩
        · obtain ⟨i₁, rfl⟩ := h₁
          exact absurd hm12 (hmap0g i₁ ε₂)
        · obtain ⟨i₂, rfl⟩ := h₂
          exact absurd hm12.symm (hmap0g i₂ ε₁)
        · exfalso
          have hx3 : ∀ j, e₀ j = x₃ := fun j ↦ by
            rcases hin (e₀ j) ⟨hpic1 j, hnd0 j⟩ with h' | h' | h'
            · exact absurd (congrArg _ h') (hmap0g j ε₁)
            · exact absurd (congrArg _ h') (hmap0g j ε₂)
            · exact h'
          exact hj01 (hei ((hx3 j0).trans (hx3 j1).symm))
      obtain ⟨⟨i₁, rfl⟩, ⟨i₂, rfl⟩⟩ := hx12
      obtain ⟨εs, rfl⟩ : ∃ ε, x₃ = gl ε := by
        rcases hcls v1 x₃ (hmem _ (.inr (.inr rfl))) with ⟨i₃, rfl⟩ | hε
        · exact absurd (hmap0 i₁ i₃) hm13
        · exact hε
      have hi12 : i₁ ≠ i₂ := fun h' ↦ h12' (by rw [h'])
      have hsum01 : P.edgeSize j0 + P.edgeSize j1 = M₀.edgeIndex εs.val := by
        have a : ∀ j, P.edgeSize j = N.datum.toDTMorphism.edgeIndex (e₀ j) := fun j ↦ (hes j).symm
        have b : M₀.edgeIndex εs.val = N.datum.toDTMorphism.edgeIndex (gl εs) := (hgsize εs).symm
        rw [a j0, a j1, b, hsz3, ← hsz12]
        rcases hj i₁ with rfl | rfl <;> rcases hj i₂ with rfl | rfl
        · exact absurd rfl hi12
        · rfl
        · exact add_comm _ _
        · exact absurd rfl hi12
      have hnotv1 : ∀ ε, ε ≠ εs → ¬ N.datum.graph.Inc (gl ε).val (B v1).val := fun ε hε hinc ↦ by
        rcases hin (gl ε) ⟨hinc, hgnd ε⟩ with h' | h' | h'
        · exact hmap0g i₁ ε (congrArg _ h'.symm)
        · exact hmap0g i₂ ε (congrArg _ h'.symm)
        · exact hε (hgi h')
      have hεsv : N.datum.graph.Inc (gl εs).val (B v1).val := (hmem _ (.inr (.inr rfl))).1
      -- the lift at `Ã` is `f(e₃)`: lifts over one target lie over one end
      have hεs3 : εs = e₃ := by
        rcases hεall εs with h' | h' | h'
        · exfalso
          have hk2v : k2 ≠ v1 := fun h'' ↦
            hnotv1 e₂ (by rw [h']; exact he.1.symm) (h'' ▸ hk2)
          exact hleafEnd k2 hk2v (hsameEnd εs e₂ v1 k2 (by rw [h']; exact hφ.1) hεsv hk2).symm
        · exfalso
          have hk1v : k1 ≠ v1 := fun h'' ↦ hnotv1 e₁ (by rw [h']; exact he.1) (h'' ▸ hk1)
          exact hleafEnd k1 hk1v
            (hsameEnd εs e₁ v1 k1 (by rw [h']; exact hφ.1.symm) hεsv hk1).symm
        · exact h'
      rw [hεs3] at hsum01 hεsv hnotv1
      have hk1v : k1 ≠ v1 := fun h' ↦ hnotv1 e₁ he.2.1 (h' ▸ hk1)
      have hk2v : k2 ≠ v1 := fun h' ↦ hnotv1 e₂ he.2.2 (h' ▸ hk2)
      have hk12 : k1 ≠ k2 := fun h' ↦ he.1 (hfull k1 e₁ e₂ (hnd2l k1 hk1v) hk1 (h' ▸ hk2))
      have huniv : (Finset.univ : Finset (Fin (P.length + 1))) = {k1, k2, v1} := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases hkv : k = v1
        · exact .inr (.inr hkv)
        · by_cases hk1' : k = k1
          · exact .inl hk1'
          · exact .inr (.inl (hthird k1 k2 k hk1v hk2v hkv hk12 hk1'))
      have hrsum : N.datum.toDTMorphism.r (B k1) + N.datum.toDTMorphism.r (B k2) = 1 := by
        have := hrs
        rw [huniv, Finset.sum_insert (by simp [hk12, hk1v]), Finset.sum_pair hk2v, hr1] at this
        omega
      -- the picture edges at the two leaves
      obtain ⟨jA, hjA, jB, hjB, hsAB, hED⟩ : ∃ jA, N.datum.graph.Inc (e₀ jA).val (B k1).val ∧
          ∃ jB, N.datum.graph.Inc (e₀ jB).val (B k2).val ∧
            P.edgeSize jA + P.edgeSize jB = M₀.edgeIndex e₃.val ∧
            P.edgeData = {(P.edgeSize jA, P.edgeLabel jA), (P.edgeSize jB, P.edgeLabel jB)} := by
        have hED0 := P.edgeData_of_length_eq_two hl
        rcases hv k1 with h₁ | h₁ | h₁ <;> rcases hv k2 with h₂ | h₂ | h₂
        · exact absurd (h₁.trans h₂.symm) hk12
        · exact absurd h₂ hk2v
        · exact ⟨j0, by rw [h₁, ← h00]; exact (hlink j0).inc_left, j1,
            by rw [h₂, ← h11]; exact (hlink j1).inc_right, hsum01, hED0⟩
        · exact absurd h₁ hk1v
        · exact absurd h₁ hk1v
        · exact absurd h₁ hk1v
        · exact ⟨j1, by rw [h₁, ← h11]; exact (hlink j1).inc_right, j0,
            by rw [h₂, ← h00]; exact (hlink j0).inc_left, by rw [add_comm]; exact hsum01,
            hED0.trans (Multiset.pair_comm _ _)⟩
        · exact absurd h₂ hk2v
        · exact absurd (h₁.trans h₂.symm) hk12
      have hlA : P.edgeLabel jA = ℓ e₁.val := hlb jA k1 e₁ (hnd2l k1 hk1v) hjA hk1
      have hlB : P.edgeLabel jB = ℓ e₂.val := hlb jB k2 e₂ (hnd2l k2 hk2v) hjB hk2
      have hsizeLeaf : ∀ k j (ε : M₀.graph.ndEdges A₀.val), k ≠ v1 →
          N.datum.toDTMorphism.r (B k) = 0 → N.datum.graph.Inc (e₀ j).val (B k).val →
          N.datum.graph.Inc (gl ε).val (B k).val → P.edgeSize j = M₀.edgeIndex ε.val := by
        intro k j ε hk h0' hjk hεk
        have hsz := (DTMorphism.local_r0_nd2 hcmN hdngN h0' (hnd2l k hk)).2.2
        rw [← hes j, ← hgsize ε]
        exact (hsz (e₀ j) ⟨hjk, hnd0 j⟩).trans (hsz (gl ε) ⟨hεk, hgnd ε⟩).symm
      have hside := hside1 k2 v1 hk2 hεsv (hleafEnd k2 hk2v)
      rcases (show N.datum.toDTMorphism.r (B k2) = 0 ∨ N.datum.toDTMorphism.r (B k1) = 0 by
          have := hrnn k1; have := hrnn k2; omega) with h0' | h0'
      · -- II.2.1: the leaf at `f(e₂)` in case (r0-nd2)
        left
        have hB := hsizeLeaf k2 jB e₂ hk2v h0' hjB hk2
        refine ⟨hside, P.edgeSize jA, hpos jA, by rw [← hB]; exact hsAB, ?_⟩
        rw [hED, hlA, hlB, hB]
      · -- II.2.2: the leaf at `f(e₁)` in case (r0-nd2)
        right
        have hA := hsizeLeaf k1 jA e₁ hk1v h0' hjA hk1
        refine ⟨hside, P.edgeSize jB, hpos jB, by rw [← hA]; exact hsAB, ?_⟩
        rw [hED, hlA, hlB, hA]

/-- DV19, §6.7, Case {w2-r2-nd3-M-11} (C, Figure 32): the conclusion of `W2.R2.M11.picture_mem`
(without its unused `hH`), from `R2.nd3_cases`. With `k₁ = k₂ = 1`, Case II.2 would need a
picture edge of size `0`. -/
theorem R2.M11.picture_cases (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  rcases R2.nd3_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N hN f hf x hx hP with
    ⟨hs, ⟨-, -, hD⟩ | ⟨-, -, hD⟩⟩ | ⟨hs, hD⟩ | ⟨hs, s, hs0, hss, hD⟩ | ⟨hs, s, hs0, hss, hD⟩
  · exact .inl ⟨hs, hD⟩
  · exact .inr (.inl ⟨hs, hD⟩)
  · refine .inr (.inr ⟨hs, ?_⟩)
    rw [hD, show M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val = 2 by omega]
  · omega
  · omega

/-- DV19, §6.7, Case {w2-r2-nd3-M-1k} (C, Figure 33): the conclusion of `W2.R2.M1k.picture_mem`
(without its unused `hH`), from `R2.nd3_cases`. Base I.b would need `k₂ = 1`, and II.2.1 a
picture edge of size `k₁ - 1 = 0`. -/
theorem R2.M1k.picture_cases (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  rcases R2.nd3_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N hN f hf x hx hP with
    ⟨hs, ⟨hk1, hk23, hD⟩ | ⟨hk2, hk13, hD⟩⟩ | ⟨hs, hD⟩ | ⟨hs, s, hs0, hss, hD⟩ |
      ⟨hs, s, hs0, hss, hD⟩
  · exact .inl ⟨hs, hD⟩
  · omega
  · refine .inr (.inr ⟨hs, ?_⟩)
    rw [hD, show M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val = M₀.edgeIndex e₂.val + 1 by omega]
  · omega
  · refine .inr (.inl ⟨hs, ?_⟩)
    rw [hD, hk.1, show s = M₀.edgeIndex e₂.val - 1 by omega]

/-- DV19, §6.7, Case {w2-r2-nd3-M-kk} (C, Figure 34): the conclusion of `W2.R2.Mkk.picture_mem`
(without its unused `hH`), from `R2.nd3_cases`. Base I would need `k₁ = 1` or `k₂ = 1`. -/
theorem R2.Mkk.picture_cases (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  rcases R2.nd3_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N hN f hf x hx hP with
    ⟨hs, ⟨hk1, hk23, hD⟩ | ⟨hk2, hk13, hD⟩⟩ | ⟨hs, hD⟩ | ⟨hs, s, hs0, hss, hD⟩ |
      ⟨hs, s, hs0, hss, hD⟩
  · omega
  · omega
  · exact .inr (.inr ⟨hs, hD⟩)
  · refine .inl ⟨hs, ?_⟩
    rw [hD, show s = M₀.edgeIndex e₁.val - 1 by omega]
  · refine .inr (.inl ⟨hs, ?_⟩)
    rw [hD, show s = M₀.edgeIndex e₂.val - 1 by omega]

/-- DV19, §6.7, Case {w2-r2-nd3-P} (C, Figure 35): the conclusion of `W2.R2.P.picture_mem`
(without its unused `hH`), from `R2.nd3_cases`. Base I would need `k_j = k₃` for some `j ∈ {1,
2}`, against `k₃ = k₁ + k₂ + 1`. -/
theorem R2.P.picture_cases (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
  rcases R2.nd3_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N hN f hf x hx hP with
    ⟨hs, ⟨hk1, hk23, hD⟩ | ⟨hk2, hk13, hD⟩⟩ | ⟨hs, hD⟩ | ⟨hs, s, hs0, hss, hD⟩ |
      ⟨hs, s, hs0, hss, hD⟩
  · omega
  · omega
  · exact .inr (.inr ⟨hs, hD⟩)
  · refine .inl ⟨hs, ?_⟩
    rw [hD, show s = M₀.edgeIndex e₁.val + 1 by omega]
  · refine .inr (.inl ⟨hs, ?_⟩)
    rw [hD, show s = M₀.edgeIndex e₂.val + 1 by omega]

end Kit

end W2

end GluingDatum

end DV19
