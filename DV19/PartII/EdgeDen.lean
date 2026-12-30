/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Mult
public import DV19.PartII.TwoWeights

/-!
# Edge denominators (Var26, Lemma 4.5)

Var26 (Part II), Lemma 4.5 (L966–982). Let `M` be full-dimensional and `h` an edge of `H(M)`, with
`d_h` the least common denominator of its row of the edge-length matrix
(`DV19.GluingDatum.Labelling.rowDen`). Exactly one of the following holds:

* (a) `h` passes above a leaf of `T`, and `d_h = 1`;
* (b) `h` avoids the leaves, every edge of `G` in `h` has the same index `k`, and `d_h = k`;
* (c) `h` avoids the leaves, the indices of the edges of `G` in `h` are `k` and `k + 1`, both
  occurring, and `d_h = k (k + 1)`.

The three cases exclude each other by their hypotheses.

## The proof here

The entries come from DV19's Prop. 61 under pass-once (Lemma 60): an entry in a column at a leaf
is an integer, since the edges above it have index 1 (Remark 51); in any other column, the row
of `h` holds `0` or `1 / |e|` for the one edge `e` of `h` above it
(`DV19.GluingDatum.IsFD.den_edgeLengthMatrixRat`). So `d_h` is the least common multiple of the
indices of the edges of `h` that lie above no leaf edge, and the lemma is a statement about these
indices: Var26's Prop. 2.25.

Prop. 2.25 is in Lean (`DV19.GluingDatum.IsFD.edgeIndex_two_values`) for `h` listed as a walk.
Here it is used without a walk. The edges of `h` form one class of chain steps, so an index that
changes along `h` changes across some chain step, at a divalent vertex in case (r1) of Prop. 57
(`DV19.DTMorphism.chainStep_cases`). There the columns of the two edges agree off the row of `h`,
and full rank allows no such change when the leaf column also lives on that row
(`DV19.DTMorphism.edgeIndex_eq_of_col`: case (a), every index 1, as in the paper's L976–978), nor
two changes `c → c + 1 → c + 2` (`DV19.DTMorphism.edgeIndex_le_add_one`). The paper's own proof of
(a) is a perturbation `(+z, −z, +z/4)` in the kernel of `A_M`; the column relation used here is
the same vector.

## Main statements

* `DV19.GluingDatum.IsFD.rowDen_eq_one_of_passesAbove`: case (a).
* `DV19.GluingDatum.IsFD.rowDen_eq_of_forall_edgeIndex_eq`: case (b).
* `DV19.GluingDatum.IsFD.rowDen_eq_mul_of_edgeIndex_two_values`: case (c).
* `DV19.GluingDatum.IsFD.rowDen_cases`: the lemma as stated in the paper.
* `DV19.GluingDatum.IsFD.edgeIndex_eq_one_of_passesAbove`: in case (a) every index is 1.
* `DV19.DTMorphism.edgeIndex_le_add_one`: Prop. 2.25 for any two edges of `h`, without a walk.
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  {φ : DTMorphism G T}

/-! ### Steps along an edge of `H`

The paper walks along `h`. Here the edges of `h` form one class of chain steps
(`DV19.ChainStep`), so a property that holds at one edge of `h` and fails at another changes
across some chain step inside `h`, and Prop. 57 at the divalent vertex of that step
(`DV19.DTMorphism.step_cases`) describes the change. -/

omit [G.Loopless] [T.Loopless] in
/-- A property of edges that holds at one edge of an edge `h` of `H(φ)` and fails at another
changes across a chain step between two distinct edges of `h`. -/
theorem exists_chainStep_of_mem {h : E(combinatorialType G)} (P : E(G) → Prop) {e f : E(G)}
    (he : e.val ∈ h.val) (hf : f.val ∈ h.val) (hPe : P e) (hPf : ¬ P f) :
    ∃ a b : E(G), a.val ∈ h.val ∧ b.val ∈ h.val ∧ a ≠ b ∧ ChainStep G a.val b.val ∧ P a ∧
      ¬ P b := by
  by_contra H
  push Not at H
  have hS : ∀ x y, ChainStep G x y → x ∈ {x : β | ∀ hx : x ∈ E(G), x ∈ h.val → P ⟨x, hx⟩} →
      y ∈ {x : β | ∀ hx : x ∈ E(G), x ∈ h.val → P ⟨x, hx⟩} := by
    rintro x y ⟨z, hz, hxz, hyz⟩ hxS hyE hyh
    have hxD : x ∈ E(G.deleteDangling) := hxz.edge_mem
    have hxE : x ∈ E(G) := edgeSet_deleteDangling_subset hxD
    have hxh : x ∈ h.val := mem_of_inc_of_degree_eq_two hz hyh (deleteDangling_inc_iff.mp hyz).1
      hxD (deleteDangling_inc_iff.mp hxz).1
    by_cases hxy : x = y
    · subst hxy
      exact hxS hyE hyh
    · exact H ⟨x, hxE⟩ ⟨y, hyE⟩ hxh hyh (fun h' ↦ hxy (congrArg Subtype.val h'))
        ⟨z, hz, hxz, hyz⟩ (hxS hxE hxh)
  have hsub := chain_subset_of_forall_chainStep hS (e := e.val) fun hx _ ↦ by
    rwa [Subtype.coe_eta]
  have hfc : f.val ∈ chain G e.val := by
    rw [← val_eq_chain_of_mem he]
    exact hf
  exact hPf (by simpa using hsub hfc f.prop hf)

/-- Prop. 57 at a chain step between two distinct edges `a, b`: their indices agree, or the
common divalent vertex `X` is in case (r1): `r(X) = 1`, `φ(X)` is divalent, `φ(a) ≠ φ(b)`, and
the indices differ by 1. -/
theorem chainStep_cases [Finite V(G)] [Finite E(G)] [Finite E(T)] (hcm : φ.IsChangeMinimal)
    (hdng : φ.DanglingNoGlue) {a b : E(G)} (hab : a ≠ b) (hs : ChainStep G a.val b.val) :
    φ.edgeIndex a = φ.edgeIndex b ∨
      ∃ X : V(G), G.ndEdges X.val = {a, b} ∧ φ.r X = 1 ∧ T.degree (φ.vertexMap X).val = 2 ∧
        φ.edgeMap a ≠ φ.edgeMap b ∧
        (φ.edgeIndex a = φ.edgeIndex b + 1 ∨ φ.edgeIndex b = φ.edgeIndex a + 1) := by
  obtain ⟨x, hx2, hax, hbx⟩ := hs
  set X : V(G) := ⟨x, vertexSet_deleteDangling_subset hax.vertex_mem⟩
  have hsub : ({a, b} : Set E(G)) ⊆ G.ndEdges X.val := by
    rintro e (rfl | rfl)
    · exact deleteDangling_inc_iff.mp hax
    · exact deleteDangling_inc_iff.mp hbx
  have hE : G.ndEdges X.val = {a, b} := by
    refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
    rw [← ndDegree_eq_ncard_ndEdges, ndDegree, ← degree_eq_incidenceCount, hx2,
      Set.ncard_pair hab]
  have hnd : G.ndDegree X.val = 2 := by rw [ndDegree, ← degree_eq_incidenceCount, hx2]
  rcases step_cases hcm hdng hab hE hnd with ⟨-, -, h⟩ | ⟨hr, hv, hne, h⟩ | ⟨-, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨X, hE, hr, hv, hne, h⟩
  · exact .inl (h1.trans h2.symm)

/-- Var26, proof of Lemma 4.5(a) (L976–978), and Prop. 2.25 (L597–600): if a column `t` of a
full-rank `A_φ` vanishes off the row of `h` but not on it, all edges of `h` have the same index.
An index change along `h` is a vertex in case (r1), where the columns of its two edges agree off
the row of `h`; with the column of `t` that is a column relation. -/
theorem edgeIndex_eq_of_col [Finite V(G)] [Finite E(G)] [Fintype E(T)] (hG : G.Connected)
    (hcm : φ.IsChangeMinimal) (hdng : φ.DanglingNoGlue) (hnd3 : ∀ x, G.ndDegree x ≤ 3)
    (hfr : φ.HasFullRank) {h : E(combinatorialType G)} {t : E(T)}
    (ht : φ.edgeLengthMatrix h t ≠ 0) (ht0 : ∀ h', h' ≠ h → φ.edgeLengthMatrix h' t = 0)
    {e f : E(G)} (he : e.val ∈ h.val) (hf : f.val ∈ h.val) : φ.edgeIndex f = φ.edgeIndex e := by
  by_contra hne
  obtain ⟨a, b, ha, hb, hab, hs, hPa, hPb⟩ :=
    exists_chainStep_of_mem (fun x ↦ φ.edgeIndex x = φ.edgeIndex e) he hf rfl hne
  rcases chainStep_cases hcm hdng hab hs with h' | ⟨X, hE, hr, hv, hφ, -⟩
  · exact hPb (h' ▸ hPa)
  · exact hfr.false_of_col_sub hφ ht
      (fun h' hh' ↦ edgeLengthMatrix_eq_of_r_eq_one hG hcm hdng hnd3 hE hφ hr hv ha hb hh') ht0

/-- Var26, Prop. 2.25 (L601–608), without a walk: the indices of two edges of an edge `h` of
`H(φ)` differ by at most 1. Otherwise `h` has two index changes, `c → c + 1` and
`c + 1 → c + 2`, at distinct vertices in case (r1). Above one divalent vertex of `T` they would
share its change 1; above two, the two column differences give a column relation. -/
theorem edgeIndex_le_add_one [Finite V(G)] [Finite E(G)] [Fintype E(T)] (hG : G.Connected)
    (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hdng : φ.DanglingNoGlue)
    (hnd3 : ∀ x, G.ndDegree x ≤ 3) (hfr : φ.HasFullRank) {h : E(combinatorialType G)}
    {e f : E(G)} (he : e.val ∈ h.val) (hf : f.val ∈ h.val) :
    φ.edgeIndex f ≤ φ.edgeIndex e + 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hs₁, hP₁, hQ₁⟩ :=
    exists_chainStep_of_mem (fun x ↦ φ.edgeIndex x ≤ φ.edgeIndex e) he hf le_rfl (by omega)
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hs₂, hP₂, hQ₂⟩ :=
    exists_chainStep_of_mem (fun x ↦ φ.edgeIndex x ≤ φ.edgeIndex e + 1) he hf (by omega)
      (by omega)
  simp only [not_le] at hP₁ hQ₁ hP₂ hQ₂
  rcases chainStep_cases hcm hdng hab₁ hs₁ with h₁ | ⟨X₁, hE₁, hr₁, hv₁, hφ₁, hi₁⟩
  · omega
  rcases chainStep_cases hcm hdng hab₂ hs₂ with h₂ | ⟨X₂, hE₂, hr₂, hv₂, hφ₂, hi₂⟩
  · omega
  have hoff₁ := fun h' hh' ↦ edgeLengthMatrix_eq_of_r_eq_one hG hcm hdng hnd3 hE₁ hφ₁ hr₁ hv₁ ha₁
    hb₁ (h := h) (h' := h') hh'
  have hoff₂ := fun h' hh' ↦ edgeLengthMatrix_eq_of_r_eq_one hG hcm hdng hnd3 hE₂ hφ₂ hr₂ hv₂ ha₂
    hb₂ (h := h) (h' := h') hh'
  have hX : X₁ ≠ X₂ := by
    rintro rfl
    have : b₂ ∈ ({a₁, b₁} : Set E(G)) := by rw [← hE₁, hE₂]; simp
    rcases this with rfl | rfl <;> omega
  have hinc : ∀ {X : V(G)} {a b : E(G)}, G.ndEdges X.val = {a, b} →
      T.Inc (φ.edgeMap a).val (φ.vertexMap X).val ∧ T.Inc (φ.edgeMap b).val (φ.vertexMap X).val :=
    fun {X a b} hE ↦ ⟨φ.map_inc (show a ∈ G.ndEdges X.val by rw [hE]; simp).1,
      φ.map_inc (show b ∈ G.ndEdges X.val by rw [hE]; simp).1⟩
  by_cases hv : φ.vertexMap X₁ = φ.vertexMap X₂
  · -- one divalent vertex `v` of `T`, with `ch v = 1 = r(X₁)`, so `r(X₂) = 0`
    have hch := hcm (φ.vertexMap X₁)
    unfold IsChangeMinimalAt at hch
    rw [hv₁] at hch
    have := r_eq_zero_of_r_eq_change (φ := φ) (X := X₁) (Y := X₂) (by push_cast at hch; omega)
      (Ne.symm hX) hv.symm
    omega
  · -- two divalent vertices: not both edges at the second are edges at the first
    obtain ⟨i₁a, i₁b⟩ := hinc hE₁
    obtain ⟨i₂a, i₂b⟩ := hinc hE₂
    have hsame : ∀ s : E(T), T.Inc s.val (φ.vertexMap X₁).val →
        T.Inc s.val (φ.vertexMap X₂).val → ∀ s' : E(T), T.Inc s'.val (φ.vertexMap X₁).val →
        T.Inc s'.val (φ.vertexMap X₂).val → s = s' :=
      fun s h1 h2 s' h1' h2' ↦
        Subtype.ext (hT.isForest.eq_of_inc_of_inc (fun h ↦ hv (Subtype.ext h)) h1 h2 h1' h2')
    -- `s₁ ≠ s₁'` are the edges at `φ(X₁)`; an edge at `φ(X₂)` that is not one of them
    have hboth : φ.edgeMap a₂ ∈ ({φ.edgeMap a₁, φ.edgeMap b₁} : Set E(T)) →
        φ.edgeMap b₂ ∈ ({φ.edgeMap a₁, φ.edgeMap b₁} : Set E(T)) → False := by
      rintro (hA | hA) (hB | hB)
      · exact hφ₂ (hA.trans hB.symm)
      · exact hφ₁ (hsame _ i₁a (hA ▸ i₂a) _ i₁b (hB ▸ i₂b))
      · exact hφ₁ (hsame _ i₁a (hB ▸ i₂b) _ i₁b (hA ▸ i₂a))
      · exact hφ₂ (hA.trans hB.symm)
    by_cases hA : φ.edgeMap a₂ ∈ ({φ.edgeMap a₁, φ.edgeMap b₁} : Set E(T))
    · have hB : φ.edgeMap b₂ ∉ ({φ.edgeMap a₁, φ.edgeMap b₁} : Set E(T)) := hboth hA
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hB
      exact hfr.false_of_col_sub_two hφ₁ hB.1 hB.2 hφ₂.symm hoff₁ hoff₂
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hA
      exact hfr.false_of_col_sub_two hφ₁ hA.1 hA.2 hφ₂ hoff₁
        (fun h' hh' ↦ (hoff₂ h' hh').symm)

end DTMorphism

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ}
  {M : GluingDatum T d} {m n : ℕ}

namespace Labelling

omit [Fintype E(T)] in
/-- The entry of `A_M` in the labelling `L` at the labels of `h` and `t` is `a_{ht}`. -/
theorem matrixRat_source_tree (L : M.Labelling m n) (h : E(combinatorialType M.graph))
    (t : E(T)) :
    L.matrixRat (L.source h) (L.tree t) = M.toDTMorphism.edgeLengthMatrixRat h t := by
  simp [matrixRat, Matrix.reindex_apply, Matrix.submatrix_apply]

omit [Fintype E(T)] in
/-- The least common denominator of the row of `h` divides `N` iff every entry's denominator
does. -/
theorem rowDen_dvd_iff (L : M.Labelling m n) (h : E(combinatorialType M.graph)) {N : ℕ} :
    L.rowDen (L.source h) ∣ N ↔ ∀ t, (M.toDTMorphism.edgeLengthMatrixRat h t).den ∣ N := by
  rw [rowDen, Finset.lcm_dvd_iff]
  refine ⟨fun H t ↦ ?_, fun H j _ ↦ ?_⟩
  · simpa [L.matrixRat_source_tree] using H (L.tree t) (Finset.mem_univ _)
  · have := H (L.tree.symm j)
    rwa [← L.matrixRat_source_tree, Equiv.apply_symm_apply] at this

omit [Fintype E(T)] in
/-- The denominator of each entry of the row of `h` divides its least common denominator. -/
theorem den_dvd_rowDen (L : M.Labelling m n) (h : E(combinatorialType M.graph)) (t : E(T)) :
    (M.toDTMorphism.edgeLengthMatrixRat h t).den ∣ L.rowDen (L.source h) :=
  (L.rowDen_dvd_iff h).mp dvd_rfl t

end Labelling

omit [T.Loopless] [Fintype E(T)] in
/-- An edge of `H(M)` contains an edge of `G`. -/
theorem exists_mem_combinatorialType (h : E(combinatorialType M.graph)) :
    ∃ e : E(M.graph), e.val ∈ h.val := by
  obtain ⟨e, heD, hh⟩ := exists_eq_chain_of_mem_edgeSet h.prop
  exact ⟨⟨e, edgeSet_deleteDangling_subset heD⟩, hh ▸ mem_chain_self heD⟩

/-- Var26, proof of Lemma 4.5 (L974–981), the entries: in full dimension an entry of `A_M` is an
integer, or it is `1 / |e|` for an edge `e` of `h` above `t` (`t` then has no end at a leaf). By
DV19's Prop. 61 under pass-once (Lemma 60): at a leaf the edges above `t` have index 1 (Rem. 51);
elsewhere `h` has at most one edge above `t`. -/
theorem IsFD.den_edgeLengthMatrixRat (hM : M.IsFD g) (h : E(combinatorialType M.graph))
    (t : E(T)) :
    (M.toDTMorphism.edgeLengthMatrixRat h t).den = 1 ∨
      ∃ e : E(M.graph), e.val ∈ h.val ∧ M.toDTMorphism.edgeMap e = t ∧
        (M.toDTMorphism.edgeLengthMatrixRat h t).den = M.toDTMorphism.edgeIndex e := by
  classical
  set φ := M.toDTMorphism
  have := Fintype.ofFinite E(M.graph)
  have hcm := hM.isChangeMinimal
  have hpo := DTMorphism.IsChangeMinimal.passOnce φ M.connected_graph M.isTree hcm hM.hasFullRank
  by_cases hleaf : ∃ w : V(T), T.Inc t.val w.val ∧ T.degree w.val = 1
  · obtain ⟨w, hw, hw1⟩ := hleaf
    left
    rw [φ.edgeLengthMatrixRat_eq_sum_of_iff
      ({e | e.val ∈ h.val ∧ φ.edgeMap e = t} : Finset E(M.graph)) fun e ↦ by simp,
      Finset.sum_congr rfl fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        rw [φ.edgeIndex_eq_one_of_inc_leaf M.connected_graph hcm he.1 (he.2 ▸ hw) hw1]]
    simp
  · push Not at hleaf
    by_cases hp : ∃ e : E(M.graph), e.val ∈ h.val ∧ φ.edgeMap e = t
    · obtain ⟨e, he, het⟩ := hp
      refine .inr ⟨e, he, het, ?_⟩
      rw [φ.edgeLengthMatrixRat_eq_inv hpo hleaf he het, one_div,
        Rat.inv_natCast_den_of_pos (φ.edgeIndex_pos e)]
    · left
      rw [φ.edgeLengthMatrixRat_eq_sum_of_iff ∅ fun e ↦ by
        simpa using fun h1 h2 ↦ hp ⟨e, h1, h2⟩]
      simp

/-- In full dimension, if `h` passes above no leaf, the entry at an edge `e` of `h` and its image
is `1 / |e|`, of denominator `|e|`. -/
theorem IsFD.den_edgeLengthMatrixRat_edgeMap (hM : M.IsFD g) {h : E(combinatorialType M.graph)}
    (hleaf : ∀ v : V(T), T.degree v.val = 1 → ¬ M.toDTMorphism.PassesAbove h v)
    {e : E(M.graph)} (he : e.val ∈ h.val) :
    (M.toDTMorphism.edgeLengthMatrixRat h (M.toDTMorphism.edgeMap e)).den =
      M.toDTMorphism.edgeIndex e := by
  set φ := M.toDTMorphism
  have hpo := DTMorphism.IsChangeMinimal.passOnce φ M.connected_graph M.isTree hM.isChangeMinimal
    hM.hasFullRank
  rw [φ.edgeLengthMatrixRat_eq_inv hpo (fun w hw hw1 ↦ ?_) he rfl, one_div,
    Rat.inv_natCast_den_of_pos (φ.edgeIndex_pos e)]
  obtain ⟨A, hA, hAe⟩ := φ.exists_vertexMap_eq_of_inc hw
  exact hleaf w hw1 ⟨e, he, A, hA, hAe⟩

/-- Var26, proof of Lemma 4.5(a) (L976–978): if `h` passes above a leaf, every edge of `h` has
index 1. The column of the edge `t` at the leaf is `2` on the row of `h` and `0` elsewhere
(Rem. 51, Prop. 61), so no index changes along `h`, and the edges above `t` have index 1. -/
theorem IsFD.edgeIndex_eq_one_of_passesAbove (hM : M.IsFD g) {h : E(combinatorialType M.graph)}
    {v : V(T)} (hv : T.degree v.val = 1) (hh : M.toDTMorphism.PassesAbove h v) {e : E(M.graph)}
    (he : e.val ∈ h.val) : M.toDTMorphism.edgeIndex e = 1 := by
  set φ := M.toDTMorphism
  have hG := M.connected_graph
  have hcm := hM.isChangeMinimal
  have hfr := hM.hasFullRank
  have hpo := DTMorphism.IsChangeMinimal.passOnce φ hG M.isTree hcm hfr
  have H := (φ.passOnce_iff hG fun w _ ↦ hcm w).mp hpo
  obtain ⟨e₀, he₀, A, hA, hAe₀⟩ := id hh
  have hinc : T.Inc (φ.edgeMap e₀).val v.val := by
    rw [← hA]
    exact φ.map_inc hAe₀
  rw [DTMorphism.edgeIndex_eq_of_col hG hcm (DTMorphism.IsChangeMinimal.danglingNoGlue φ hG hcm hfr)
    hM.ndDegree_le_three hfr (t := φ.edgeMap e₀) ?_ ?_ he₀ he]
  · exact φ.edgeIndex_eq_one_of_inc_leaf hG hcm he₀ hinc hv
  · rw [(H h _).1 v hv hinc hh]
    exact two_ne_zero
  · intro h' hh'
    exact (H h' _).2.2 fun ⟨f, hf, hft⟩ ↦
      hh' (DTMorphism.eq_of_edgeMap_eq_of_leaf hG hcm hv hinc hh hf hft)

/-- Var26, Lemma 4.5(a) (L969). If the edge `h` of `H(M)` passes above a leaf of `T`, its row of
the edge-length matrix has least common denominator `1`: all its entries are integers. -/
theorem IsFD.rowDen_eq_one_of_passesAbove (hM : M.IsFD g) (L : M.Labelling m n)
    (h : E(combinatorialType M.graph)) {v : V(T)} (hv : T.degree v.val = 1)
    (hh : M.toDTMorphism.PassesAbove h v) : L.rowDen (L.source h) = 1 := by
  refine Nat.dvd_one.mp ((L.rowDen_dvd_iff h).mpr fun t ↦ ?_)
  rcases hM.den_edgeLengthMatrixRat h t with h1 | ⟨e, he, -, h1⟩
  · rw [h1]
  · rw [h1, hM.edgeIndex_eq_one_of_passesAbove hv hh he]

/-- Var26, Lemma 4.5(b) (L970). If the edge `h` of `H(M)` passes above no leaf of `T` and every
edge of `G` in `h` has index `k`, the least common denominator of its row is `k`. -/
theorem IsFD.rowDen_eq_of_forall_edgeIndex_eq (hM : M.IsFD g) (L : M.Labelling m n)
    (h : E(combinatorialType M.graph))
    (hleaf : ∀ v : V(T), T.degree v.val = 1 → ¬ M.toDTMorphism.PassesAbove h v) {k : ℕ}
    (hk : ∀ e : E(M.graph), e.val ∈ h.val → M.toDTMorphism.edgeIndex e = k) :
    L.rowDen (L.source h) = k := by
  refine Nat.dvd_antisymm ((L.rowDen_dvd_iff h).mpr fun t ↦ ?_) ?_
  · rcases hM.den_edgeLengthMatrixRat h t with h1 | ⟨e, he, -, h1⟩
    · rw [h1]
      exact one_dvd _
    · rw [h1, hk e he]
  · obtain ⟨e₀, he₀⟩ := exists_mem_combinatorialType h
    rw [← hk e₀ he₀, ← hM.den_edgeLengthMatrixRat_edgeMap hleaf he₀]
    exact L.den_dvd_rowDen h _

/-- Var26, Lemma 4.5(c) (L971). If the edge `h` of `H(M)` passes above no leaf of `T` and the
indices of the edges of `G` in `h` are `k` and `k + 1`, both occurring, the least common
denominator of its row is `k (k + 1)`. -/
theorem IsFD.rowDen_eq_mul_of_edgeIndex_two_values (hM : M.IsFD g) (L : M.Labelling m n)
    (h : E(combinatorialType M.graph))
    (hleaf : ∀ v : V(T), T.degree v.val = 1 → ¬ M.toDTMorphism.PassesAbove h v) {k : ℕ}
    (hk : ∀ e : E(M.graph), e.val ∈ h.val →
      M.toDTMorphism.edgeIndex e = k ∨ M.toDTMorphism.edgeIndex e = k + 1)
    (hk₁ : ∃ e : E(M.graph), e.val ∈ h.val ∧ M.toDTMorphism.edgeIndex e = k)
    (hk₂ : ∃ e : E(M.graph), e.val ∈ h.val ∧ M.toDTMorphism.edgeIndex e = k + 1) :
    L.rowDen (L.source h) = k * (k + 1) := by
  refine Nat.dvd_antisymm ((L.rowDen_dvd_iff h).mpr fun t ↦ ?_) ?_
  · rcases hM.den_edgeLengthMatrixRat h t with h1 | ⟨e, he, -, h1⟩
    · rw [h1]
      exact one_dvd _
    · rw [h1]
      rcases hk e he with h2 | h2 <;> rw [h2]
      exacts [dvd_mul_right _ _, dvd_mul_left _ _]
  · obtain ⟨e₁, he₁, hi₁⟩ := hk₁
    obtain ⟨e₂, he₂, hi₂⟩ := hk₂
    have d₁ := L.den_dvd_rowDen h (M.toDTMorphism.edgeMap e₁)
    have d₂ := L.den_dvd_rowDen h (M.toDTMorphism.edgeMap e₂)
    rw [hM.den_edgeLengthMatrixRat_edgeMap hleaf he₁, hi₁] at d₁
    rw [hM.den_edgeLengthMatrixRat_edgeMap hleaf he₂, hi₂] at d₂
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by simp) d₁ d₂

/-- Var26, Lemma 4.5 (L966–972), as the paper states it: for every edge `h` of `H(M)`, one of
(a), (b), (c) holds. They exclude each other: (a) passes above a leaf and (b), (c) do not, and
(b) has one index value where (c) has two. -/
theorem IsFD.rowDen_cases (hM : M.IsFD g) (L : M.Labelling m n)
    (h : E(combinatorialType M.graph)) :
    ((∃ v : V(T), T.degree v.val = 1 ∧ M.toDTMorphism.PassesAbove h v) ∧
        L.rowDen (L.source h) = 1) ∨
      ((∀ v : V(T), T.degree v.val = 1 → ¬ M.toDTMorphism.PassesAbove h v) ∧
        ∃ k : ℕ, (∀ e : E(M.graph), e.val ∈ h.val → M.toDTMorphism.edgeIndex e = k) ∧
          L.rowDen (L.source h) = k) ∨
      ((∀ v : V(T), T.degree v.val = 1 → ¬ M.toDTMorphism.PassesAbove h v) ∧
        ∃ k : ℕ, (∀ e : E(M.graph), e.val ∈ h.val →
            M.toDTMorphism.edgeIndex e = k ∨ M.toDTMorphism.edgeIndex e = k + 1) ∧
          (∃ e : E(M.graph), e.val ∈ h.val ∧ M.toDTMorphism.edgeIndex e = k) ∧
          (∃ e : E(M.graph), e.val ∈ h.val ∧ M.toDTMorphism.edgeIndex e = k + 1) ∧
          L.rowDen (L.source h) = k * (k + 1)) := by
  by_cases hpa : ∃ v : V(T), T.degree v.val = 1 ∧ M.toDTMorphism.PassesAbove h v
  · obtain ⟨v, hv, hh⟩ := hpa
    exact .inl ⟨⟨v, hv, hh⟩, hM.rowDen_eq_one_of_passesAbove L h hv hh⟩
  have hleaf : ∀ v : V(T), T.degree v.val = 1 → ¬ M.toDTMorphism.PassesAbove h v :=
    fun v hv hh ↦ hpa ⟨v, hv, hh⟩
  right
  -- `k`, the least index along `h`; by Prop. 2.25 the others are at most `k + 1`
  classical
  obtain ⟨e₀, he₀⟩ := exists_mem_combinatorialType h
  have hP : ∃ k, ∃ e : E(M.graph), e.val ∈ h.val ∧ M.toDTMorphism.edgeIndex e = k :=
    ⟨_, e₀, he₀, rfl⟩
  obtain ⟨e₁, he₁, hk⟩ := Nat.find_spec hP
  have hmin : ∀ e : E(M.graph), e.val ∈ h.val → Nat.find hP ≤ M.toDTMorphism.edgeIndex e :=
    fun e he ↦ Nat.find_min' hP ⟨e, he, rfl⟩
  have hG := M.connected_graph
  have hcm := hM.isChangeMinimal
  have hfr := hM.hasFullRank
  have hle : ∀ e : E(M.graph), e.val ∈ h.val →
      M.toDTMorphism.edgeIndex e ≤ Nat.find hP + 1 := fun e he ↦ by
    have := DTMorphism.edgeIndex_le_add_one hG M.isTree hcm
      (DTMorphism.IsChangeMinimal.danglingNoGlue M.toDTMorphism hG hcm hfr)
      hM.ndDegree_le_three hfr he₁ he
    omega
  by_cases h2 : ∃ e : E(M.graph), e.val ∈ h.val ∧ M.toDTMorphism.edgeIndex e = Nat.find hP + 1
  · have hk' : ∀ e : E(M.graph), e.val ∈ h.val →
        M.toDTMorphism.edgeIndex e = Nat.find hP ∨
          M.toDTMorphism.edgeIndex e = Nat.find hP + 1 := fun e he ↦ by
      have := hmin e he
      have := hle e he
      omega
    exact .inr ⟨hleaf, _, hk', ⟨e₁, he₁, hk⟩, h2,
      hM.rowDen_eq_mul_of_edgeIndex_two_values L h hleaf hk' ⟨e₁, he₁, hk⟩ h2⟩
  · push Not at h2
    have hk' : ∀ e : E(M.graph), e.val ∈ h.val →
        M.toDTMorphism.edgeIndex e = Nat.find hP := fun e he ↦ by
      have := hmin e he
      have := hle e he
      have := h2 e he
      omega
    exact .inl ⟨hleaf, _, hk', hM.rowDen_eq_of_forall_edgeIndex_eq L h hleaf hk'⟩

end GluingDatum

end DV19
