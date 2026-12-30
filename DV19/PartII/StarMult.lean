/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.MultEq
public import DV19.PartII.EdgeDen
public import DV19.Background.ChainPath

/-!
# Signed multiplicities at a trivalent wall (Var26, Prop. 4.8(1))

Var26, Prop. 4.8(1): at a codimension-1 limit `M₀` with `H(M₀)` trivalent, the signed multiplicities
`Mult M^(q) = D_q / 2^{l(T_q)} · det A^(q)` of the members of `P*(M₀)` sum to zero. The proof:
DV19's Lemma 83 holds case by case with explicit weights `K_q` (the B rows of Constructions/W2, W3,
W4), and `K_q ∝ D_q / 2^{l(T_q)}` follows from one rule (U).

## Row denominators off the contracted column

In compatible labellings all members agree off the column `k = λ(t)` of the contracted edge
(DV19, Lemma 69, `DV19.GluingDatum.CompatibleMember.matrixRat_apply_of_ne`). So the least common
multiple `d⁰_i` of the denominators of row `i` off that column is common to all members, and each
member's `d_i` is `lcm(den a_{ik}, d⁰_i)`.

## Rule (U1): how the new edges change a row

A member's row `h` meets the contracted column `s` in at most one edge `e` (pass-once) unless `s`
is at a leaf. Either some other edge of `h` has the index of `e`, and `d_h = d⁰_h`
(`DV19.GluingDatum.IsFD.rowDen_eq_lcm_erase_of_edgeIndex_eq`), or none has, and
`d_h = |e| · d⁰_h`, since the other indices differ from `|e|` by 1
(`DV19.GluingDatum.IsFD.rowDen_eq_mul_lcm_erase`). Which case occurs is read off the pictures:
when `e` is an end edge of `h` and the next edge `f` has another index, no other edge of `h` has
the index of `e` (`DV19.DTMorphism.edgeIndex_eq_of_end`, Var26's Prop. 2.25 along the path of `h`
from `DV19.exists_isPath_of_isLink_combinatorialType`).

## Main statements

* `DV19.GluingDatum.Labelling.rowDen_eq_lcm_erase`: `d_i = lcm(den a_{ik}, d⁰_i)`.
* `DV19.GluingDatum.CompatibleMember.lcm_erase_eq`: `d⁰_i` is the same for every member.
* `DV19.GluingDatum.IsFD.rowDen_eq_lcm_erase_of_edgeIndex_eq`,
  `DV19.GluingDatum.IsFD.rowDen_eq_mul_lcm_erase`, `DV19.DTMorphism.edgeIndex_eq_of_end`: (U1).
* `DV19.GluingDatum.CompatibleMember.ncard_leaves`: (U2).
* `DV19.GluingDatum.IsFD.rowDen_eq_lcm_erase_of_r_eq_zero`,
  `DV19.GluingDatum.IsFD.rowDen_eq_mul_lcm_erase_of_r_eq_one`: the rows with an edge `e` above the
  contracted edge, by the type of an end of `e` (Prop. 57): unchanged at an end (r0-nd2), times
  `|e|` at an end (r1-nd2) when the other end of `e` ends the row.
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  {φ : DTMorphism G T}

/-- Var26, Prop. 2.25 at an end of an edge `h` of `H(φ)` (rule (U1)): if the edge `e` of `h` at
its end `x` and the next edge `f` of `h` have different indices, every other edge of `h` has the
index of `f`. Along `h` the indices are monotone with values `k, k + 1`, and they change between
`e` and `f`. -/
theorem edgeIndex_eq_of_end [Finite V(G)] [Finite E(G)] [Fintype E(T)] (hG : G.Connected)
    (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank)
    (hnd3 : ∀ x, G.ndDegree x ≤ 3) {h : E(combinatorialType G)} {x y : α}
    (hxy : (combinatorialType G).IsLink h.val x y) (hne : x ≠ y) {e f : E(G)}
    (he : e.val ∈ h.val) (hf : f.val ∈ h.val) (hef : e ≠ f) (hex : G.Inc e.val x) {z : α}
    (hez : G.Inc e.val z) (hfz : G.Inc f.val z) (hzx : z ≠ x)
    (hidx : φ.edgeIndex e ≠ φ.edgeIndex f) {g : E(G)} (hg : g.val ∈ h.val) (hge : g ≠ e) :
    φ.edgeIndex g = φ.edgeIndex f := by
  classical
  obtain ⟨p, hp, hpe, -, -, -⟩ := exists_isPath_of_isLink_combinatorialType hxy hne
  have hnodup := p.edges_nodup_of_support_nodup ((Walk.isPath_def _).mp hp)
  have hxV : x ∈ V(G) := hex.vertex_mem
  -- the walk as sequences `B i`, `E i`
  have hBmem : ∀ i, p.support.getD i x ∈ V(G) := fun i ↦ by
    by_cases hi : i < p.support.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact p.support_subset_vertexSet hxV _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact hxV
  have hEmem : ∀ i, p.edges.getD i e.val ∈ E(G) := fun i ↦ by
    by_cases hi : i < p.length
    · exact edgeSet_deleteDangling_subset
        (mem_edgeSet_deleteDangling_of_mem ((hpe _).mp (p.getD_edges_mem _ hi)))
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [Walk.length_edges]; omega), Option.getD_none]
      exact e.prop
  obtain ⟨B, hB⟩ : ∃ B : ℕ → V(G), ∀ i, (B i).val = p.support.getD i x :=
    ⟨fun i ↦ ⟨_, hBmem i⟩, fun _ ↦ rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ → E(G), ∀ i, (E i).val = p.edges.getD i e.val :=
    ⟨fun i ↦ ⟨_, hEmem i⟩, fun _ ↦ rfl⟩
  have hEinj : ∀ i j, i < p.length → j < p.length → E i = E j → i = j := fun i j hi hj hij ↦
    p.getD_edges_injOn hnodup _ hi hj (by rw [← hE, ← hE, hij])
  have hlink : ∀ i, i < p.length → G.IsLink (E i).val (B i).val (B (i + 1)).val :=
    fun i hi ↦ by rw [hE, hB, hB]; exact p.isLink_getD x e.val hi
  have hmem : ∀ w, w ∈ h.val ↔ ∃ i, i < p.length ∧ (E i).val = w := fun w ↦ by
    rw [← hpe]
    refine ⟨fun hw ↦ ?_, fun ⟨i, hi, hiw⟩ ↦ hiw ▸ (hE i).symm ▸ p.getD_edges_mem _ hi⟩
    obtain ⟨i, hi, hiw⟩ := p.exists_getD_edges_eq e.val hw
    exact ⟨i, hi, (hE i).trans hiw⟩
  obtain ⟨k, hk, hmono⟩ := edgeIndex_two_values_aux hG hT hcm hfr hnd3 h B E hEinj hlink hmem
  -- `e` is the first edge and `f` the second
  have he0 : E 0 = e :=
    Subtype.ext ((hE 0).trans (p.getD_edges_zero_of_inc hp _ ((hpe _).mpr he) hex))
  obtain ⟨i₀, hi₀, -⟩ := (hmem _).mp he
  have hz : p.support.getD 1 x = z := by
    have hl := hlink 0 (by omega)
    rw [he0, hB, hB] at hl
    rcases hez.eq_or_eq_of_isLink hl with h' | h'
    · exact absurd (h'.trans (p.support_getD_zero x)) hzx
    · exact h'.symm
  have hf1 : E 1 = f := by
    refine Subtype.ext ((hE 1).trans (p.getD_edges_one_of_inc hp x _ ((hpe _).mpr hf) ?_ ?_))
    · intro h'
      exact hef (Subtype.ext ((congrArg Subtype.val he0).symm.trans ((hE 0).trans h'.symm)))
    · rw [hz]
      exact hfz
  obtain ⟨j, hj, hjg⟩ := (hmem _).mp hg
  have hgE : E j = g := Subtype.ext hjg
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hge (hgE.symm.trans he0)
  obtain ⟨i₁, hi₁, hi₁f⟩ := (hmem _).mp hf
  have h1 : 1 < p.length := by
    by_contra hlt
    have : i₁ = 0 := by omega
    subst this
    exact hef (he0.symm.trans (Subtype.ext hi₁f))
  rw [← he0, ← hf1] at hidx
  rw [← hf1, ← hgE]
  have a0 := hk 0 (by omega)
  have a1 := hk 1 h1
  have aj := hk j hj
  rcases hmono with hm | hm
  · have := hm 0 1 (by omega) h1
    have := hm 1 j (by omega) hj
    omega
  · have := hm 0 1 (by omega) h1
    have := hm 1 j (by omega) hj
    omega

end DTMorphism

namespace GluingDatum

namespace Labelling

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] {M : GluingDatum T d} {m n : ℕ}

/-- Var26, Def. 4.2, split at a column `k`: the least common denominator of row `i` is the `lcm` of
the denominator of its entry at `k` and of the least common denominator of the rest of the row. -/
theorem rowDen_eq_lcm_erase (L : M.Labelling m n) (i : Fin m) (k : Fin n) :
    L.rowDen i = Nat.lcm (L.matrixRat i k).den
      ((Finset.univ.erase k).lcm fun j ↦ (L.matrixRat i j).den) := by
  rw [rowDen]
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
  rw [Finset.lcm_insert]
  rfl

end Labelling

section FD

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ}
  {M : GluingDatum T d} {m n : ℕ}

/-- In full dimension, the denominator of `a_{hs}` divides the index of any edge of `h` above
`s`: the entry is an integer at a leaf (all indices 1), else `1 / |e|` (pass-once). -/
theorem IsFD.den_dvd_edgeIndex (hM : M.IsFD g) {h : E(combinatorialType M.graph)} {s : E(T)}
    {e : E(M.graph)} (he : e.val ∈ h.val) (hes : M.toDTMorphism.edgeMap e = s) :
    (M.toDTMorphism.edgeLengthMatrixRat h s).den ∣ M.toDTMorphism.edgeIndex e := by
  rcases hM.den_edgeLengthMatrixRat h s with h1 | ⟨e', he', hes', h1⟩
  · rw [h1]
    exact one_dvd _
  · rw [h1]
    by_cases hleaf : ∃ w : V(T), T.Inc s.val w.val ∧ T.degree w.val = 1
    · obtain ⟨w, hw, hw1⟩ := hleaf
      have hcm := hM.isChangeMinimal
      rw [M.toDTMorphism.edgeIndex_eq_one_of_inc_leaf M.connected_graph hcm he' (hes' ▸ hw) hw1]
      exact one_dvd _
    · push Not at hleaf
      have hpo := DTMorphism.IsChangeMinimal.passOnce _ M.connected_graph M.isTree
        hM.isChangeMinimal hM.hasFullRank
      rw [M.toDTMorphism.eq_of_passOnceAt (hpo h) hleaf he' hes' he hes]

/-- Rule (U1), the unchanged case: if `h` has an edge `e` above `s` and another edge `f`, off
`s`, of the same index, the least common denominator of the row of `h` is that of the row without
the column of `s`. -/
theorem IsFD.rowDen_eq_lcm_erase_of_edgeIndex_eq (hM : M.IsFD g) (L : M.Labelling m n)
    (h : E(combinatorialType M.graph)) {s : E(T)} {e f : E(M.graph)} (he : e.val ∈ h.val)
    (hes : M.toDTMorphism.edgeMap e = s) (hf : f.val ∈ h.val)
    (hfs : M.toDTMorphism.edgeMap f ≠ s)
    (hidx : M.toDTMorphism.edgeIndex f = M.toDTMorphism.edgeIndex e) :
    L.rowDen (L.source h) =
      (Finset.univ.erase (L.tree s)).lcm fun j ↦ (L.matrixRat (L.source h) j).den := by
  rw [L.rowDen_eq_lcm_erase _ (L.tree s), L.matrixRat_source_tree]
  refine Nat.lcm_eq_right ((hM.den_dvd_edgeIndex he hes).trans ?_)
  by_cases hpa : ∃ v : V(T), T.degree v.val = 1 ∧ M.toDTMorphism.PassesAbove h v
  · obtain ⟨v, hv, hh⟩ := hpa
    rw [hM.edgeIndex_eq_one_of_passesAbove hv hh he]
    exact one_dvd _
  · have hleaf : ∀ v : V(T), T.degree v.val = 1 → ¬ M.toDTMorphism.PassesAbove h v :=
      fun v hv hh ↦ hpa ⟨v, hv, hh⟩
    rw [← hidx, ← hM.den_edgeLengthMatrixRat_edgeMap hleaf hf,
      ← L.matrixRat_source_tree]
    exact Finset.dvd_lcm (Finset.mem_erase.mpr ⟨fun h' ↦ hfs (L.tree.injective h'),
      Finset.mem_univ _⟩)

/-- Rule (U1), the changed case: if `h` passes above no leaf, has an edge `e` above `s`, and no
edge off `s` of the index of `e`, the least common denominator of the row of `h` is `|e|` times
that of the row without the column of `s`. The other indices of `h` differ from `|e|` by 1
(Var26, Prop. 2.25), so they are coprime to it. -/
theorem IsFD.rowDen_eq_mul_lcm_erase (hM : M.IsFD g) (L : M.Labelling m n)
    (h : E(combinatorialType M.graph))
    (hleaf : ∀ v : V(T), T.degree v.val = 1 → ¬ M.toDTMorphism.PassesAbove h v) {s : E(T)}
    {e : E(M.graph)} (he : e.val ∈ h.val) (hes : M.toDTMorphism.edgeMap e = s)
    (hother : ∀ f : E(M.graph), f.val ∈ h.val → M.toDTMorphism.edgeMap f ≠ s →
      M.toDTMorphism.edgeIndex f ≠ M.toDTMorphism.edgeIndex e) :
    L.rowDen (L.source h) = M.toDTMorphism.edgeIndex e *
      (Finset.univ.erase (L.tree s)).lcm fun j ↦ (L.matrixRat (L.source h) j).den := by
  rw [L.rowDen_eq_lcm_erase _ (L.tree s), L.matrixRat_source_tree, ← hes,
    hM.den_edgeLengthMatrixRat_edgeMap hleaf he]
  refine Nat.Coprime.lcm_eq_mul (Nat.Coprime.coprime_dvd_right (Finset.lcm_dvd_prod _ _)
    (Nat.Coprime.prod_right fun j hj ↦ ?_))
  have hjs : L.tree.symm j ≠ M.toDTMorphism.edgeMap e := fun h' ↦
    (Finset.mem_erase.mp hj).1 (by rw [← h', Equiv.apply_symm_apply])
  rw [show L.matrixRat (L.source h) j =
      M.toDTMorphism.edgeLengthMatrixRat h (L.tree.symm j) by
    rw [← L.matrixRat_source_tree, Equiv.apply_symm_apply]]
  rcases hM.den_edgeLengthMatrixRat h (L.tree.symm j) with h1 | ⟨f, hf, hfj, h1⟩
  · rw [h1]
    exact Nat.coprime_one_right _
  · rw [h1]
    have hne := hother f hf (by rw [hfj, ← hes]; exact hjs)
    have hG := M.connected_graph
    have hcm := hM.isChangeMinimal
    have hfr := hM.hasFullRank
    have hdng := DTMorphism.IsChangeMinimal.danglingNoGlue M.toDTMorphism hG hcm hfr
    have h₁ := DTMorphism.edgeIndex_le_add_one hG M.isTree hcm hdng hM.ndDegree_le_three hfr
      he hf
    have h₂ := DTMorphism.edgeIndex_le_add_one hG M.isTree hcm hdng hM.ndDegree_le_three hfr
      hf he
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · rw [show M.toDTMorphism.edgeIndex e = M.toDTMorphism.edgeIndex f + 1 by omega]
      simp
    · rw [show M.toDTMorphism.edgeIndex f = M.toDTMorphism.edgeIndex e + 1 by omega]
      simp

omit [T.Loopless] [Fintype E(T)] in
/-- The other non-dangling edge at a divalent vertex `A` of `G̃` met by an edge `e` of `h`: it is
in `h` too. -/
theorem exists_ne_mem_ndEdges {h : E(combinatorialType M.graph)} {e : E(M.graph)}
    (he : e.val ∈ h.val) {A : V(M.graph)} (hA : M.graph.Inc e.val A.val)
    (hnd : M.graph.ndDegree A.val = 2) :
    e ∈ M.graph.ndEdges A.val ∧ ∃ f : E(M.graph), f ≠ e ∧ f ∈ M.graph.ndEdges A.val ∧
      f.val ∈ h.val := by
  have heD := mem_edgeSet_deleteDangling_of_mem he
  have heA : e ∈ M.graph.ndEdges A.val := ⟨hA, not_isDanglingEdge_of_mem heD⟩
  have h2 := hnd
  rw [ndDegree_eq_ncard_ndEdges, Set.ncard_eq_two] at h2
  obtain ⟨x, y, hxy, hE⟩ := h2
  have hother : ∃ f : E(M.graph), f ≠ e ∧ f ∈ M.graph.ndEdges A.val := by
    rw [hE] at heA ⊢
    rcases heA with rfl | rfl
    · exact ⟨y, hxy.symm, by simp⟩
    · exact ⟨x, hxy, by simp⟩
  obtain ⟨f, hfe, hfA⟩ := hother
  have hdeg : M.graph.deleteDangling.degree A.val = 2 := by
    rw [ndDegree, ← degree_eq_incidenceCount] at hnd
    exact hnd
  refine ⟨heA, f, hfe, hfA, ?_⟩
  have hfD : f.val ∈ E(M.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]
    exact ⟨f.prop, hfA.2⟩
  exact DTMorphism.mem_of_inc_of_degree_eq_two hdeg he hA hfD hfA.1

/-- The classification of the rows with an edge `e` above `s`, case (A): if an end `A` of `e`
has non-dangling valency 2 and `r(A) = 0`, the other edge `f` at `A` lies in `h`, off `s`, with
the index of `e` (Prop. 57, case (r0-nd2)), so the row's least common denominator is unchanged. -/
theorem IsFD.rowDen_eq_lcm_erase_of_r_eq_zero (hM : M.IsFD g) (L : M.Labelling m n)
    (h : E(combinatorialType M.graph)) {s : E(T)} {e : E(M.graph)} (he : e.val ∈ h.val)
    (hes : M.toDTMorphism.edgeMap e = s) {A : V(M.graph)} (hA : M.graph.Inc e.val A.val)
    (hnd : M.graph.ndDegree A.val = 2) (hr : M.toDTMorphism.r A = 0) :
    L.rowDen (L.source h) =
      (Finset.univ.erase (L.tree s)).lcm fun j ↦ (L.matrixRat (L.source h) j).den := by
  have hcm := hM.isChangeMinimal
  have hdng := DTMorphism.IsChangeMinimal.danglingNoGlue M.toDTMorphism M.connected_graph hcm
    hM.hasFullRank
  obtain ⟨heA, f, hfe, hfA, hf⟩ := exists_ne_mem_ndEdges he hA hnd
  obtain ⟨hinj, -, hidx⟩ := DTMorphism.local_r0_nd2 hcm hdng hr hnd
  refine hM.rowDen_eq_lcm_erase_of_edgeIndex_eq L h he hes hf (fun hfs ↦ hfe ?_)
    ((hidx f hfA).trans (hidx e heA).symm)
  exact hinj hfA heA (hfs.trans hes.symm)

/-- The classification of the rows with an edge `e` above `s`, case (B): if an end `A` of `e`
has non-dangling valency 2 and `r(A) = 1`, and the other end `X` of `e` is an end of `h` (not a
loop), the row's least common denominator is `|e|` times that off `s`. At `A` the index changes
(Prop. 57, case (r1-nd2)); it changes once along `h` (Prop. 2.25), so no other edge of `h` has
the index of `e`. -/
theorem IsFD.rowDen_eq_mul_lcm_erase_of_r_eq_one (hM : M.IsFD g) (L : M.Labelling m n)
    (h : E(combinatorialType M.graph))
    (hleaf : ∀ v : V(T), T.degree v.val = 1 → ¬ M.toDTMorphism.PassesAbove h v) {s : E(T)}
    {e : E(M.graph)} (he : e.val ∈ h.val) (hes : M.toDTMorphism.edgeMap e = s)
    {A : V(M.graph)} (hA : M.graph.Inc e.val A.val) (hnd : M.graph.ndDegree A.val = 2)
    (hr : M.toDTMorphism.r A = 1) {X Y : Σ v : V(T), Quotient (M.vertexRel v)}
    (hX : M.graph.Inc e.val X) (hXA : X ≠ A.val)
    (hXY : (combinatorialType M.graph).IsLink h.val X Y) (hne : X ≠ Y) :
    L.rowDen (L.source h) = M.toDTMorphism.edgeIndex e *
      (Finset.univ.erase (L.tree s)).lcm fun j ↦ (L.matrixRat (L.source h) j).den := by
  have hG := M.connected_graph
  have hcm := hM.isChangeMinimal
  have hfr := hM.hasFullRank
  have hdng := DTMorphism.IsChangeMinimal.danglingNoGlue M.toDTMorphism hG hcm hfr
  obtain ⟨heA, f, hfe, hfA, hf⟩ := exists_ne_mem_ndEdges he hA hnd
  obtain ⟨-, -, e₁, e₂, hE, -, hi₁, hi₂⟩ := DTMorphism.local_r1_nd2 hcm hdng hr hnd
  have hidx : M.toDTMorphism.edgeIndex e ≠ M.toDTMorphism.edgeIndex f := by
    rw [hE] at heA hfA
    rcases heA with rfl | rfl <;> rcases hfA with rfl | rfl <;> first | exact absurd rfl hfe | omega
  refine hM.rowDen_eq_mul_lcm_erase L h hleaf he hes fun k hk hks ↦ ?_
  have hke : k ≠ e := fun h' ↦ hks (h' ▸ hes)
  rw [DTMorphism.edgeIndex_eq_of_end hG M.isTree hcm hfr hM.ndDegree_le_three hXY hne he hf
    hfe.symm hX hA hfA.1 (Ne.symm hXA) hidx hk hke]
  exact Ne.symm hidx

end FD

namespace CompatibleMember

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {L : M.Labelling m m}

omit [(T.contract {t.val}).Loopless] in
/-- DV19, Lemma 69, for the row denominators: off the column of the contracted edge, the least
common denominator of a row is the same in every member of `P*(M₀)` as in `M`. -/
theorem lcm_erase_eq (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (i : Fin m) :
    ((Finset.univ.erase (L.tree t)).lcm fun j ↦ (N.labelling.matrixRat i j).den) =
      (Finset.univ.erase (L.tree t)).lcm fun j ↦ (L.matrixRat i j).den :=
  Finset.lcm_congr rfl fun j hj ↦ by
    rw [N.matrixRat_apply_of_ne hM hg hN i (Finset.ne_of_mem_erase hj)]

open Classical in
/-- Rule (U2): a member's tree has the leaves of `T₀`, plus one if the contracted edge `t'` ends
at a leaf (the tree `T_∅` of Case {w2}). The contracted vertex has valency at least 2 (DV19
§6.3), so contracting `t'` loses exactly its leaf ends, at most one. -/
theorem ncard_leaves (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) :
    {x | N.tree.degree x = 1}.ncard = {x | (T.contract {t.val}).degree x = 1}.ncard +
      if ∃ z, N.tree.Inc N.edge.val z ∧ N.tree.degree z = 1 then 1 else 0 := by
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  obtain ⟨f, -⟩ := N.compatibleAt.2.2.2.2.2
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
  have hw := two_le_degree_contract hM h hg N hN (x := ⟨x, hxy.left_mem⟩)
    (y := ⟨y, hxy.right_mem⟩) hxy
  have hl₀ := f.tree.ncard_setOf_degree_eq_one
  split_ifs with hleaf
  · obtain ⟨z, hz, hz1⟩ := hleaf
    rw [ncard_setOf_degree_eq_one_contract_of_inc hxy hxy.ne hw hz hz1, hl₀]
  · push Not at hleaf
    rw [ncard_setOf_degree_eq_one_contract_of_forall hxy hw hleaf, hl₀, add_zero]

end CompatibleMember

end GluingDatum

end DV19
