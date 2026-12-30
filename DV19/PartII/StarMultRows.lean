/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.StarMult
public import DV19.PartII.SplitPicture
public import DV19.PartIII.Loops

/-!
# The row factors of a member, read off its pictures (Var26, Prop. 4.8(1), rule (U1))

Rule (U1) for a member `N` of `P*(M₀)` through its pictures. Let `e_j` be an edge of the picture
of `N` at a vertex `A₀` of `G₀`, of size `a` and with the label `i` of its edge of `H`. Then the
least common denominator `d_i` of row `i` of `A_N` is `d⁰_i` (that of the row off the contracted
column) when some non-dangling edge `x` of `G₀` at `A₀` in the row `i` has `|x| = a`, and `a ·
d⁰_i` when none has and the contracted edge `t'` of `N` ends at no leaf.

The first case: the edge `Λ(x)` of `N` over `f(x)` is in the row of `e_j` (compatible labels) and
off `t'`, with index `|x| = a` (`DV19.GluingDatum.IsFD.rowDen_eq_lcm_erase_of_edgeIndex_eq`). The
second: an edge of the row next to `e_j` is off `t'` (pass-once), at a vertex `B_c` of the picture,
so it is `Λ(x)` for an edge `x` of `G₀` at `A₀` attached at `B_c`
(`DV19.GluingDatum.CompatibleMember.HasPictureVia.inc_cases`), in row `i`, of index `|x| ≠ a`. So
every edge next to `e_j` has another index, and then every other edge of the row has
(`DV19.DTMorphism.edgeIndex_ne_of_forall_adj`, Var26's Prop. 2.25 along the path of the row), and
`DV19.GluingDatum.IsFD.rowDen_eq_mul_lcm_erase` applies.

## Main statements

* `DV19.DTMorphism.edgeIndex_ne_of_forall_adj`.
* `DV19.GluingDatum.CompatibleMember.rowDen_eq_lcm_erase_of_hasPictureVia`,
  `DV19.GluingDatum.CompatibleMember.rowDen_eq_mul_lcm_erase_of_hasPictureVia`,
  `DV19.GluingDatum.CompatibleMember.rowDen_eq_ite_mul_of_hasPictureVia`: (G*).
* `DV19.GluingDatum.CompatibleMember.prod_rowDen_eq`: rule (U) for `D_N`, when the contracted edge
  ends at no leaf, `D_N = D⁰ · ∏ F(p)` over the pairs `p` of the picture at the vertex with
  `r₀ > 0`; `DV19.GluingDatum.CompatibleMember.prod_rowDen_eq_of_leaf`: `D_N = D⁰` on `T_∅`.
* `DV19.GluingDatum.W2.R2.M1k.sum_signedMult_eq_zero`: the test case {w2-r2-nd3-M-1k} of
  Prop. 4.8(1), from the B row `DV19.GluingDatum.W2.R2.M1k.balance` and rule (U); likewise
  `R2.M11`, `R2.Mkk`, `R2.P.sum_signedMult_eq_zero`, through the member lemmas
  `DV19.GluingDatum.W2.signedMult_eq_of_ncard_eq_zero` (`T_∅`) and
  `DV19.GluingDatum.W2.R2.signedMult_eq_of_ncard_eq_one` (`T₂`).
* `DV19.GluingDatum.W3.T2Eq.sum_signedMult_eq_zero`,
  `DV19.GluingDatum.W3.T2Gt.sum_signedMult_eq_zero` (with the edges at `A₀` in different edges
  of `H(M)`, `hℓne`, to discharge in `star_trivalent`),
  `DV19.GluingDatum.W3.T3.sum_signedMult_eq_zero`, `DV19.GluingDatum.W3.Nd2.sum_signedMult_eq_zero`
  (through `DV19.GluingDatum.W3.signedMult_eq_of_three_le`) and
  `DV19.GluingDatum.W4.sum_signedMult_eq_zero` (every row unchanged).
* `DV19.GluingDatum.W2.R1.sum_signedMult_eq_zero` (both members on `T₂`, every picture edge
  continuing an edge of its size: `DV19.GluingDatum.CompatibleMember.prod_rowDen_eq_of_factor_one`),
  with `W2.R1.Nd3.factor_one`, `W2.R1.Nd2.factor_one` from the C rows.
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  {φ : DTMorphism G T}

/-- Var26, Prop. 2.25 along an edge `h` of `H(φ)` (not a loop): if every edge of `h` next to `e`
has another index than `e`, so has every other edge of `h`. Along the path of `h` the indices are
monotone, so an edge `g` of the index of `e` would give the edge next to `e` on the way to `g` the
same index. -/
theorem edgeIndex_ne_of_forall_adj [Finite V(G)] [Finite E(G)] [Fintype E(T)] (hG : G.Connected)
    (hT : T.IsTree) (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank)
    (hnd3 : ∀ x, G.ndDegree x ≤ 3) {h : E(combinatorialType G)} {x y : α}
    (hxy : (combinatorialType G).IsLink h.val x y) (hne : x ≠ y) {e : E(G)} (he : e.val ∈ h.val)
    (hadj : ∀ f : E(G), f.val ∈ h.val → f ≠ e → ∀ z, G.Inc e.val z → G.Inc f.val z →
      φ.edgeIndex f ≠ φ.edgeIndex e)
    {g : E(G)} (hg : g.val ∈ h.val) (hge : g ≠ e) : φ.edgeIndex g ≠ φ.edgeIndex e := by
  classical
  obtain ⟨p, hp, hpe, -, -, -⟩ := exists_isPath_of_isLink_combinatorialType hxy hne
  have hnodup := p.edges_nodup_of_support_nodup ((Walk.isPath_def _).mp hp)
  have hpos : 0 < p.length := by
    rw [← Walk.length_edges]
    exact List.length_pos_of_mem ((hpe _).mpr he)
  have hxV : x ∈ V(G) := p.support_subset_vertexSet_of_pos hpos x p.start_mem_support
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
  obtain ⟨-, -, hmono⟩ := edgeIndex_two_values_aux hG hT hcm hfr hnd3 h B E hEinj hlink hmem
  obtain ⟨i₀, hi₀, hi₀e⟩ := (hmem _).mp he
  obtain ⟨j, hj, hjg⟩ := (hmem _).mp hg
  have he₀ : E i₀ = e := Subtype.ext hi₀e
  have hg₀ : E j = g := Subtype.ext hjg
  have hji : j ≠ i₀ := fun h' ↦ hge (by rw [← hg₀, ← he₀, h'])
  intro heq
  rw [← hg₀, ← he₀] at heq
  rcases Nat.lt_or_gt_of_ne hji with hlt | hlt
  · -- `g` before `e`: the edge `E (i₀ - 1)` next to `e` has the index of `e`
    have hi1 : i₀ - 1 + 1 = i₀ := by omega
    have hl₁ := hlink (i₀ - 1) (by omega)
    rw [hi1] at hl₁
    have hne₁ : E (i₀ - 1) ≠ e := fun h' ↦ by
      have := hEinj _ _ (by omega) hi₀ (h'.trans he₀.symm)
      omega
    refine hadj (E (i₀ - 1)) ((hmem _).mpr ⟨_, by omega, rfl⟩) hne₁ (B i₀).val
      (he₀ ▸ (hlink i₀ hi₀).inc_left) hl₁.inc_right ?_
    rw [← he₀]
    rcases hmono with hm | hm
    · have := hm j (i₀ - 1) (by omega) (by omega)
      have := hm (i₀ - 1) i₀ (by omega) hi₀
      omega
    · have := hm j (i₀ - 1) (by omega) (by omega)
      have := hm (i₀ - 1) i₀ (by omega) hi₀
      omega
  · -- `g` after `e`: the edge `E (i₀ + 1)` next to `e` has the index of `e`
    have hne₁ : E (i₀ + 1) ≠ e := fun h' ↦ by
      have := hEinj _ _ (by omega) hi₀ (h'.trans he₀.symm)
      omega
    refine hadj (E (i₀ + 1)) ((hmem _).mpr ⟨_, by omega, rfl⟩) hne₁ (B (i₀ + 1)).val
      (he₀ ▸ (hlink i₀ hi₀).inc_right) (hlink (i₀ + 1) (by omega)).inc_left ?_
    rw [← he₀]
    rcases hmono with hm | hm
    · have := hm i₀ (i₀ + 1) (by omega) (by omega)
      have := hm (i₀ + 1) j (by omega) hj
      omega
    · have := hm i₀ (i₀ + 1) (by omega) (by omega)
      have := hm (i₀ + 1) j (by omega) hj
      omega

end DTMorphism

namespace GluingDatum

section FD

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ}
  {M : GluingDatum T d} {m n : ℕ}

/-- The classification of the rows with an edge `e` above `s`, case (A) at both ends: if both
ends of `e` have `r = 0` and the row of `h` does not lie wholly above `s`, the row's least common
denominator is unchanged. An end of non-dangling valency 2 is case (r0-nd2)
(`DV19.GluingDatum.IsFD.rowDen_eq_lcm_erase_of_r_eq_zero`); if neither end is divalent in `G̃`,
`h` is the chain `{e}`, above `s`. -/
theorem IsFD.rowDen_eq_lcm_erase_of_isLink_of_r_eq_zero (hM : M.IsFD g) (L : M.Labelling m n)
    (h : E(combinatorialType M.graph)) {s : E(T)} {e : E(M.graph)} (he : e.val ∈ h.val)
    (hes : M.toDTMorphism.edgeMap e = s) {A B : V(M.graph)}
    (hAB : M.graph.IsLink e.val A.val B.val) (hrA : M.toDTMorphism.r A = 0)
    (hrB : M.toDTMorphism.r B = 0) (hout : ∃ f ∈ h.val, f.1 ≠ s) :
    L.rowDen (L.source h) =
      (Finset.univ.erase (L.tree s)).lcm fun j ↦ (L.matrixRat (L.source h) j).den := by
  by_cases hA2 : M.graph.ndDegree A.val = 2
  · exact hM.rowDen_eq_lcm_erase_of_r_eq_zero L h he hes hAB.inc_left hA2 hrA
  by_cases hB2 : M.graph.ndDegree B.val = 2
  · exact hM.rowDen_eq_lcm_erase_of_r_eq_zero L h he hes hAB.inc_right hB2 hrB
  exfalso
  obtain ⟨f, hf, hfs⟩ := hout
  have hsub : chain M.graph e.val ⊆ {e.val} := by
    refine chain_subset_of_forall_chainStep (fun a b hab ha ↦ ?_) rfl
    obtain ⟨z, hz, haz, -⟩ := hab
    rw [Set.mem_singleton_iff] at ha
    subst ha
    have hz' : M.graph.ndDegree z = 2 := by rw [ndDegree, ← degree_eq_incidenceCount]; exact hz
    rcases (deleteDangling_inc_iff.mp haz).1.eq_or_eq_of_isLink hAB with rfl | rfl
    · exact absurd hz' hA2
    · exact absurd hz' hB2
  have hfe := hsub ((val_eq_chain_of_mem he) ▸ hf)
  rw [Set.mem_singleton_iff] at hfe
  subst hfe
  exact hfs hes

end FD

end GluingDatum

namespace GluingDatum

namespace CompatibleMember

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {L : M.Labelling m m}

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Compatible labels (Def. 68) through the edge `Λ(x)` of the member over `f(x)`: the edge of
`H(M)` through a sheet `[x, j]` of an edge `x` of `G₀` and the edge of `H(N)` through `Λ(x)` have
the same label. -/
theorem source_eq_of_mem_edgeOver (N : CompatibleMember L M₀) {f : M₀.Iso N.limit}
    (hf : CompatibleVia L N.labelling f) {x : E(M₀.graph)} {j : Fin d}
    (hj : Quotient.mk _ j = x.val.2) {h₀ : E(combinatorialType M.graph)}
    (h₀mem : (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
      h₀.val)
    {h : E(combinatorialType N.datum.graph)}
    (hmem : N.isLimit.edgeOver (f.graphEdge x.val) ∈ h.val) :
    L.source h₀ = N.labelling.source h := by
  obtain ⟨⟨s, c⟩, hx⟩ := x
  dsimp only at hj h₀mem hmem
  subst hj
  exact hf.2 h₀ h s j h₀mem hmem

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The edge of `G` over an edge `[s, c]` of `G₀`, for a representative `j` of `c`, is `[s, j]`. -/
theorem _root_.DV19.GluingDatum.IsLimit.edgeOver_eq_mk (h : M₀.IsLimit M)
    {x : Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s)} {j : Fin d}
    (hj : Quotient.mk _ j = x.2) : h.edgeOver x = ⟨ofContractEdge x.1, Quotient.mk _ j⟩ := by
  obtain ⟨s, c⟩ := x
  dsimp only at hj ⊢
  subst hj
  rfl

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The edge `Λ(x)` of the member over `f(x)`, for a non-dangling edge `x` of `G₀`, as an edge of
`G^(q)`: non-dangling, of index `|x|`. -/
theorem edgeOver_graphEdge_spec (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
    (hgN : N.limit.graph.genus = N.datum.graph.genus) {x : E(M₀.graph)}
    (hx : ¬ M₀.graph.IsDanglingEdge x.val) :
    N.isLimit.edgeOver (f.graphEdge x.val) ∈ E(N.datum.graph.deleteDangling) ∧
      N.datum.edgeIndex ⟨N.isLimit.edgeOver (f.graphEdge x.val), N.datum.mem_edgeSet_graph' _⟩ =
        M₀.edgeIndex x := by
  refine ⟨?_, ?_⟩
  · rw [edgeSet_deleteDangling]
    refine ⟨N.datum.mem_edgeSet_graph' _, fun hd ↦ hx ?_⟩
    change N.datum.graph.IsDanglingEdge _ at hd
    rwa [N.isLimit.isDanglingEdge_edgeOver_iff hgN, Iso.isDanglingEdge_graphEdge_iff] at hd
  · have h1 : (⟨N.isLimit.edgeOver (f.graphEdge x.val), N.datum.mem_edgeSet_graph' _⟩ :
        E(N.datum.graph)) = ⟨N.isLimit.edgeOver (f.toGraphIso.edgeEquiv x).val,
          N.datum.mem_edgeSet_graph' _⟩ :=
      Subtype.ext (by rw [f.toGraphIso_edgeEquiv_apply])
    rw [h1, N.isLimit.edgeIndex_edgeOver, f.edgeIndex_toGraphIso]

omit [(T.contract {t.val}).Loopless] in
/-- Rule (U1), the unchanged case, read off a picture: if the edge `e_i` of the picture of the
member `N` at `A₀` has the label of the edge of `H(M)` through a non-dangling edge `x` of `G₀` at
`A₀`, and `|e_i| = |x|`, the least common denominator of row `λ(e_i)` of `A_N` is that of the row
off the contracted column. The edge `Λ(x)` of `N` over `f(x)` lies in the same row (compatible
labels), off the contracted edge, with index `|x|`. -/
theorem rowDen_eq_lcm_erase_of_hasPictureVia (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus) (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) (hNFD : N.datum.IsFD g) {f : M₀.Iso N.limit}
    (hf : CompatibleVia L N.labelling f) {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) (i : Fin P.length) {x : E(M₀.graph)}
    (hx : x ∈ M₀.graph.ndEdges A₀.val)
    (hxl : ∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧ ∃ h₀ : E(combinatorialType M.graph),
      (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
        h₀.val ∧ L.source h₀ = P.edgeLabel i)
    (hk : M₀.edgeIndex x = P.edgeSize i) :
    N.labelling.rowDen (P.edgeLabel i) =
      (Finset.univ.erase (N.labelling.tree N.edge)).lcm fun c ↦
        (N.labelling.matrixRat (P.edgeLabel i) c).den := by
  obtain ⟨B, e, -, -, -, her, -, -, hsize, hlab, -⟩ := hP
  obtain ⟨hh, hih, hhl⟩ := hlab i
  obtain ⟨j, hj, h₀, h₀mem, h₀l⟩ := hxl
  have hgN := N.genus_limit hM hg hN f
  obtain ⟨hΛD, hΛi⟩ := N.edgeOver_graphEdge_spec f hgN hx.2
  set Λ := N.isLimit.edgeOver (f.graphEdge x.val)
  set h₂ : E(combinatorialType N.datum.graph) := ⟨chain _ Λ,
    chain_mem_edgeSet_combinatorialType N.datum.connected_graph hNFD.two_le_genus hΛD⟩
  have hΛh₂ : Λ ∈ h₂.val := mem_chain_self hΛD
  have h₂eq : h₂ = hh := N.labelling.source.injective (by
    rw [← N.source_eq_of_mem_edgeOver hf hj h₀mem hΛh₂, h₀l, hhl])
  rw [← hhl]
  refine hNFD.rowDen_eq_lcm_erase_of_edgeIndex_eq N.labelling hh (e := e i)
    (f := ⟨Λ, N.datum.mem_edgeSet_graph' _⟩) hih ((her (e i)).mp ⟨i, rfl⟩).1.1 (h₂eq ▸ hΛh₂)
    (fun h' ↦ (f.tree.edgeEquiv x.val.1).prop.2 (congrArg Subtype.val h')) ?_
  change N.datum.edgeIndex _ = N.datum.edgeIndex (e i)
  rw [hΛi, hsize i, hk]

omit [(T.contract {t.val}).Loopless] in
/-- Rule (U1), the changed case, read off a picture: if the contracted edge `t'` of the member
`N` ends at no leaf, and no non-dangling edge `x` of `G₀` at `A₀` with the label of the edge
`e_i` of the picture has `|x| = |e_i|`, the least common denominator of row `λ(e_i)` of `A_N` is
`|e_i|` times that of the row off the contracted column. An edge of the row next to `e_i` is off
`t'` (pass-once), at a vertex of the picture, so it is the edge `Λ(x)` over `f(x)` for an edge
`x` attached there (`HasPictureVia.inc_cases`), in the row of `e_i`, of index `|x| ≠ |e_i|`; then
no edge of the row off `t'` has index `|e_i|` (`DV19.DTMorphism.edgeIndex_ne_of_forall_adj`). A
row above a leaf has all indices 1. -/
theorem rowDen_eq_mul_lcm_erase_of_hasPictureVia (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) (hNFD : N.datum.IsFD g) {f : M₀.Iso N.limit}
    (hf : CompatibleVia L N.labelling f) {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) (i : Fin P.length)
    (hleaf : ∀ z, N.tree.Inc N.edge.val z → N.tree.degree z ≠ 1)
    (hno : ∀ x ∈ M₀.graph.ndEdges A₀.val, (∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧
      ∃ h₀ : E(combinatorialType M.graph),
        (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h₀.val ∧ L.source h₀ = P.edgeLabel i) → M₀.edgeIndex x ≠ P.edgeSize i) :
    N.labelling.rowDen (P.edgeLabel i) = P.edgeSize i *
      (Finset.univ.erase (N.labelling.tree N.edge)).lcm fun c ↦
        (N.labelling.matrixRat (P.edgeLabel i) c).den := by
  obtain ⟨B, e, hB, -, hBr, her, hl, -, hsize, hlab, hatt⟩ := hP
  obtain ⟨hh, hih, hhl⟩ := hlab i
  have hgN := N.genus_limit hM hg hN f
  have hes : N.datum.toDTMorphism.edgeMap (e i) = N.edge := ((her (e i)).mp ⟨i, rfl⟩).1.1
  rw [← hhl, ← hsize i]
  by_cases hpa : ∃ v : V(N.tree), N.tree.degree v.val = 1 ∧
      N.datum.toDTMorphism.PassesAbove hh v
  · -- above a leaf: every index of the row is 1, and so is its denominator
    obtain ⟨v, hv, hpv⟩ := hpa
    have h1 : N.datum.edgeIndex (e i) = 1 := hNFD.edgeIndex_eq_one_of_passesAbove hv hpv hih
    have hr1 := hNFD.rowDen_eq_one_of_passesAbove N.labelling hh hv hpv
    have hdvd : ((Finset.univ.erase (N.labelling.tree N.edge)).lcm fun c ↦
        (N.labelling.matrixRat (N.labelling.source hh) c).den) ∣ 1 := by
      rw [← hr1, N.labelling.rowDen_eq_lcm_erase _ (N.labelling.tree N.edge)]
      exact Nat.dvd_lcm_right _ _
    rw [hr1, h1, Nat.dvd_one.mp hdvd]
  push Not at hpa
  refine hNFD.rowDen_eq_mul_lcm_erase N.labelling hh hpa hih hes fun g' hg' hgs ↦ ?_
  -- the row is not a loop of `H(N)`: a loop lies above an edge at a leaf
  obtain ⟨X, Y, hXY⟩ := exists_isLink_of_mem_edgeSet hh.prop
  have hXY' : X ≠ Y := by
    rintro rfl
    obtain ⟨s, ⟨w, hw, hw1⟩, hall⟩ := N.datum.toDTMorphism.exists_leafEdge_of_isLoopAt
      N.datum.connected_graph N.datum.isTree hNFD.isChangeMinimal hNFD.hasFullRank
      (h := hh) hXY
    have hs := (hall (e i) hih).symm.trans hes
    subst hs
    exact hleaf w.val hw hw1
  have hpo := DTMorphism.IsChangeMinimal.passOnce _ N.datum.connected_graph N.datum.isTree
    hNFD.isChangeMinimal hNFD.hasFullRank
  have hleafT : ∀ w : V(N.tree), N.tree.Inc N.edge.val w.val → N.tree.degree w.val ≠ 1 :=
    fun w hw ↦ hleaf w.val hw
  refine DTMorphism.edgeIndex_ne_of_forall_adj N.datum.connected_graph N.datum.isTree
    hNFD.isChangeMinimal hNFD.hasFullRank hNFD.ndDegree_le_three hXY hXY' hih ?_ hg'
    (fun h' ↦ hgs (h' ▸ hes))
  intro f' hf' hfe z hez hfz
  -- `z` is an end of `e_i`, a vertex `B c` of the picture
  obtain ⟨c, rfl⟩ : ∃ c, z = (B c).val := by
    rcases hez.eq_or_eq_of_isLink (hl i) with rfl | rfl
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  have hfnd : ¬ N.datum.graph.IsDanglingEdge f'.val :=
    not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem hf')
  rcases HasPictureVia.inc_cases hgN hB hBr her hl hatt hfz hfnd with ⟨j', -, rfl⟩ | ⟨x, -, hfx⟩
  · -- another edge of the picture: above `t'`, so it is `e_i` (pass-once)
    exact absurd (N.datum.toDTMorphism.eq_of_passOnceAt (hpo hh) hleafT hf'
      ((her (e j')).mp ⟨j', rfl⟩).1.1 hih hes) hfe
  · -- the edge `Λ(x)` over `f(x)`, in the row of `e_i`
    obtain ⟨j, hj⟩ := Quotient.exists_rep x.val.val.2
    have hLD : h.edgeOver x.val.val ∈ E(M.graph.deleteDangling) := by
      rw [edgeSet_deleteDangling]
      exact ⟨M.mem_edgeSet_graph' _, (h.isDanglingEdge_edgeOver_iff hg _).not.mpr x.prop.2⟩
    have h₀mem : (⟨ofContractEdge x.val.val.1, Quotient.mk _ j⟩ :
        Σ s : E(T), Quotient (M.edgeRel s)) ∈ chain M.graph (h.edgeOver x.val.val) := by
      rw [← h.edgeOver_eq_mk hj]
      exact mem_chain_self hLD
    have hl₀ := N.source_eq_of_mem_edgeOver hf hj
      (h₀ := ⟨_, chain_mem_edgeSet_combinatorialType M.connected_graph hM.two_le_genus hLD⟩)
      h₀mem (h := hh) (hfx ▸ hf')
    have hidx := hno x.val x.prop ⟨j, hj, _, h₀mem, hl₀.trans hhl⟩
    obtain ⟨-, hΛi⟩ := N.edgeOver_graphEdge_spec f hgN x.prop.2
    have hf'eq : f' = ⟨N.isLimit.edgeOver (f.graphEdge x.val.val), N.datum.mem_edgeSet_graph' _⟩ :=
      Subtype.ext hfx
    rw [hf'eq]
    change N.datum.edgeIndex _ ≠ N.datum.edgeIndex (e i)
    rw [hΛi, hsize i]
    exact hidx

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- At a trivalent wall (`|E(H(M₀))| = m`) no edge of `H(N)` lies wholly above the contracted edge
of a member: the limit keeps every edge of `H`
(`DV19.GluingDatum.IsLimit.card_edgeSet_combinatorialType`). -/
theorem exists_fst_ne_of_card_eq (N : CompatibleMember L M₀)
    (hgN : N.limit.graph.genus = N.datum.graph.genus) (f : M₀.Iso N.limit)
    (hH : Nat.card E(combinatorialType M₀.graph) = m) (hh : E(combinatorialType N.datum.graph)) :
    ∃ e ∈ hh.val, e.1 ≠ N.edge := by
  classical
  have : Finite E(combinatorialType N.datum.graph) := Finite.of_equiv _ N.labelling.source.symm
  have := Fintype.ofFinite E(combinatorialType N.datum.graph)
  set P : E(combinatorialType N.datum.graph) → Prop :=
    fun H ↦ ∃ e ∈ H.val, e ∉ N.datum.edgesAbove N.edge
  have hc : Nat.card E(combinatorialType N.limit.graph) = Nat.card {H // P H} :=
    N.isLimit.card_edgeSet_combinatorialType hgN
  have h3 := Nat.card_congr f.typeEdgeEquiv
  have hall : Fintype.card E(combinatorialType N.datum.graph) = m := by
    rw [Fintype.card_congr N.labelling.source, Fintype.card_fin]
  have hcompl := Fintype.card_subtype_compl P
  rw [Nat.card_eq_fintype_card (α := {H // P H})] at hc
  have h0 : Fintype.card {H // ¬ P H} = 0 := by omega
  by_contra hne
  push Not at hne
  exact (Fintype.card_eq_zero_iff.mp h0).false ⟨hh, fun ⟨e, he, hne'⟩ ↦ hne' (hne e he)⟩

open Classical in
omit [(T.contract {t.val}).Loopless] in
/-- (G*): rule (U1) for the row of an edge `e_i` of a picture, when the contracted edge ends at
no leaf. The factor is `1` if a non-dangling edge `x` of `G₀` at `A₀` in that row has `|x| =
|e_i|`, else `|e_i|`. -/
theorem rowDen_eq_ite_mul_of_hasPictureVia (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) (hNFD : N.datum.IsFD g) {f : M₀.Iso N.limit}
    (hf : CompatibleVia L N.labelling f) {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) (i : Fin P.length)
    (hleaf : ∀ z, N.tree.Inc N.edge.val z → N.tree.degree z ≠ 1) :
    N.labelling.rowDen (P.edgeLabel i) =
      (if ∃ x ∈ M₀.graph.ndEdges A₀.val, (∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧
          ∃ h₀ : E(combinatorialType M.graph),
            (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
              h₀.val ∧ L.source h₀ = P.edgeLabel i) ∧ M₀.edgeIndex x = P.edgeSize i
        then 1 else P.edgeSize i) *
      (Finset.univ.erase (N.labelling.tree N.edge)).lcm fun c ↦
        (N.labelling.matrixRat (P.edgeLabel i) c).den := by
  split_ifs with hc
  · obtain ⟨x, hx, hxl, hk⟩ := hc
    rw [one_mul]
    exact N.rowDen_eq_lcm_erase_of_hasPictureVia hM hg hN hNFD hf hP i hx hxl hk
  · push Not at hc
    exact N.rowDen_eq_mul_lcm_erase_of_hasPictureVia hM h hg hN hNFD hf hP i hleaf hc

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Pass-once for a picture: if the contracted edge of the member ends at no leaf, the edges of a
picture lie in different edges of `H(N)`, so their labels differ. -/
theorem HasPictureVia.edgeLabel_injective {N : CompatibleMember L M₀} (hNFD : N.datum.IsFD g)
    {f : M₀.Iso N.limit} {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P)
    (hleaf : ∀ z, N.tree.Inc N.edge.val z → N.tree.degree z ≠ 1) :
    Function.Injective P.edgeLabel := by
  obtain ⟨B, e, -, he, -, her, -, -, -, hlab, -⟩ := hP
  choose hrow hrowmem hrowl using hlab
  have hes : ∀ i, N.datum.toDTMorphism.edgeMap (e i) = N.edge := fun i ↦
    ((her (e i)).mp ⟨i, rfl⟩).1.1
  have hpo := DTMorphism.IsChangeMinimal.passOnce _ N.datum.connected_graph N.datum.isTree
    hNFD.isChangeMinimal hNFD.hasFullRank
  intro i i' hii
  have hr : hrow i = hrow i' :=
    N.labelling.source.injective ((hrowl i).trans (hii.trans (hrowl i').symm))
  exact he (N.datum.toDTMorphism.eq_of_passOnceAt (hpo (hrow i)) (fun w hw ↦ hleaf w.val hw)
    (hrowmem i) (hes i) (hr ▸ hrowmem i') (hes i'))

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The labels in the `edgeData` of a picture are distinct, when the contracted edge of the member
ends at no leaf (`HasPictureVia.edgeLabel_injective`). -/
theorem HasPictureVia.nodup_edgeData_snd {N : CompatibleMember L M₀} (hNFD : N.datum.IsFD g)
    {f : M₀.Iso N.limit} {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P)
    (hleaf : ∀ z, N.tree.Inc N.edge.val z → N.tree.degree z ≠ 1) :
    (P.edgeData.map Prod.snd).Nodup := by
  rw [LocalPicture.edgeData, Multiset.map_map]
  exact Finset.univ.nodup.map (hP.edgeLabel_injective hNFD hleaf)

/-- Rule (U1) for a row of a member with no edge above `t'` at a vertex of `G₀` with `r₀ > 0`: if
every vertex `A` of `G₀` above `w₀` whose fibre holds a non-dangling edge of the row above `t'`
has `r₀(A) = 0`, the row's least common denominator is that off the contracted column. Its entry
there is an integer, or the edge above `t'` has both ends with `r = 0` (Prop. 64) and the row does
not lie wholly above `t'` (`|E(H(M₀))| = m`). -/
theorem rowDen_eq_lcm_erase_of_forall_r_eq_zero (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {u v : V(T)} (huv : T.IsLink t.val u.val v.val) (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) (hNFD : N.datum.IsFD g) (f : M₀.Iso N.limit)
    (hh : E(combinatorialType N.datum.graph))
    (hr0 : ∀ A : V(M₀.graph), (∃ e : E(N.datum.graph), e.val ∈ hh.val ∧
      e ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A)) →
      M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u → M₀.toDTMorphism.r A = 0) :
    N.labelling.rowDen (N.labelling.source hh) =
      (Finset.univ.erase (N.labelling.tree N.edge)).lcm fun c ↦
        (N.labelling.matrixRat (N.labelling.source hh) c).den := by
  have hgN := N.genus_limit hM hg hN f
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hcmN := hN.1.2.2.1
  obtain ⟨x, y, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  rcases hNFD.den_edgeLengthMatrixRat hh N.edge with h1 | ⟨e', he', he's, -⟩
  · rw [N.labelling.rowDen_eq_lcm_erase _ (N.labelling.tree N.edge),
      N.labelling.matrixRat_source_tree, h1, Nat.lcm_one_left]
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet e'.prop
  set A'' : V(N.limit.graph) := ⟨N.isLimit.below a, by rw [vertexSet_graph]; trivial⟩
  have he'A : e' ∈ N.edgesAboveInto A'' :=
    ⟨he's, ⟨a, hab.left_mem⟩, hab.inc_left, (N.isLimit.contractsTo_iff_below_eq _ _).mpr rfl⟩
  have hnd' : ¬ N.datum.graph.IsDanglingEdge e'.val :=
    not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem he')
  set A := f.toGraphIso.vertexEquiv.symm A''
  have hAA : f.toGraphIso.vertexEquiv A = A'' := Equiv.apply_symm_apply _ _
  obtain ⟨-, hvx⟩ := N.of_mem_edgesAboveInto hgN he'A hnd' hxy.inc_left
  have hvm : M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u := by
    have hv := hvx
    rw [← hAA, N.vertexMap_vertexEquiv,
      ← N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy] at hv
    exact f.tree.vertexEquiv.injective hv
  have hrA'' : N.limit.toDTMorphism.r A'' = 0 := by
    rw [← hAA, f.r_toGraphIso]
    exact hr0 A ⟨e', he', hAA ▸ he'A⟩ hvm
  have hrB : ∀ b' : V(N.datum.graph), N.isLimit.below b'.val = A''.val →
      N.datum.toDTMorphism.r b' = 0 := fun b' hb' ↦ by
    have h1 := N.isLimit.r_le_of_contractsTo hxy hgN A'' hvx
      ((N.isLimit.contractsTo_iff_below_eq _ _).mpr hb')
    have h2 := N.datum.toDTMorphism.r_nonneg b'
    omega
  exact hNFD.rowDen_eq_lcm_erase_of_isLink_of_r_eq_zero N.labelling hh he' he's
    (A := ⟨a, hab.left_mem⟩) (B := ⟨b, hab.right_mem⟩) hab (hrB _ rfl)
    (hrB _ (N.isLimit.below_eq_of_contractLink ⟨e'.val, he's, hab⟩).symm)
    (N.exists_fst_ne_of_card_eq hgN f hH hh)

/-- Rule (U) when every vertex of `G₀` above `w₀` has `r₀ = 0` (Case {w4}): `D_N = D⁰`. -/
theorem prod_rowDen_eq_of_forall_r_eq_zero (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {u v : V(T)} (huv : T.IsLink t.val u.val v.val) (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) (hNFD : N.datum.IsFD g) (f : M₀.Iso N.limit)
    (hr0 : ∀ A : V(M₀.graph),
      M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u → M₀.toDTMorphism.r A = 0) :
    ∏ i, N.labelling.rowDen i =
      ∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den := by
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  obtain ⟨hh, rfl⟩ := N.labelling.source.surjective r
  rw [N.rowDen_eq_lcm_erase_of_forall_r_eq_zero hM h hg hH huv hN hNFD f hh fun A _ ↦ hr0 A,
    ← N.compatibleAt.2.2.1]
  exact N.lcm_erase_eq hM hg hN _

/-- Rule (U) when every picture edge at a vertex with `r₀ > 0` continues an edge at that vertex
of its own size (Cases {w2-r1}): every row keeps its denominator, `D_N = D⁰`. A row with an edge
above `t'` at such a vertex is unchanged by (G*), the others because both ends have `r = 0`. -/
theorem prod_rowDen_eq_of_factor_one (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {u v : V(T)} (huv : T.IsLink t.val u.val v.val) (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) (hNFD : N.datum.IsFD g) {f : M₀.Iso N.limit}
    (hf : CompatibleVia L N.labelling f)
    (hr : ∀ A : V(M₀.graph), M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u →
      M₀.toDTMorphism.r A = 0 ∨ ∃ P : LocalPicture M₀ A m, N.HasPictureVia f A P ∧
        ∀ i, ∃ x ∈ M₀.graph.ndEdges A.val, (∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧
          ∃ h₀ : E(combinatorialType M.graph),
            (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
              h₀.val ∧ L.source h₀ = P.edgeLabel i) ∧ M₀.edgeIndex x = P.edgeSize i) :
    ∏ i, N.labelling.rowDen i =
      ∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den := by
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  obtain ⟨hh, rfl⟩ := N.labelling.source.surjective r
  rw [← N.lcm_erase_eq hM hg hN, N.compatibleAt.2.2.1]
  by_cases hex : ∃ A : V(M₀.graph), M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u ∧
      M₀.toDTMorphism.r A ≠ 0 ∧ ∃ e : E(N.datum.graph), e.val ∈ hh.val ∧
        e ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A)
  · obtain ⟨A, hvm, hrA, e', he', he'A⟩ := hex
    obtain ⟨P, hP, hfac⟩ := (hr A hvm).resolve_left hrA
    have hP' := hP
    obtain ⟨B, e, -, -, -, her, -, -, -, hlab, -⟩ := hP'
    have hnd' : ¬ N.datum.graph.IsDanglingEdge e'.val :=
      not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem he')
    obtain ⟨i, rfl⟩ := (her e').mpr ⟨he'A, hnd'⟩
    obtain ⟨h', hih', hl'⟩ := hlab i
    have hhh : hh = h' :=
      Subtype.ext ((val_eq_chain_of_mem he').trans (val_eq_chain_of_mem hih').symm)
    obtain ⟨x, hx, hxl, hk⟩ := hfac i
    rw [hhh, hl']
    exact N.rowDen_eq_lcm_erase_of_hasPictureVia hM hg hN hNFD hf hP i hx hxl hk
  · exact N.rowDen_eq_lcm_erase_of_forall_r_eq_zero hM h hg hH huv hN hNFD f hh
      fun A ⟨e', he', he'A⟩ hvm ↦ by
        by_contra hrA
        exact hex ⟨A, hvm, hrA, e', he', he'A⟩

open Classical in
/-- Rule (U) for a member whose contracted edge ends at no leaf: `D_N = D⁰ · ∏ F(p)` over the
pairs `p = (|e|, λ)` of the picture at the vertex `A₀`, when every other vertex of `G₀` above
`w₀` has `r₀ = 0`. Here `D⁰ = ∏_i d⁰_i` is common to all members
(`DV19.GluingDatum.CompatibleMember.lcm_erase_eq`), and `F(p)` is `1` when a non-dangling edge
`x` of `G₀` at `A₀` in the row `λ` has `|x| = |e|`, else `|e|`. A row with no edge above `t'` is
unchanged (its entry there is 0); a row with an edge above `t'` at another vertex of `G₀` is
unchanged (both ends have `r = 0`); the rows of the edges of the picture are distinct (pass-once)
and given by (G*). -/
theorem prod_rowDen_eq (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (hNFD : N.datum.IsFD g) {f : M₀.Iso N.limit} (hf : CompatibleVia L N.labelling f)
    (hleaf : ∀ z, N.tree.Inc N.edge.val z → N.tree.degree z ≠ 1) {A₀ : V(M₀.graph)}
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P)
    (hr0 : ∀ A : V(M₀.graph), A ≠ A₀ →
      M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u → M₀.toDTMorphism.r A = 0) :
    ∏ i, N.labelling.rowDen i =
      (∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den) *
        (P.edgeData.map fun p ↦
          if ∃ x ∈ M₀.graph.ndEdges A₀.val, (∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧
            ∃ h₀ : E(combinatorialType M.graph),
              (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
                h₀.val ∧ L.source h₀ = p.2) ∧ M₀.edgeIndex x = p.1
          then 1 else p.1).prod := by
  set F : ℕ × Fin m → ℕ := fun p ↦
    if ∃ x ∈ M₀.graph.ndEdges A₀.val, (∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧
      ∃ h₀ : E(combinatorialType M.graph),
        (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h₀.val ∧ L.source h₀ = p.2) ∧ M₀.edgeIndex x = p.1
    then 1 else p.1 with hF
  have hgN := N.genus_limit hM hg hN f
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hcmN := hN.1.2.2.1
  obtain ⟨x, y, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  have hP' := hP
  obtain ⟨B, e, -, he, -, her, -, -, hsize, hlab, -⟩ := hP'
  choose hrow hrowmem hrowl using hlab
  have hes : ∀ i, N.datum.toDTMorphism.edgeMap (e i) = N.edge := fun i ↦
    ((her (e i)).mp ⟨i, rfl⟩).1.1
  have hpo := DTMorphism.IsChangeMinimal.passOnce _ N.datum.connected_graph N.datum.isTree
    hNFD.isChangeMinimal hNFD.hasFullRank
  have hleafT : ∀ w : V(N.tree), N.tree.Inc N.edge.val w.val → N.tree.degree w.val ≠ 1 :=
    fun w hw ↦ hleaf w.val hw
  -- the rows of the edges of the picture are distinct (pass-once)
  have hinj : Function.Injective P.edgeLabel := hP.edgeLabel_injective hNFD hleaf
  -- the factor of each row
  set c : Fin m → ℕ := fun r ↦ if hr : ∃ i, P.edgeLabel i = r then F (P.edgeSize hr.choose, r)
    else 1 with hc
  have hrowc : ∀ r, N.labelling.rowDen r = c r *
      (Finset.univ.erase (N.labelling.tree N.edge)).lcm fun c ↦
        (N.labelling.matrixRat r c).den := by
    intro r
    by_cases hr : ∃ i, P.edgeLabel i = r
    · obtain ⟨i, rfl⟩ := hr
      rw [hc]
      dsimp only
      rw [dite_eq_left ⟨i, rfl⟩]
      have hch : (⟨i, rfl⟩ : ∃ i', P.edgeLabel i' = P.edgeLabel i).choose = i :=
        hinj (Exists.choose_spec (⟨i, rfl⟩ : ∃ i', P.edgeLabel i' = P.edgeLabel i))
      rw [hch, N.rowDen_eq_ite_mul_of_hasPictureVia hM h hg hN hNFD hf hP i hleaf]
    · rw [hc]
      dsimp only
      rw [dite_eq_right hr, one_mul]
      set hh := N.labelling.source.symm r
      have hr' : r = N.labelling.source hh := by simp [hh]
      rw [hr']
      refine N.rowDen_eq_lcm_erase_of_forall_r_eq_zero hM h hg hH huv hN hNFD f hh
        fun A ⟨e', he', he'A⟩ hvm ↦ ?_
      by_cases hA : A = A₀
      · -- an edge of the picture: its row is `λ(e_i)`
        exfalso
        subst hA
        have hnd' : ¬ N.datum.graph.IsDanglingEdge e'.val :=
          not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem he')
        obtain ⟨i, rfl⟩ := (her e').mpr ⟨he'A, hnd'⟩
        refine hr ⟨i, ?_⟩
        rw [hr', ← hrowl i]
        congr 1
        exact Subtype.ext ((val_eq_chain_of_mem (hrowmem i)).trans
          (val_eq_chain_of_mem he').symm)
      · exact hr0 A hA hvm
  rw [Finset.prod_congr rfl fun r _ ↦ hrowc r, Finset.prod_mul_distrib, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← N.compatibleAt.2.2.1]
    exact N.lcm_erase_eq hM hg hN r
  · rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image P.edgeLabel)) ?_,
      Finset.prod_image (fun i _ i' _ h' ↦ hinj h'), LocalPicture.edgeData, Multiset.map_map,
      ← Finset.prod_eq_multiset_prod]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hc]
      dsimp only
      rw [dite_eq_left ⟨i, rfl⟩]
      have hch : (⟨i, rfl⟩ : ∃ i', P.edgeLabel i' = P.edgeLabel i).choose = i :=
        hinj (Exists.choose_spec (⟨i, rfl⟩ : ∃ i', P.edgeLabel i' = P.edgeLabel i))
      rw [hch]
      rfl
    · intro r _ hr
      rw [hc]
      dsimp only
      rw [dite_eq_right fun ⟨i, hi⟩ ↦
        hr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)]

omit [(T.contract {t.val}).Loopless] in
/-- Rule (U1) when the contracted edge `t'` of the member ends at a leaf (the tree `T_∅`): every
entry of the column of `t'` is an integer (indices 1 above an edge at a leaf), so `D_N = D⁰`. -/
theorem prod_rowDen_eq_of_leaf (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hNFD : N.datum.IsFD g)
    {z : N.V} (hz : N.tree.Inc N.edge.val z) (hz1 : N.tree.degree z = 1) :
    ∏ i, N.labelling.rowDen i =
      ∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den := by
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  obtain ⟨hh, rfl⟩ := N.labelling.source.surjective r
  rw [N.labelling.rowDen_eq_lcm_erase _ (N.labelling.tree N.edge),
    N.labelling.matrixRat_source_tree]
  have hden : (N.datum.toDTMorphism.edgeLengthMatrixRat hh N.edge).den = 1 := by
    rcases hNFD.den_edgeLengthMatrixRat hh N.edge with h1 | ⟨e, he, hes, h1⟩
    · exact h1
    · rw [h1]
      exact N.datum.toDTMorphism.edgeIndex_eq_one_of_inc_leaf N.datum.connected_graph
        hNFD.isChangeMinimal he (w := ⟨z, hz.vertex_mem⟩) (by rw [hes]; exact hz) hz1
  rw [hden, Nat.lcm_one_left, ← N.compatibleAt.2.2.1]
  exact N.lcm_erase_eq hM hg hN _

omit [(T.contract {t.val}).Loopless] in
/-- A member of `P*(M₀)` is full-dimensional or has determinant `0` (DV19, §6.2, L2738,
`DV19.GluingDatum.IsPossiblyFullDim.isFD_iff_det_ne_zero`). -/
theorem isFD_or_det_eq_zero (hM : M.IsFD g) (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) : N.datum.IsFD g ∨ N.labelling.matrix.det = 0 := by
  by_cases h0 : N.labelling.matrix.det = 0
  · exact .inr h0
  · exact .inl ((hN.1.isFD_iff_det_ne_zero hM.two_mul_degree_eq _).mpr h0)

open Classical in
omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The factor `F(p)` of rule (U) through labels `ℓ` of the edges at `A₀` (as in the B rows): the
edge of `H(M)` through `x` has label `p.2` exactly when `ℓ x = p.2`. -/
theorem ite_exists_source_eq {A₀ : V(M₀.graph)} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (p : ℕ × Fin m) :
    (if ∃ x ∈ M₀.graph.ndEdges A₀.val, (∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧
        ∃ h₀ : E(combinatorialType M.graph),
          (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
            h₀.val ∧ L.source h₀ = p.2) ∧ M₀.edgeIndex x = p.1
      then 1 else p.1) =
      if ∃ x ∈ M₀.graph.ndEdges A₀.val, ℓ x = p.2 ∧ M₀.edgeIndex x = p.1 then 1 else p.1 := by
  have hiff : ∀ x ∈ M₀.graph.ndEdges A₀.val, (∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧
      ∃ h₀ : E(combinatorialType M.graph),
        (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h₀.val ∧ L.source h₀ = p.2) ↔ ℓ x = p.2 := by
    intro x hx
    constructor
    · rintro ⟨j, hj, h₀, h₀m, h₀l⟩
      obtain ⟨h₁, h₁m, h₁l⟩ := hℓ x hx j hj
      rw [← h₁l, ← h₀l, Subtype.ext ((val_eq_chain_of_mem h₁m).trans
        (val_eq_chain_of_mem h₀m).symm)]
    · intro hl
      obtain ⟨j, hj⟩ := Quotient.exists_rep x.val.2
      obtain ⟨h₀, h₀m, h₀l⟩ := hℓ x hx j hj
      exact ⟨j, hj, h₀, h₀m, h₀l.trans hl⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (let ⟨x, hx, ha, hb⟩ := h1; ⟨x, hx, (hiff x hx).mp ha, hb⟩) h2
  · exact absurd (let ⟨x, hx, ha, hb⟩ := h2; ⟨x, hx, (hiff x hx).mpr ha, hb⟩) h1
  · rfl

end CompatibleMember

namespace W2

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)}

omit [Fintype E(T)] in
/-- DV19, §6.7, Case {w2}: an end `x` of the contracted edge of a member has valency
`1 + |side(x) ∩ E(w₀)|`. Contracting `t'` gives a vertex of valency `val w₀ = 2`, so
`val x + val y = 4`, and each end has at least `1 + |side ∩ E(w₀)|`, with the sides sharing the two
edges at `w₀`. -/
theorem degree_eq_one_add_ncard_side (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hcm : M.toDTMorphism.IsChangeMinimal) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (hN : N.datum.toDTMorphism.IsChangeMinimal) (f : M₀.Iso N.limit) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) :
    N.tree.degree x.val = 1 + (N.side f x ∩ W4.edgesAt t u).ncard ∧
      N.tree.degree y.val = 1 + (N.side f y ∩ W4.edgesAt t u).ncard := by
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have hs := ncard_side_add_two h huv hcm hg hw N hN f hxy
  have hx := one_add_ncard_side_le_degree (u := u) N f x hxy.inc_left
  have hy := one_add_ncard_side_le_degree (u := u) N f y hxy.inc_right
  have hc := degree_contract_singleton hxy hxy.ne
  have hf := N.vertexEquiv_eq_contractVertex h huv hg hcm hN f hxy
  have hd := f.tree.degree_vertexEquiv (contractVertex {t.val} u)
  rw [hf, contractVertex_val, hw] at hd
  rw [← hd] at hc
  omega

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- DV19, §6.7, Case {w2}: the non-dangling edges at a vertex `A₀` with `nd(A₀) = 3` are the three
listed ones. -/
theorem mem_ndEdges_cases {A₀ : V(M₀.graph)} (hnd : M₀.graph.ndDegree A₀.val = 3)
    (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃)
    {x : E(M₀.graph)} (hx : x ∈ M₀.graph.ndEdges A₀.val) :
    x = e₁.val ∨ x = e₂.val ∨ x = e₃.val := by
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  by_contra hne
  push Not at hne
  have hsub : ({x, e₁.val, e₂.val, e₃.val} : Set E(M₀.graph)) ⊆ M₀.graph.ndEdges A₀.val := by
    rintro z (rfl | rfl | rfl | rfl)
    exacts [hx, e₁.prop, e₂.prop, e₃.prop]
  have h4 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact hne),
    Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h' ↦ he.1 (Subtype.ext h'), fun h' ↦ he.2.1 (Subtype.ext h')⟩),
    Set.ncard_pair fun h' ↦ he.2.2 (Subtype.ext h')] at h4
  omega

/-- Rule (U) for a member of Case {w2} on `T_∅` (the end `x` of the contracted edge gets neither
edge at `w₀`, so it is a leaf): `Mult = D⁰ / 2^{l(T₀) + 1} · det`. -/
theorem signedMult_eq_of_ncard_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {L : M.Labelling m m} (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀)
    (hNFD : N.datum.IsFD g) (f : M₀.Iso N.limit) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) (hside : (N.side f x ∩ W4.edgesAt t u).ncard = 0) :
    N.labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ ({x | (T.contract {t.val}).degree x = 1}.ncard + 1) * N.labelling.matrix.det := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  obtain ⟨y, hy⟩ := hx
  obtain ⟨y', hxy⟩ : ∃ y' : V(N.tree), N.tree.IsLink N.edge.val x.val y'.val :=
    ⟨⟨y, hy.right_mem⟩, hy⟩
  obtain ⟨hdx, -⟩ := degree_eq_one_add_ncard_side h huv hcmM hg hw N hN.1.2.2.1 f hxy
  have hx1 : N.tree.degree x.val = 1 := by omega
  rw [Labelling.signedMult, ← Nat.cast_prod, N.ncard_leaves hM h hg hN,
    ite_eq_left ⟨x.val, hxy.inc_left, hx1⟩,
    CompatibleMember.prod_rowDen_eq_of_leaf hM hg N hN hNFD hxy.inc_left hx1]

open Classical in
/-- Rule (U) for a member of Case {w2-r2} on `T₂` (the end `x` of the contracted edge gets one
edge at `w₀`, so neither end is a leaf), with picture `P` at the vertex `A₀` with `r₀ = 2`:
`Mult = D⁰ · ∏ F(p) / 2^{l(T₀)} · det`, where `F(p) = 1` if an edge `x` at `A₀` has `ℓ x = p.2` and
`|x| = p.1`, else `p.1`. Moreover the labels of the picture are distinct (pass-once). -/
theorem R2.signedMult_eq_of_ncard_eq_one (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hNFD : N.datum.IsFD g)
    {f : M₀.Iso N.limit} (hf : CompatibleVia L N.labelling f) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) (hside : (N.side f x ∩ W4.edgesAt t u).ncard = 1)
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    N.labelling.signedMult =
      (((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den) *
        (P.edgeData.map fun p ↦
          if ∃ x ∈ M₀.graph.ndEdges A₀.val, ℓ x = p.2 ∧ M₀.edgeIndex x = p.1 then 1
          else p.1).prod : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * N.labelling.matrix.det ∧
      (P.edgeData.map Prod.snd).Nodup := by
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  obtain ⟨y, hy⟩ := hx
  obtain ⟨y', hxy⟩ : ∃ y' : V(N.tree), N.tree.IsLink N.edge.val x.val y'.val :=
    ⟨⟨y, hy.right_mem⟩, hy⟩
  obtain ⟨hdx, hdy⟩ := degree_eq_one_add_ncard_side h huv hcmM hg hw N hN.1.2.2.1 f hxy
  have hs2 := ncard_side_add_two h huv hcmM hg hw N hN.1.2.2.1 f hxy
  have hleaf : ∀ z, N.tree.Inc N.edge.val z → N.tree.degree z ≠ 1 := by
    intro z hz
    rcases hz.eq_or_eq_of_isLink hxy with rfl | rfl <;> omega
  refine ⟨?_, hP.nodup_edgeData_snd hNFD hleaf⟩
  rw [Labelling.signedMult, ← Nat.cast_prod, N.ncard_leaves hM h hg hN,
    ite_eq_right fun ⟨z, hz, hz1⟩ ↦ hleaf z hz hz1, add_zero,
    CompatibleMember.prod_rowDen_eq hM h hg hH huv N hN hNFD hf hleaf hP
      fun A hA hA' ↦ R2.r_eq_zero_of_ne h huv hcmM hg hw hA₀ hr hA' hA]
  simp only [CompatibleMember.ite_exists_source_eq ℓ hℓ]

open Classical in
/-- The weights of Case {w2-r2-nd3-M-1k} come out of rule (U). With `k = |e₂|`, the members have
`D_q / 2^{l(T_q)} = D⁰ / 2^{l(T₀)} · (1/2, k - 1, k + 1)`, proportional to the B row's weights `K =
(1, 2(k - 1), 2(k + 1))` (`DV19.GluingDatum.W2.R2.M1k.balance`), so the signed multiplicities of the
members sum to zero (Var26, Prop. 4.8(1) in this case). -/
theorem R2.M1k.sum_signedMult_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
      ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = (![0, 1, 1] : Fin 3 → ℕ) q ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(1, ℓ e₁.val), (1, ℓ e₁.val)},
        {(1, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₂.val + 1, ℓ e₃.val)}] :
        Fin 3 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (N q).labelling.signedMult = 0 := by
  have hbal := R2.M1k.balance h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hM' hk N hN f hf
    hpic
  set k := M₀.edgeIndex e₂.val with hkdef
  set D₀ : ℕ := ∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den
  set l₀ := {x | (T.contract {t.val}).degree x = 1}.ncard
  set K : Fin 3 → ℝ := ![1, 2 * ((k : ℝ) - 1), 2 * ((k : ℝ) + 1)] with hK
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  -- the non-dangling edges at `A₀` are `e₁, e₂, e₃`
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hall : ∀ x ∈ M₀.graph.ndEdges A₀.val, x = e₁.val ∨ x = e₂.val ∨ x = e₃.val := by
    intro x hx
    by_contra hne
    push Not at hne
    have hsub : ({x, e₁.val, e₂.val, e₃.val} : Set E(M₀.graph)) ⊆ M₀.graph.ndEdges A₀.val := by
      rintro z (rfl | rfl | rfl | rfl)
      exacts [hx, e₁.prop, e₂.prop, e₃.prop]
    have h4 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact hne),
      Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h' ↦ he.1 (Subtype.ext h'), fun h' ↦ he.2.1 (Subtype.ext h')⟩),
      Set.ncard_pair fun h' ↦ he.2.2 (Subtype.ext h')] at h4
    omega
  have hk₃ : M₀.edgeIndex e₃.val = k := by omega
  -- the factor `F(p)` of rule (U) is `|e|` when no edge at `A₀` has index `|e|`, or `|e| = 1`
  have hmap : ∀ s : Multiset (ℕ × Fin m), (∀ p ∈ s, ∀ x ∈ M₀.graph.ndEdges A₀.val,
      M₀.edgeIndex x = p.1 → p.1 = 1) →
      (s.map fun p ↦
        if ∃ x ∈ M₀.graph.ndEdges A₀.val, (∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧
          ∃ h₀ : E(combinatorialType M.graph),
            (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
              h₀.val ∧ L.source h₀ = p.2) ∧ M₀.edgeIndex x = p.1
        then 1 else p.1) = s.map Prod.fst := by
    intro s hs
    refine Multiset.map_congr rfl fun p hp ↦ ?_
    split_ifs with hc
    · obtain ⟨x, hx, -, hkx⟩ := hc
      exact (hs p hp x hx hkx).symm
    · rfl
  -- the signed multiplicity of each member
  have key : ∀ q, (N q).labelling.signedMult =
      (D₀ : ℝ) / 2 ^ (l₀ + 1) * (K q * (N q).labelling.matrix.det) := by
    intro q
    rcases (N q).isFD_or_det_eq_zero hM (hN q) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    have hq : q = 0 ∨ q = 1 ∨ q = 2 := by fin_cases q <;> simp
    rcases hq with rfl | rfl | rfl
    all_goals
      obtain ⟨x, P, hx, hside, hP, hdata⟩ := hpic _
      obtain ⟨y, hy⟩ := hx
      obtain ⟨y', hxy⟩ : ∃ y' : V((N _).tree), (N _).tree.IsLink (N _).edge.val x.val y'.val :=
        ⟨⟨y, hy.right_mem⟩, hy⟩
      obtain ⟨hdx, hdy⟩ := degree_eq_one_add_ncard_side h huv hcmM hg hw (N _) (hN _).1.2.2.1
        (f _) hxy
      have hs2 := ncard_side_add_two h huv hcmM hg hw (N _) (hN _).1.2.2.1 (f _) hxy
      rw [Labelling.signedMult, ← Nat.cast_prod, (N _).ncard_leaves hM h hg (hN _)]
    · -- `T_∅`: `x` is a leaf
      have h0 : ((N 0).side (f 0) x ∩ W4.edgesAt t u).ncard = 0 := hside
      have hx1 : (N 0).tree.degree x.val = 1 := by omega
      rw [ite_eq_left ⟨x.val, hxy.inc_left, hx1⟩,
        CompatibleMember.prod_rowDen_eq_of_leaf hM hg (N 0) (hN 0) hfd hxy.inc_left hx1]
      rw [show K 0 = 1 from rfl, one_mul]
    · have hs1 : ((N 1).side (f 1) x ∩ W4.edgesAt t u).ncard = 1 := hside
      have hd1 : P.edgeData = {(1, ℓ e₁.val), (k - 1, ℓ e₂.val)} := hdata
      have hleaf : ∀ z, (N 1).tree.Inc (N 1).edge.val z → (N 1).tree.degree z ≠ 1 := by
        intro z hz
        rcases hz.eq_or_eq_of_isLink hxy with rfl | rfl <;> omega
      have hcond : ∀ p ∈ P.edgeData, ∀ x ∈ M₀.graph.ndEdges A₀.val,
          M₀.edgeIndex x = p.1 → p.1 = 1 := by
        intro p hp x hx hkx
        rw [hd1] at hp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> rcases hall x hx with rfl | rfl | rfl <;> omega
      rw [ite_eq_right fun ⟨z, hz, hz1⟩ ↦ hleaf z hz hz1, add_zero,
        CompatibleMember.prod_rowDen_eq hM h hg hH huv _ (hN 1) hfd (hf 1) hleaf hP
          fun A hA hA' ↦ R2.r_eq_zero_of_ne h huv hcmM hg hw hA₀ hr hA' hA, hmap _ hcond, hd1]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton, one_mul]
      rw [show K 1 = 2 * ((k : ℝ) - 1) from rfl, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_one, pow_succ]
      field_simp
      ring
    · have hs1 : ((N 2).side (f 2) x ∩ W4.edgesAt t u).ncard = 1 := hside
      have hd1 : P.edgeData = {(k + 1, ℓ e₃.val)} := hdata
      have hleaf : ∀ z, (N 2).tree.Inc (N 2).edge.val z → (N 2).tree.degree z ≠ 1 := by
        intro z hz
        rcases hz.eq_or_eq_of_isLink hxy with rfl | rfl <;> omega
      have hcond : ∀ p ∈ P.edgeData, ∀ x ∈ M₀.graph.ndEdges A₀.val,
          M₀.edgeIndex x = p.1 → p.1 = 1 := by
        intro p hp x hx hkx
        rw [hd1] at hp
        simp only [Multiset.mem_singleton] at hp
        subst hp
        rcases hall x hx with rfl | rfl | rfl <;> omega
      rw [ite_eq_right fun ⟨z, hz, hz1⟩ ↦ hleaf z hz hz1, add_zero,
        CompatibleMember.prod_rowDen_eq hM h hg hH huv _ (hN 2) hfd (hf 2) hleaf hP
          fun A hA hA' ↦ R2.r_eq_zero_of_ne h huv hcmM hg hw hA₀ hr hA' hA, hmap _ hcond, hd1]
      simp only [Multiset.map_singleton, Multiset.prod_singleton]
      rw [show K 2 = 2 * ((k : ℝ) + 1) from rfl, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        pow_succ]
      field_simp
      ring
  rw [Finset.sum_congr rfl fun q _ ↦ key q, ← Finset.mul_sum, hbal, mul_zero]

/-- Prop. 4.8(1) in Case {w2-r2-nd3-M-11}: rule (U) gives the members the weights
`D⁰ / 2^{l(T₀)} · (1/2, 1/2, 2)`, proportional to the B row's `(1, 1, 4)`
(`DV19.GluingDatum.W2.R2.M11.balance`). -/
theorem R2.M11.sum_signedMult_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
    ∑ q, (N q).labelling.signedMult = 0 := by
  have hbal := R2.M11.balance h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hM' hk N hN f hf
    hpic
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hall := fun {x} (hx : x ∈ M₀.graph.ndEdges A₀.val) ↦ mem_ndEdges_cases hnd e₁ e₂ e₃ he hx
  have h₁p := M₀.edgeIndex_pos e₁.val
  have h₂p := M₀.edgeIndex_pos e₂.val
  have h₃p := M₀.edgeIndex_pos e₃.val
  have k0 : (N 0).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ ({x | (T.contract {t.val}).degree x = 1}.ncard + 1) * (N 0).labelling.matrix.det := by
    rcases (N 0).isFD_or_det_eq_zero hM (hN 0) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, hx, hside, -, -⟩ := hpic 0
    rw [signedMult_eq_of_ncard_eq_zero h huv hM hg hw (N 0) (hN 0) hfd (f 0) x hx hside]
  have k1 : (N 1).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ ({x | (T.contract {t.val}).degree x = 1}.ncard + 1) * (N 1).labelling.matrix.det := by
    rcases (N 1).isFD_or_det_eq_zero hM (hN 1) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, hx, hside, -, -⟩ := hpic 1
    rw [signedMult_eq_of_ncard_eq_zero h huv hM hg hw (N 1) (hN 1) hfd (f 1) x hx hside]
  have k2 : (N 2).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ ({x | (T.contract {t.val}).degree x = 1}.ncard + 1) *
          (4 * (N 2).labelling.matrix.det) := by
    rcases (N 2).isFD_or_det_eq_zero hM (hN 2) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, hx, hside, hP, hdata⟩ := hpic 2
    have hs : ((N 2).side (f 2) x ∩ W4.edgesAt t u).ncard = 1 := hside
    have hd : P.edgeData = {(2, ℓ e₃.val)} := hdata
    obtain ⟨hsm, hnod⟩ := R2.signedMult_eq_of_ncard_eq_one h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ
      (N 2) (hN 2) hfd (hf 2) x hx hs hP
    rw [hd] at hnod
    rw [hsm, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast [Nat.cast_sub, *]
    field_simp
    ring
  rw [Fin.sum_univ_three] at hbal ⊢
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hbal
  rw [k0, k1, k2]
  linear_combination
    ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ ({x | (T.contract {t.val}).degree x = 1}.ncard + 1) * hbal

/-- Prop. 4.8(1) in Case {w2-r2-nd3-M-kk}: rule (U) gives the members the weights
`D⁰ / 2^{l(T₀)} · (k₁ - 1, k₂ - 1, k₁ + k₂)`, the B row's (`DV19.GluingDatum.W2.R2.Mkk.balance`). -/
theorem R2.Mkk.sum_signedMult_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
    ∑ q, (N q).labelling.signedMult = 0 := by
  have hbal := R2.Mkk.balance h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hM' hk N hN f hf
    hpic
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hall := fun {x} (hx : x ∈ M₀.graph.ndEdges A₀.val) ↦ mem_ndEdges_cases hnd e₁ e₂ e₃ he hx
  have h₁p := M₀.edgeIndex_pos e₁.val
  have h₂p := M₀.edgeIndex_pos e₂.val
  have h₃p := M₀.edgeIndex_pos e₃.val
  have k0 : (N 0).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
          (((M₀.edgeIndex e₁.val : ℝ) - 1) * (N 0).labelling.matrix.det) := by
    rcases (N 0).isFD_or_det_eq_zero hM (hN 0) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, hx, hside, hP, hdata⟩ := hpic 0
    have hs : ((N 0).side (f 0) x ∩ W4.edgesAt t u).ncard = 1 := hside
    have hd : P.edgeData =
        {(M₀.edgeIndex e₁.val - 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)} := hdata
    obtain ⟨hsm, hnod⟩ := R2.signedMult_eq_of_ncard_eq_one h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ
      (N 0) (hN 0) hfd (hf 0) x hx hs hP
    rw [hd] at hnod
    have hℓ : ℓ e₁.val ≠ ℓ e₂.val := by simpa using hnod
    rw [hsm, hd]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    rw [ite_eq_left ⟨e₂.val, e₂.prop, rfl, rfl⟩]
    push_cast [Nat.cast_sub, *]
    field_simp
  have k1 : (N 1).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
          (((M₀.edgeIndex e₂.val : ℝ) - 1) * (N 1).labelling.matrix.det) := by
    rcases (N 1).isFD_or_det_eq_zero hM (hN 1) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, hx, hside, hP, hdata⟩ := hpic 1
    have hs : ((N 1).side (f 1) x ∩ W4.edgesAt t u).ncard = 1 := hside
    have hd : P.edgeData =
        {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)} := hdata
    obtain ⟨hsm, hnod⟩ := R2.signedMult_eq_of_ncard_eq_one h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ
      (N 1) (hN 1) hfd (hf 1) x hx hs hP
    rw [hd] at hnod
    have hℓ : ℓ e₁.val ≠ ℓ e₂.val := by simpa using hnod
    rw [hsm, hd]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    rw [ite_eq_left ⟨e₁.val, e₁.prop, rfl, rfl⟩]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast [Nat.cast_sub, *]
    field_simp
  have k2 : (N 2).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
          (((M₀.edgeIndex e₁.val : ℝ) + M₀.edgeIndex e₂.val) * (N 2).labelling.matrix.det) := by
    rcases (N 2).isFD_or_det_eq_zero hM (hN 2) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, hx, hside, hP, hdata⟩ := hpic 2
    have hs : ((N 2).side (f 2) x ∩ W4.edgesAt t u).ncard = 1 := hside
    have hd : P.edgeData = {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)} := hdata
    obtain ⟨hsm, hnod⟩ := R2.signedMult_eq_of_ncard_eq_one h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ
      (N 2) (hN 2) hfd (hf 2) x hx hs hP
    rw [hd] at hnod
    rw [hsm, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast [Nat.cast_sub, *]
    field_simp
  rw [Fin.sum_univ_three] at hbal ⊢
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hbal
  rw [k0, k1, k2]
  linear_combination
    ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * hbal

/-- Prop. 4.8(1) in Case {w2-r2-nd3-P}: rule (U) gives the members the weights
`D⁰ / 2^{l(T₀)} · (k₁ + 1, k₂ + 1, k₁ + k₂)`, the B row's (`DV19.GluingDatum.W2.R2.P.balance`). -/
theorem R2.P.sum_signedMult_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
    ∑ q, (N q).labelling.signedMult = 0 := by
  have hbal := R2.P.balance h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hP' N hN f hf hpic
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hall := fun {x} (hx : x ∈ M₀.graph.ndEdges A₀.val) ↦ mem_ndEdges_cases hnd e₁ e₂ e₃ he hx
  have h₁p := M₀.edgeIndex_pos e₁.val
  have h₂p := M₀.edgeIndex_pos e₂.val
  have h₃p := M₀.edgeIndex_pos e₃.val
  have k0 : (N 0).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
          (((M₀.edgeIndex e₁.val : ℝ) + 1) * (N 0).labelling.matrix.det) := by
    rcases (N 0).isFD_or_det_eq_zero hM (hN 0) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, hx, hside, hP, hdata⟩ := hpic 0
    have hs : ((N 0).side (f 0) x ∩ W4.edgesAt t u).ncard = 1 := hside
    have hd : P.edgeData =
        {(M₀.edgeIndex e₁.val + 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)} := hdata
    obtain ⟨hsm, hnod⟩ := R2.signedMult_eq_of_ncard_eq_one h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ
      (N 0) (hN 0) hfd (hf 0) x hx hs hP
    rw [hd] at hnod
    have hℓ : ℓ e₁.val ≠ ℓ e₂.val := by simpa using hnod
    rw [hsm, hd]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    rw [ite_eq_left ⟨e₂.val, e₂.prop, rfl, rfl⟩]
    push_cast [Nat.cast_sub, *]
    field_simp
  have k1 : (N 1).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
          (((M₀.edgeIndex e₂.val : ℝ) + 1) * (N 1).labelling.matrix.det) := by
    rcases (N 1).isFD_or_det_eq_zero hM (hN 1) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, hx, hside, hP, hdata⟩ := hpic 1
    have hs : ((N 1).side (f 1) x ∩ W4.edgesAt t u).ncard = 1 := hside
    have hd : P.edgeData =
        {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val + 1, ℓ e₂.val)} := hdata
    obtain ⟨hsm, hnod⟩ := R2.signedMult_eq_of_ncard_eq_one h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ
      (N 1) (hN 1) hfd (hf 1) x hx hs hP
    rw [hd] at hnod
    have hℓ : ℓ e₁.val ≠ ℓ e₂.val := by simpa using hnod
    rw [hsm, hd]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    rw [ite_eq_left ⟨e₁.val, e₁.prop, rfl, rfl⟩]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast [Nat.cast_sub, *]
    field_simp
  have k2 : (N 2).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
          (((M₀.edgeIndex e₁.val : ℝ) + M₀.edgeIndex e₂.val) * (N 2).labelling.matrix.det) := by
    rcases (N 2).isFD_or_det_eq_zero hM (hN 2) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, hx, hside, hP, hdata⟩ := hpic 2
    have hs : ((N 2).side (f 2) x ∩ W4.edgesAt t u).ncard = 1 := hside
    have hd : P.edgeData = {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)} := hdata
    obtain ⟨hsm, hnod⟩ := R2.signedMult_eq_of_ncard_eq_one h huv hM hg hH hw A₀ hA₀ hr ℓ hℓ
      (N 2) (hN 2) hfd (hf 2) x hx hs hP
    rw [hd] at hnod
    rw [hsm, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast [Nat.cast_sub, *]
    field_simp
  rw [Fin.sum_univ_three] at hbal ⊢
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hbal
  rw [k0, k1, k2]
  linear_combination
    ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * hbal

omit [Fintype E(T)] in
/-- DV19, §6.7, Case {w2}: on `T₂` (an end of the contracted edge gets one of the two edges at
`w₀`) neither end of the contracted edge is a leaf. -/
theorem degree_ne_one_of_ncard_eq_one (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hcm : M.toDTMorphism.IsChangeMinimal) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (hN : N.datum.toDTMorphism.IsChangeMinimal) (f : M₀.Iso N.limit) (x : V(N.tree))
    (hx : N.tree.Inc N.edge.val x.val) (hside : (N.side f x ∩ W4.edgesAt t u).ncard = 1) :
    ∀ z, N.tree.Inc N.edge.val z → N.tree.degree z ≠ 1 := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨y', hxy⟩ : ∃ y' : V(N.tree), N.tree.IsLink N.edge.val x.val y'.val :=
    ⟨⟨y, hy.right_mem⟩, hy⟩
  obtain ⟨hdx, hdy⟩ := degree_eq_one_add_ncard_side h huv hcm hg hw N hN f hxy
  have hs2 := ncard_side_add_two h huv hcm hg hw N hN f hxy
  intro z hz
  rcases hz.eq_or_eq_of_isLink hxy with rfl | rfl <;> omega

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A picture edge whose pair `(|e|, λ)` is `(|x|, ℓ x)` for a non-dangling edge `x` at `A₀`
continues `x`: the form of the factor-one hypothesis of `W2.R1.sum_signedMult_eq_zero`. -/
theorem exists_of_mem_edgeData {A₀ : V(M₀.graph)} {L : M.Labelling m m}
    (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    {P : LocalPicture M₀ A₀ m}
    (hD : ∀ p ∈ P.edgeData, ∃ x ∈ M₀.graph.ndEdges A₀.val, ℓ x = p.2 ∧ M₀.edgeIndex x = p.1)
    (i : Fin P.length) : ∃ x ∈ M₀.graph.ndEdges A₀.val,
      (∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧ ∃ h₀ : E(combinatorialType M.graph),
        (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h₀.val ∧ L.source h₀ = P.edgeLabel i) ∧ M₀.edgeIndex x = P.edgeSize i := by
  obtain ⟨x, hx, hl, hk⟩ := hD _ (Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr
    (Finset.mem_univ i), rfl⟩)
  obtain ⟨j, hj⟩ := Quotient.exists_rep x.val.2
  obtain ⟨h₀, h₀m, h₀l⟩ := hℓ x hx j hj
  exact ⟨x, hx, ⟨j, hj, h₀, h₀m, h₀l.trans hl⟩, hk⟩

/-- Case {w2-r1-nd3} (C row `W2.R1.Nd3.picture_cases`): a member is on `T₂`, and its picture at
`A₀` has the pairs `(k₃, ℓ₃)` or `(k₁, ℓ₁), (k₂, ℓ₂)`, each continuing an edge at `A₀`. -/
theorem R1.Nd3.factor_one (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
    (N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧ ∀ i, ∃ x ∈ M₀.graph.ndEdges A₀.val,
      (∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧ ∃ h₀ : E(combinatorialType M.graph),
        (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h₀.val ∧ L.source h₀ = P.edgeLabel i) ∧ M₀.edgeIndex x = P.edgeSize i := by
  rcases R1.Nd3.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₁ e₂ e₃ he hφ N hN f hf x hx
    hP with ⟨hs, hD⟩ | ⟨hs, hD⟩
  · refine ⟨hs, exists_of_mem_edgeData ℓ hℓ fun p hp ↦ ?_⟩
    rw [hD, Multiset.mem_singleton] at hp
    exact ⟨e₃.val, e₃.prop, by rw [hp], by rw [hp]⟩
  · refine ⟨hs, exists_of_mem_edgeData ℓ hℓ fun p hp ↦ ?_⟩
    rw [hD, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [⟨e₁.val, e₁.prop, rfl, rfl⟩, ⟨e₂.val, e₂.prop, rfl, rfl⟩]

/-- Case {w2-r1-nd2} (C row `W2.R1.Nd2.picture_cases`): a member is on `T₂`, and its picture at
`A₀` is `(k₂ + 1, ℓ₂)`, continuing `e₃` (`k₃ = k₂ + 1`, one row through `A₀`), or `(k₂, ℓ₂)`. -/
theorem R1.Nd2.factor_one (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
    (N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧ ∀ i, ∃ x ∈ M₀.graph.ndEdges A₀.val,
      (∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧ ∃ h₀ : E(combinatorialType M.graph),
        (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h₀.val ∧ L.source h₀ = P.edgeLabel i) ∧ M₀.edgeIndex x = P.edgeSize i := by
  have h32 := label_eq_of_ndDegree_eq_two h hg ℓ hℓ hnd e₃.prop e₂.prop
  rcases R1.Nd2.picture_cases h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ hφ hk N hN f hf x hx hP
    with ⟨hs, hD⟩ | ⟨hs, hD⟩
  · refine ⟨hs, exists_of_mem_edgeData ℓ hℓ fun p hp ↦ ?_⟩
    rw [hD, Multiset.mem_singleton] at hp
    exact ⟨e₃.val, e₃.prop, by rw [hp, h32], by rw [hp, hk]⟩
  · refine ⟨hs, exists_of_mem_edgeData ℓ hℓ fun p hp ↦ ?_⟩
    rw [hD, Multiset.mem_singleton] at hp
    exact ⟨e₂.val, e₂.prop, by rw [hp], by rw [hp]⟩

/-- Prop. 4.8(1) in Case {w2-r1}: both members are on `T₂`, and every picture edge at the two
vertices `A₀`, `B₀` with `r₀ = 1` continues an edge there of its own size (the C rows
`W2.R1.Nd3.picture_mem`, `W2.R1.Nd2.picture_mem`), so rule (U) gives both members `D⁰ /
2^{l(T₀)}`, the B row's weights `(1, 1)` (`DV19.GluingDatum.W2.R1.balance`). -/
theorem R1.sum_signedMult_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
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
    (hPne : (P 0).edgeData ≠ (P 1).edgeData) (hQne : (Q 0).edgeData ≠ (Q 1).edgeData)
    (hT₂ : ∀ q, ∃ x : V((N q).tree), (N q).tree.Inc (N q).edge.val x.val ∧
      ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = 1)
    (hPf : ∀ q i, ∃ x ∈ M₀.graph.ndEdges A₀.val, (∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧
        ∃ h₀ : E(combinatorialType M.graph),
          (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
            h₀.val ∧ L.source h₀ = (P q).edgeLabel i) ∧ M₀.edgeIndex x = (P q).edgeSize i)
    (hQf : ∀ q i, ∃ x ∈ M₀.graph.ndEdges B₀.val, (∃ j : Fin d, Quotient.mk _ j = x.val.2 ∧
        ∃ h₀ : E(combinatorialType M.graph),
          (⟨ofContractEdge x.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
            h₀.val ∧ L.source h₀ = (Q q).edgeLabel i) ∧ M₀.edgeIndex x = (Q q).edgeSize i) :
    ∑ q, (N q).labelling.signedMult = 0 := by
  have hbal := R1.balance h huv hM hg hH hw A₀ B₀ hA₀ hB₀ hAB hrA hrB N hN f hf P hP Q hQ hPne
    hQne
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have key : ∀ q, (N q).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * (N q).labelling.matrix.det := by
    intro q
    rcases (N q).isFD_or_det_eq_zero hM (hN q) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, hx, hs⟩ := hT₂ q
    have hleaf := degree_ne_one_of_ncard_eq_one h huv hcmM hg hw (N q) (hN q).1.2.2.1 (f q) x hx hs
    rw [Labelling.signedMult, ← Nat.cast_prod, (N q).ncard_leaves hM h hg (hN q),
      ite_eq_right fun ⟨z, hz, hz1⟩ ↦ hleaf z hz hz1, add_zero,
      CompatibleMember.prod_rowDen_eq_of_factor_one hM h hg hH huv (N q) (hN q) hfd (hf q)
        fun A hA ↦ ?_]
    by_cases hA₀' : A = A₀
    · subst hA₀'
      exact .inr ⟨P q, hP q, hPf q⟩
    by_cases hB₀' : A = B₀
    · subst hB₀'
      exact .inr ⟨Q q, hQ q, hQf q⟩
    exact .inl (r_eq_zero_of_ne_of_ne h huv hM hg hw hA₀ hB₀ hA hAB hA₀' hB₀' hrA hrB)
  rw [Finset.sum_congr rfl fun q _ ↦ key q, ← Finset.mul_sum, hbal, mul_zero]

end W2

namespace W3

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)}

omit [Fintype E(T)] in
/-- At a wall with `val w₀ ≥ 3` (Cases {w3}, {w4}) the contracted edge of a member ends at no
leaf: contracting it gives a vertex of valency `val w₀`, so `val x + val y = val w₀ + 2 ≥ 5`, and
`val ≤ 3` at every vertex of a change-minimal tree. -/
theorem degree_ne_one_of_three_le (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hcm : M.toDTMorphism.IsChangeMinimal) (hg : M₀.graph.genus = M.graph.genus)
    (hw : 3 ≤ (T.contract {t.val}).degree (contractVertex {t.val} u).val)
    {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (hN : N.datum.toDTMorphism.IsChangeMinimal) (f : M₀.Iso N.limit) :
    ∀ z, N.tree.Inc N.edge.val z → N.tree.degree z ≠ 1 := by
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  obtain ⟨x, y, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  have h3 : ∀ z : V(N.tree), N.tree.degree z.val ≤ 3 := fun z ↦ by
    have h1 := hN z
    unfold DTMorphism.IsChangeMinimalAt at h1
    have h2 : 0 ≤ N.datum.toDTMorphism.change z :=
      finsum_nonneg fun A ↦ finsum_nonneg fun _ ↦ N.datum.toDTMorphism.r_nonneg A
    omega
  have hc := degree_contract_singleton hxy hxy.ne
  have hf := N.vertexEquiv_eq_contractVertex h huv hg hcm hN f hxy
  have hd := f.tree.degree_vertexEquiv (contractVertex {t.val} u)
  rw [hf, contractVertex_val] at hd
  rw [hd] at hc
  have hx3 := h3 x
  have hy3 := h3 y
  intro z hz
  rcases hz.eq_or_eq_of_isLink hxy with rfl | rfl <;> omega

open Classical in
/-- Rule (U) for a member at a wall with `val w₀ ≥ 3`, with picture `P` at a vertex `A₀` such that
every other vertex above `w₀` has `r₀ = 0`: `Mult = D⁰ · ∏ F(p) / 2^{l(T₀)} · det`, where
`F(p) = 1` if an edge `x` at `A₀` has `ℓ x = p.2` and `|x| = p.1`, else `p.1`; the labels of the
picture are distinct. -/
theorem signedMult_eq_of_three_le (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : 3 ≤ (T.contract {t.val}).degree (contractVertex {t.val} u).val)
    (A₀ : V(M₀.graph)) {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (hr0 : ∀ A : V(M₀.graph), A ≠ A₀ →
      M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u → M₀.toDTMorphism.r A = 0)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hNFD : N.datum.IsFD g)
    {f : M₀.Iso N.limit} (hf : CompatibleVia L N.labelling f)
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    N.labelling.signedMult =
      (((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den) *
        (P.edgeData.map fun p ↦
          if ∃ x ∈ M₀.graph.ndEdges A₀.val, ℓ x = p.2 ∧ M₀.edgeIndex x = p.1 then 1
          else p.1).prod : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * N.labelling.matrix.det ∧
      (P.edgeData.map Prod.snd).Nodup := by
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hleaf := degree_ne_one_of_three_le h huv hcmM hg hw N hN.1.2.2.1 f
  refine ⟨?_, hP.nodup_edgeData_snd hNFD hleaf⟩
  rw [Labelling.signedMult, ← Nat.cast_prod, N.ncard_leaves hM h hg hN,
    ite_eq_right fun ⟨z, hz, hz1⟩ ↦ hleaf z hz hz1, add_zero,
    CompatibleMember.prod_rowDen_eq hM h hg hH huv N hN hNFD hf hleaf hP hr0]
  simp only [CompatibleMember.ite_exists_source_eq ℓ hℓ]

/-- Prop. 4.8(1) in Case {w3-r1-nd3-t3}: every picture edge continues an edge at `A₀` of its own
size, so rule (U) gives both members `D⁰ / 2^{l(T₀)}`, the B row's weights `(1, 1)`
(`DV19.GluingDatum.W3.T3.balance`). -/
theorem T3.sum_signedMult_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧
            e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ = M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (N : Fin 2 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      (N q).side (f q) x ∩ W4.edgesAt t u = {(![M₀.toDTMorphism.edgeMap e₃,
        M₀.toDTMorphism.edgeMap e₄] : Fin 2 → E(T.contract {t.val})) q} ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(M₀.edgeIndex e₄.val, ℓ e₄.val)},
        {(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)}] :
        Fin 2 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (N q).labelling.signedMult = 0 := by
  have hbal := T3.balance h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ e₄ he ht N hN f hf hpic
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hr0 : ∀ A : V(M₀.graph), A ≠ A₀ →
      M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u → M₀.toDTMorphism.r A = 0 :=
    fun A hA hA' ↦ r_eq_zero_of_ne h huv hcmM hg hw hA₀ hr hA' hA
  have k0 : (N 0).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * (N 0).labelling.matrix.det := by
    rcases (N 0).isFD_or_det_eq_zero hM (hN 0) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 0
    have hd : P.edgeData = {(M₀.edgeIndex e₄.val, ℓ e₄.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 0) (hN 0) hfd (hf 0)
      hP).1, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_left ⟨e₄.val, e₄.prop, rfl, rfl⟩]
    push_cast
    ring
  have k1 : (N 1).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * (N 1).labelling.matrix.det := by
    rcases (N 1).isFD_or_det_eq_zero hM (hN 1) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 1
    have hd : P.edgeData =
        {(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 1) (hN 1) hfd (hf 1)
      hP).1, hd]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    rw [ite_eq_left ⟨e₂.val, e₂.prop, rfl, rfl⟩]
    rw [ite_eq_left ⟨e₃.val, e₃.prop, rfl, rfl⟩]
    push_cast
    ring
  rw [Fin.sum_univ_two] at hbal ⊢
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hbal
  rw [k0, k1]
  linear_combination
    ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * hbal

/-- Prop. 4.8(1) in Case {w3-r1-nd2}: the new edge is inner to the row of `e`, `e'` (`nd(A₀) = 2`),
of size `|e|` or `|e'| = |e| + 1`, so rule (U) gives both members `D⁰ / 2^{l(T₀)}`, the B row's
weights `(1, 1)` (`DV19.GluingDatum.W3.Nd2.balance`). -/
theorem Nd2.sum_signedMult_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 2)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e e' : M₀.graph.ndEdges A₀.val) (hee : e ≠ e')
    (hle : M₀.edgeIndex e.val ≤ M₀.edgeIndex e'.val)
    (N : Fin 2 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      (N q).side (f q) x ∩ W4.edgesAt t u = {(![M₀.toDTMorphism.edgeMap e,
        M₀.toDTMorphism.edgeMap e'] : Fin 2 → E(T.contract {t.val})) q} ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(M₀.edgeIndex e.val + 1, ℓ e.val)},
        {(M₀.edgeIndex e.val, ℓ e.val)}] :
        Fin 2 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (N q).labelling.signedMult = 0 := by
  have hbal := Nd2.balance h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e e' hee hle N hN f hf hpic
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hr0 : ∀ A : V(M₀.graph), A ≠ A₀ →
      M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u → M₀.toDTMorphism.r A = 0 :=
    fun A hA hA' ↦ r_eq_zero_of_ne h huv hcmM hg hw hA₀ hr hA' hA
  obtain ⟨-, -, hsize⟩ := Nd2.sizes h hM hg A₀ hr hnd e e' hee hle
  -- `e` and `e'` lie in one edge of `H(M)`: `A₀` is divalent in `G̃₀`
  have hℓee : ℓ e'.val = ℓ e.val :=
    W2.label_eq_of_ndDegree_eq_two h hg ℓ hℓ hnd e'.prop e.prop
  have k0 : (N 0).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * (N 0).labelling.matrix.det := by
    rcases (N 0).isFD_or_det_eq_zero hM (hN 0) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 0
    have hd : P.edgeData = {(M₀.edgeIndex e.val + 1, ℓ e.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 0) (hN 0) hfd (hf 0)
      hP).1, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_left ⟨e'.val, e'.prop, hℓee, hsize⟩]
    push_cast
    ring
  have k1 : (N 1).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * (N 1).labelling.matrix.det := by
    rcases (N 1).isFD_or_det_eq_zero hM (hN 1) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 1
    have hd : P.edgeData = {(M₀.edgeIndex e.val, ℓ e.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 1) (hN 1) hfd (hf 1)
      hP).1, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_left ⟨e.val, e.prop, rfl, rfl⟩]
    push_cast
    ring
  rw [Fin.sum_univ_two] at hbal ⊢
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hbal
  rw [k0, k1]
  linear_combination
    ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * hbal

/-- Prop. 4.8(1) in Case {w3-r1-nd3-t2-(a=k4)}: rule (U) gives the members the weights
`D⁰ / 2^{l(T₀)} · (1, k₄ - 1, k₂ + 1, k₃ + 1)`, the B row's (`DV19.GluingDatum.W3.T2Eq.balance`).
The edges at `A₀` are assumed to lie in different edges of `H(M)` (`hℓne`; to discharge in
`star_trivalent`). -/
theorem T2Eq.sum_signedMult_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧
            e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (hℓne : ℓ e₂.val ≠ ℓ e₃.val ∧ ℓ e₂.val ≠ ℓ e₄.val ∧ ℓ e₃.val ≠ ℓ e₄.val)
    (N : Fin 4 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      (N q).side (f q) x ∩ W4.edgesAt t u = {(![M₀.toDTMorphism.edgeMap e₄,
        M₀.toDTMorphism.edgeMap e₄,
        M₀.toDTMorphism.edgeMap e₂,
        M₀.toDTMorphism.edgeMap e₃] : Fin 4 → E(T.contract {t.val})) q} ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)},
        {(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)},
        {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)}] :
        Fin 4 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (N q).labelling.signedMult = 0 := by
  have hbal := T2Eq.balance h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ e₄ he ht N hN f hf hpic
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hr0 : ∀ A : V(M₀.graph), A ≠ A₀ →
      M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u → M₀.toDTMorphism.r A = 0 :=
    fun A hA hA' ↦ r_eq_zero_of_ne h huv hcmM hg hw hA₀ hr hA' hA
  have hall := fun {x} (hx : x ∈ M₀.graph.ndEdges A₀.val) ↦
    W2.mem_ndEdges_cases hnd e₂ e₃ e₄ he hx
  have h₂p := M₀.edgeIndex_pos e₂.val
  have h₃p := M₀.edgeIndex_pos e₃.val
  have h₄p := M₀.edgeIndex_pos e₄.val
  obtain ⟨hℓ₂₃, hℓ₂₄, hℓ₃₄⟩ := hℓne
  have k0 : (N 0).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * (N 0).labelling.matrix.det := by
    rcases (N 0).isFD_or_det_eq_zero hM (hN 0) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 0
    have hd : P.edgeData =
        {(M₀.edgeIndex e₂.val, ℓ e₂.val), (M₀.edgeIndex e₃.val, ℓ e₃.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 0) (hN 0) hfd (hf 0)
      hP).1, hd]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    rw [ite_eq_left ⟨e₂.val, e₂.prop, rfl, rfl⟩]
    rw [ite_eq_left ⟨e₃.val, e₃.prop, rfl, rfl⟩]
    push_cast
    ring
  have k1 : (N 1).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
        (((M₀.edgeIndex e₄.val : ℝ) - 1) * (N 1).labelling.matrix.det) := by
    rcases (N 1).isFD_or_det_eq_zero hM (hN 1) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 1
    have hd : P.edgeData = {(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 1) (hN 1) hfd (hf 1)
      hP).1, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast [Nat.cast_sub (show 1 ≤ M₀.edgeIndex e₄.val by omega)]
    ring
  have k2 : (N 2).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
        (((M₀.edgeIndex e₂.val : ℝ) + 1) * (N 2).labelling.matrix.det) := by
    rcases (N 2).isFD_or_det_eq_zero hM (hN 2) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 2
    have hd : P.edgeData = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 2) (hN 2) hfd (hf 2)
      hP).1, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast
    ring
  have k3 : (N 3).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
        (((M₀.edgeIndex e₃.val : ℝ) + 1) * (N 3).labelling.matrix.det) := by
    rcases (N 3).isFD_or_det_eq_zero hM (hN 3) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 3
    have hd : P.edgeData = {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 3) (hN 3) hfd (hf 3)
      hP).1, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast
    ring
  rw [Fin.sum_univ_four] at hbal ⊢
  simp only [Fin.isValue, Matrix.cons_val] at hbal
  rw [k0, k1, k2, k3]
  linear_combination
    ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * hbal

/-- Prop. 4.8(1) in Case {w3-r1-nd3-t2-(a>k4)}: rule (U) gives the members the weights
`D⁰ / 2^{l(T₀)} · (k₄ - 1, k₄ + 1, k₂ - 1, k₂ + 1, k₃ - 1, k₃ + 1)`, the B row's
(`DV19.GluingDatum.W3.T2Gt.balance`). The edges at `A₀` are assumed to lie in different edges of
`H(M)` (`hℓne`; to discharge in `star_trivalent`). -/
theorem T2Gt.sum_signedMult_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧
            e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₄ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (hℓne : ℓ e₂.val ≠ ℓ e₃.val ∧ ℓ e₂.val ≠ ℓ e₄.val ∧ ℓ e₃.val ≠ ℓ e₄.val)
    (N : Fin 6 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hpic : ∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
      (N q).tree.Inc (N q).edge.val x.val ∧
      (N q).side (f q) x ∩ W4.edgesAt t u = {(![M₀.toDTMorphism.edgeMap e₄,
        M₀.toDTMorphism.edgeMap e₄,
        M₀.toDTMorphism.edgeMap e₂,
        M₀.toDTMorphism.edgeMap e₂,
        M₀.toDTMorphism.edgeMap e₃,
        M₀.toDTMorphism.edgeMap e₃] : Fin 6 → E(T.contract {t.val})) q} ∧
      (N q).HasPictureVia (f q) A₀ P ∧
      P.edgeData = (![{(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)},
        {(M₀.edgeIndex e₄.val + 1, ℓ e₄.val)},
        {(M₀.edgeIndex e₂.val - 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
        {(M₀.edgeIndex e₃.val - 1, ℓ e₃.val)},
        {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)}] :
        Fin 6 → Multiset (ℕ × Fin m)) q) :
    ∑ q, (N q).labelling.signedMult = 0 := by
  have hbal := T2Gt.balance h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ e₂ e₃ e₄ he ht N hN f hf hpic
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hr0 : ∀ A : V(M₀.graph), A ≠ A₀ →
      M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u → M₀.toDTMorphism.r A = 0 :=
    fun A hA hA' ↦ r_eq_zero_of_ne h huv hcmM hg hw hA₀ hr hA' hA
  have hall := fun {x} (hx : x ∈ M₀.graph.ndEdges A₀.val) ↦
    W2.mem_ndEdges_cases hnd e₂ e₃ e₄ he hx
  have h₂p := M₀.edgeIndex_pos e₂.val
  have h₃p := M₀.edgeIndex_pos e₃.val
  have h₄p := M₀.edgeIndex_pos e₄.val
  obtain ⟨hℓ₂₃, hℓ₂₄, hℓ₃₄⟩ := hℓne
  have k0 : (N 0).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
        (((M₀.edgeIndex e₄.val : ℝ) - 1) * (N 0).labelling.matrix.det) := by
    rcases (N 0).isFD_or_det_eq_zero hM (hN 0) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 0
    have hd : P.edgeData = {(M₀.edgeIndex e₄.val - 1, ℓ e₄.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 0) (hN 0) hfd (hf 0)
      hP).1, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast [Nat.cast_sub (show 1 ≤ M₀.edgeIndex e₄.val by omega)]
    ring
  have k1 : (N 1).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
        (((M₀.edgeIndex e₄.val : ℝ) + 1) * (N 1).labelling.matrix.det) := by
    rcases (N 1).isFD_or_det_eq_zero hM (hN 1) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 1
    have hd : P.edgeData = {(M₀.edgeIndex e₄.val + 1, ℓ e₄.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 1) (hN 1) hfd (hf 1)
      hP).1, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast
    ring
  have k2 : (N 2).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
        (((M₀.edgeIndex e₂.val : ℝ) - 1) * (N 2).labelling.matrix.det) := by
    rcases (N 2).isFD_or_det_eq_zero hM (hN 2) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 2
    have hd : P.edgeData = {(M₀.edgeIndex e₂.val - 1, ℓ e₂.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 2) (hN 2) hfd (hf 2)
      hP).1, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast [Nat.cast_sub (show 1 ≤ M₀.edgeIndex e₂.val by omega)]
    ring
  have k3 : (N 3).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
        (((M₀.edgeIndex e₂.val : ℝ) + 1) * (N 3).labelling.matrix.det) := by
    rcases (N 3).isFD_or_det_eq_zero hM (hN 3) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 3
    have hd : P.edgeData = {(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 3) (hN 3) hfd (hf 3)
      hP).1, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast
    ring
  have k4 : (N 4).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
        (((M₀.edgeIndex e₃.val : ℝ) - 1) * (N 4).labelling.matrix.det) := by
    rcases (N 4).isFD_or_det_eq_zero hM (hN 4) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 4
    have hd : P.edgeData = {(M₀.edgeIndex e₃.val - 1, ℓ e₃.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 4) (hN 4) hfd (hf 4)
      hP).1, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast [Nat.cast_sub (show 1 ≤ M₀.edgeIndex e₃.val by omega)]
    ring
  have k5 : (N 5).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard *
        (((M₀.edgeIndex e₃.val : ℝ) + 1) * (N 5).labelling.matrix.det) := by
    rcases (N 5).isFD_or_det_eq_zero hM (hN 5) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    obtain ⟨x, P, -, -, hP, hdata⟩ := hpic 5
    have hd : P.edgeData = {(M₀.edgeIndex e₃.val + 1, ℓ e₃.val)} := hdata
    rw [(signedMult_eq_of_three_le h huv hM hg hH hw.ge A₀ ℓ hℓ hr0 (N 5) (hN 5) hfd (hf 5)
      hP).1, hd]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [ite_eq_right (by
      rintro ⟨x, hx, hl, hk⟩
      rcases hall hx with rfl | rfl | rfl <;> omega)]
    push_cast
    ring
  rw [Fin.sum_univ_six] at hbal ⊢
  simp only [Fin.isValue, Matrix.cons_val] at hbal
  rw [k0, k1, k2, k3, k4, k5]
  linear_combination
    ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * hbal

end W3

namespace W4

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)}

/-- Prop. 4.8(1) in Case {w4}: `ch w₀ = 0`, so every vertex above `w₀` has `r₀ = 0`, every row
keeps its denominator, and no member has a new leaf (`val w₀ = 4`); rule (U) gives all three
members `D⁰ / 2^{l(T₀)}`, the B row's weights `(1, 1, 1)` (`DV19.GluingDatum.W4.balance`). -/
theorem sum_signedMult_eq_zero (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    {L : M.Labelling m m} (s₀ : E(T.contract {t.val})) (hs₀ : s₀ ∈ edgesAt t u)
    (s : Fin 3 → E(T.contract {t.val})) (hs : Function.Injective s)
    (hs' : ∀ q, s q ∈ edgesAt t u ∧ s q ≠ s₀)
    (N : Fin 3 → CompatibleMember L M₀) (hN : ∀ q, (N q).datum.InPStar g M₀)
    (f : ∀ q, M₀.Iso (N q).limit) (hf : ∀ q, CompatibleVia L (N q).labelling (f q))
    (hside : ∀ q, ∃ x : V((N q).tree), (N q).tree.Inc (N q).edge.val x.val ∧
      (N q).side (f q) x ∩ edgesAt t u = {s₀, s q}) :
    ∑ q, (N q).labelling.signedMult = 0 := by
  have hbal := balance h huv hM hg hH hw s₀ hs₀ s hs hs' N hN f hf hside
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hC := h.change_add_degree huv hg hcmM
  rw [hw] at hC
  have hr0 : ∀ A : V(M₀.graph),
      M₀.toDTMorphism.vertexMap A = contractVertex {t.val} u → M₀.toDTMorphism.r A = 0 := by
    intro A hA
    have h1 := M₀.toDTMorphism.r_le_change A
    have h2 := M₀.toDTMorphism.r_nonneg A
    rw [hA] at h1
    push_cast at hC
    omega
  have key : ∀ q, (N q).labelling.signedMult =
      ((∏ i, (Finset.univ.erase (L.tree t)).lcm fun c ↦ (L.matrixRat i c).den : ℕ) : ℝ) /
        2 ^ {x | (T.contract {t.val}).degree x = 1}.ncard * (N q).labelling.matrix.det := by
    intro q
    rcases (N q).isFD_or_det_eq_zero hM (hN q) with hfd | h0
    swap
    · simp [Labelling.signedMult, h0]
    have hleaf := W3.degree_ne_one_of_three_le h huv hcmM hg (by omega) (N q)
      (hN q).1.2.2.1 (f q)
    rw [Labelling.signedMult, ← Nat.cast_prod, (N q).ncard_leaves hM h hg (hN q),
      ite_eq_right fun ⟨z, hz, hz1⟩ ↦ hleaf z hz hz1, add_zero,
      CompatibleMember.prod_rowDen_eq_of_forall_r_eq_zero hM h hg hH huv (N q) (hN q) hfd (f q)
        hr0]
  rw [Finset.sum_congr rfl fun q _ ↦ key q, ← Finset.mul_sum, hbal, mul_zero]

end W4

end GluingDatum

end DV19
