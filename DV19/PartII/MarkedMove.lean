/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.NWallRep
public import DV19.PartII.MarkedNear
public import DV19.ForMathlib.DoubleCount
public import DV19.PartII.MarkedFace
public import DV19.ForMathlib.Analysis.HyperplaneFace
public import DV19.ForMathlib.Graph.Trivalent
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# A wall of the second kind seen from two graphs

Var26, Theorem 1, marked form. Let `H` and `H'` be connected trivalent graphs with the same
labels on their edges, whose contractions at the edge `k` labelled `i₀` agree (as for a Whitehead
move at `k`). At a point `y₀` that vanishes exactly at `i₀` and lies on no other wall of `H` or
`H'`, the facet classes of `H` and of `H'` carry the same total `|Mult|`
(`DV19.finsum_facetClasses_eq`): grouped by their limits, each group has the same number of
classes over both graphs, all with one `|Mult|` (`DV19.NFacetRep.exists_count`), and the double
counting `finsum_mem_eq_of_rel` compares the sums.

Hence the move step of Theorem 1 (`DV19.markedCount_eq_catalan_of_isWhiteheadMove`): if the marked
count over `K` is `C_n` at every general point, so is the count over a Whitehead move `K'` of `K`.
Choose `y₀` on the wall `y_{λ(h)} = 0` of the moved edge `h` and on no other wall of `K` or `K'`
(`Module.Dual.exists_eq_zero_forall_pos_ker_eq`); near `y₀`, both counts are their facet sums
(`DV19.markedCount_eq_finsum_facetClasses`), which agree; a point there general for both graphs
(`DV19.exists_isGeneral_isGeneral_mem_ball`) carries `C_n` over `K`, and the walk over `K'` (4e
with the balance 4d, `DV19.markedCount_eq_of_isGeneral`) spreads it.
-/

@[expose] public section

open Graph Metric

namespace DV19

variable {α β : Type*} {n : ℕ}

namespace NFacetRep

variable {K K₂ : Graph α β} {lam : E(K) ≃ Fin (6 * n - 3)} {y₀ : Fin (6 * n - 3) → ℝ}

/-- The labelled isomorphism `K₂ / k ≅ H₀` for a facet representative `X` over `K`, given
`K₂ / k ≅ K / k` keeping the edges and their labels (for `K₂ = K` the identity, for a Whitehead
move the contraction iso): `X` contracts the edge of `K` labelled `i₀` (the zero coordinate of
`y₀`, `DV19.GluingDatum.Labelling.apply_eq_zero_iff_subset_edgesAbove`), so
`DV19.NFacetRep.exists_contract_iso` applies, and the labels are those of the marking. -/
theorem exists_labelled_contract_iso (X : NFacetRep K lam y₀) {i₀ : Fin (6 * n - 3)}
    (hy₀ : y₀ i₀ = 0) (hpos : ∀ i, i ≠ i₀ → 0 < y₀ i) (lam₂ : E(K₂) ≃ Fin (6 * n - 3))
    (χ : (K₂.contract {(lam₂.symm i₀).val}).Iso (K.contract {(lam.symm i₀).val}))
    (hχ : ∀ e, (χ.edgeEquiv e).val = e.val)
    (hlab : ∀ e (h1 : e ∈ E(K)) (h2 : e ∈ E(K₂)), lam ⟨e, h1⟩ = lam₂ ⟨e, h2⟩) :
    ∃ ψ : (K₂.contract {(lam₂.symm i₀).val}).Iso (combinatorialType X.limit.graph),
      (∀ e (he : e ∈ E(K₂.contract {(lam₂.symm i₀).val})) e₀
        (c : E(combinatorialType X.rep.datum.graph)),
        e₀ ∈ (ψ.edgeEquiv ⟨e, he⟩).val → X.isLimit.edgeOver e₀ ∈ c.val →
          lam₂ ⟨e, he.1⟩ = (X.rep.labelling lam).source c) ∧
      ∀ c : E(combinatorialType X.rep.datum.graph),
        c.val ⊆ X.rep.datum.edgesAbove X.edge → i₀ = (X.rep.labelling lam).source c := by
  set L := X.rep.labelling lam with hL
  have hzero : ∀ c : E(combinatorialType X.rep.datum.graph),
      y₀ (L.source c) = 0 ↔ c.val ⊆ X.rep.datum.edgesAbove X.edge := fun c ↦ by
    rw [GluingDatum.Labelling.apply_eq_zero_iff_subset_edgesAbove L X.face c,
      Equiv.symm_apply_apply]
  have hsrc : ∀ e, L.source (X.rep.marking.edgeEquiv e) = lam e := fun e ↦ by
    simp [hL, MarkedRep.labelling]
  have hh : (X.rep.marking.edgeEquiv (lam.symm i₀)).val ⊆ X.rep.datum.edgesAbove X.edge := by
    rw [← hzero, hsrc, Equiv.apply_symm_apply, hy₀]
  obtain ⟨ψX, hψX⟩ := X.exists_contract_iso hh
  refine ⟨χ.trans ψX, fun e he e₀ c he₀ hc ↦ ?_, fun c hc ↦ ?_⟩
  · have he' : e ∈ E(K.contract {(lam.symm i₀).val}) := by
      have := (χ.edgeEquiv ⟨e, he⟩).prop
      rwa [hχ] at this
    have hχe : χ.edgeEquiv ⟨e, he⟩ = ⟨e, he'⟩ := Subtype.ext (hχ _)
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, hχe] at he₀
    have hm := (hψX e _ e₀).mp he₀
    have hcm : c = X.rep.marking.edgeEquiv ⟨e, he'.1⟩ :=
      Subtype.ext ((val_eq_chain_of_mem hc).trans (val_eq_chain_of_mem hm).symm)
    rw [hcm, hsrc]
    exact (hlab e he'.1 he.1).symm
  · by_contra hne
    have := hpos _ (Ne.symm hne)
    rw [(hzero c).mpr hc] at this
    exact lt_irrefl _ this

/-- The count of the group of `X` over `K` and over a second graph `K₂` with the same contraction
at the edge labelled `i₀`: `n' ≥ 1` related classes over each, all with one `|Mult|`
(`DV19.NFacetRep.exists_count`, with `DV19.NFacetRep.exists_labelled_contract_iso`). -/
theorem exists_count_pair (X : NFacetRep K lam y₀) (hn : 2 ≤ n) {i₀ : Fin (6 * n - 3)}
    (hy₀ : y₀ i₀ = 0) (hpos : ∀ i, i ≠ i₀ → 0 < y₀ i) [Finite V(K)] [Finite E(K)]
    [Finite V(K₂)] [Finite E(K₂)] (hK : K.Connected) (hV : 3 < V(K).encard)
    (h3 : ∀ x ∈ V(K), K.degree x = 3) (hK₂ : K₂.Connected) (hV₂ : 3 < V(K₂).encard)
    (h3₂ : ∀ x ∈ V(K₂), K₂.degree x = 3) (lam₂ : E(K₂) ≃ Fin (6 * n - 3)) {u v u₂ v₂ : α}
    (hk : K.IsLink (lam.symm i₀).val u v) (huv : u ≠ v)
    (hk₂ : K₂.IsLink (lam₂.symm i₀).val u₂ v₂) (huv₂ : u₂ ≠ v₂)
    (χ : (K₂.contract {(lam₂.symm i₀).val}).Iso (K.contract {(lam.symm i₀).val}))
    (hχ : ∀ e, (χ.edgeEquiv e).val = e.val)
    (hlab : ∀ e (h1 : e ∈ E(K)) (h2 : e ∈ E(K₂)), lam ⟨e, h1⟩ = lam₂ ⟨e, h2⟩) :
    ∃ (n' : ℕ) (μ : ℝ), 0 < n' ∧
      ({c : MarkedClass K n | ∃ Y : NFacetRep K lam y₀, ⟦Y.rep⟧ = c ∧ X.Rel Y}.ncard = n' ∧
        ∀ c ∈ {c : MarkedClass K n | ∃ Y : NFacetRep K lam y₀, ⟦Y.rep⟧ = c ∧ X.Rel Y},
          c.absMult lam = μ) ∧
      ({c : MarkedClass K₂ n | ∃ Y : NFacetRep K₂ lam₂ y₀, ⟦Y.rep⟧ = c ∧ X.Rel Y}.ncard = n' ∧
        ∀ c ∈ {c : MarkedClass K₂ n | ∃ Y : NFacetRep K₂ lam₂ y₀, ⟦Y.rep⟧ = c ∧ X.Rel Y},
          c.absMult lam₂ = μ) := by
  obtain ⟨n', μ, hn', hcount⟩ := X.exists_count hn hy₀ hpos
  obtain ⟨ψ₁, hψ₁, hk₁⟩ := X.exists_labelled_contract_iso hy₀ hpos lam (Graph.Iso.refl _)
    (fun e ↦ by rw [Graph.Iso.refl_edgeEquiv]; rfl) (fun _ _ _ ↦ rfl)
  obtain ⟨ψ₂, hψ₂, -⟩ := X.exists_labelled_contract_iso hy₀ hpos lam₂ χ hχ hlab
  exact ⟨n', μ, hn', hcount K inferInstance inferInstance hK hV h3 lam u v hk huv ψ₁ hψ₁ hk₁,
    hcount K₂ inferInstance inferInstance hK₂ hV₂ h3₂ lam₂ u₂ v₂ hk₂ huv₂ ψ₂ hψ₂ hk₁⟩

end NFacetRep

/-- **The facet sums agree across a wall of the second kind, from the representatives**:
`DV19.finsum_facetClasses_eq_on` when every facet class that occurs has a facet representative of
the second kind. Each group of related representatives is compared by itself, so `y₀` may lie on
several walls. -/
theorem finsum_facetClasses_eq_of_reps {H H' : Graph α β} [Finite V(H)] [Finite E(H)] [Finite V(H')]
    [Finite E(H')] (hn : 2 ≤ n) (hHc : H.Connected) (hV : 3 < V(H).encard)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hH'c : H'.Connected) (hV' : 3 < V(H').encard)
    (h3' : ∀ x ∈ V(H'), H'.degree x = 3) (lam : E(H) ≃ Fin (6 * n - 3))
    (lam' : E(H') ≃ Fin (6 * n - 3)) {i₀ : Fin (6 * n - 3)} {u v u' v' : α}
    (hk : H.IsLink (lam.symm i₀).val u v) (huv : u ≠ v)
    (hk' : H'.IsLink (lam'.symm i₀).val u' v') (huv' : u' ≠ v')
    (χ : (H'.contract {(lam'.symm i₀).val}).Iso (H.contract {(lam.symm i₀).val}))
    (hχ : ∀ e, (χ.edgeEquiv e).val = e.val)
    (hlab : ∀ e (h1 : e ∈ E(H)) (h2 : e ∈ E(H')), lam ⟨e, h1⟩ = lam' ⟨e, h2⟩)
    {y₀ : Fin (6 * n - 3) → ℝ} (hy₀ : y₀ i₀ = 0) (hpos : ∀ i, i ≠ i₀ → 0 < y₀ i)
    (C : Set (MarkedClass H n)) (C' : Set (MarkedClass H' n))
    (hCC : ∀ (X : NFacetRep H lam y₀) (Y : NFacetRep H' lam' y₀), X.Rel Y →
      ((⟦X.rep⟧ : MarkedClass H n) ∈ C ↔ (⟦Y.rep⟧ : MarkedClass H' n) ∈ C'))
    (hrep : ∀ a ∈ facetClasses H n lam y₀ ∩ C,
      ∃ X : NFacetRep H lam y₀, (⟦X.rep⟧ : MarkedClass H n) = a)
    (hrep' : ∀ b ∈ facetClasses H' n lam' y₀ ∩ C',
      ∃ Y : NFacetRep H' lam' y₀, (⟦Y.rep⟧ : MarkedClass H' n) = b) :
    ∑ᶠ c ∈ facetClasses H n lam y₀ ∩ C, c.absMult lam =
      ∑ᶠ c ∈ facetClasses H' n lam' y₀ ∩ C', c.absMult lam' := by
  classical
  have hχ' : ∀ e, (χ.symm.edgeEquiv e).val = e.val := fun e ↦ by
    have := hχ (χ.symm.edgeEquiv e)
    rw [Graph.Iso.symm_edgeEquiv, Equiv.apply_symm_apply] at this
    rw [Graph.Iso.symm_edgeEquiv]
    exact this.symm
  have hlab' : ∀ e (h1 : e ∈ E(H')) (h2 : e ∈ E(H)), lam' ⟨e, h1⟩ = lam ⟨e, h2⟩ :=
    fun e h1 h2 ↦ (hlab e h2 h1).symm
  set R : MarkedClass H n → MarkedClass H' n → Prop := fun a b ↦
    ∃ (X : NFacetRep H lam y₀) (Y : NFacetRep H' lam' y₀), ⟦X.rep⟧ = a ∧ ⟦Y.rep⟧ = b ∧ X.Rel Y
    with hR
  -- the classes related to a representative
  have hS1 : ∀ X : NFacetRep H lam y₀, (⟦X.rep⟧ : MarkedClass H n) ∈ C →
      {b | b ∈ facetClasses H' n lam' y₀ ∩ C' ∧ R ⟦X.rep⟧ b} =
        {c : MarkedClass H' n | ∃ Y : NFacetRep H' lam' y₀, ⟦Y.rep⟧ = c ∧ X.Rel Y} := by
    intro X hXC
    ext b
    constructor
    · rintro ⟨-, X', Y, hX', rfl, hX'Y⟩
      exact ⟨Y, rfl, (NFacetRep.rel_of_equiv (Quotient.exact hX'.symm)).trans hX'Y⟩
    · rintro ⟨Y, rfl, hXY⟩
      exact ⟨⟨Y.mem_facetClasses, (hCC X Y hXY).mp hXC⟩, X, Y, rfl, rfl, hXY⟩
  have hS2 : ∀ Y : NFacetRep H' lam' y₀, (⟦Y.rep⟧ : MarkedClass H' n) ∈ C' →
      {a | a ∈ facetClasses H n lam y₀ ∩ C ∧ R a ⟦Y.rep⟧} =
        {c : MarkedClass H n | ∃ X : NFacetRep H lam y₀, ⟦X.rep⟧ = c ∧ Y.Rel X} := by
    intro Y hYC
    ext a
    constructor
    · rintro ⟨-, X, Y', rfl, hY', hXY'⟩
      exact ⟨X, rfl, (NFacetRep.rel_of_equiv (Quotient.exact hY'.symm)).trans hXY'.symm⟩
    · rintro ⟨X, rfl, hYX⟩
      exact ⟨⟨X.mem_facetClasses, (hCC X Y hYX.symm).mpr hYC⟩, X, Y, rfl, rfl, hYX.symm⟩
  have hcX := fun X : NFacetRep H lam y₀ ↦ X.exists_count_pair hn hy₀ hpos hHc hV h3 hH'c hV'
    h3' lam' hk huv hk' huv' χ hχ hlab
  have hcY := fun Y : NFacetRep H' lam' y₀ ↦ Y.exists_count_pair hn hy₀ hpos hH'c hV' h3' hHc hV
    h3 lam hk' huv' hk huv χ.symm hχ' hlab'
  refine finsum_mem_eq_of_rel (Set.toFinite _) (Set.toFinite _) R (fun c ↦ c.absMult lam)
    (fun c ↦ c.absMult lam')
    (fun a ↦ {b | b ∈ facetClasses H' n lam' y₀ ∩ C' ∧ R a b}.ncard)
    (fun b ↦ {a | a ∈ facetClasses H n lam y₀ ∩ C ∧ R a b}.ncard) ?_ ?_ ?_
  · rintro a ⟨ha, haC⟩
    obtain ⟨X, rfl⟩ := hrep a ⟨ha, haC⟩
    obtain ⟨n', μ, hn', -, h2, -⟩ := hcX X
    refine ⟨rfl, ?_⟩
    rw [hS1 X haC, h2]
    exact hn'
  · rintro b ⟨hb, hbC⟩
    obtain ⟨Y, rfl⟩ := hrep' b ⟨hb, hbC⟩
    obtain ⟨n', μ, hn', -, h2, -⟩ := hcY Y
    refine ⟨rfl, ?_⟩
    rw [hS2 Y hbC, h2]
    exact hn'
  · rintro a ⟨-, haC⟩ b ⟨-, hbC⟩ ⟨X, Y, rfl, rfl, hXY⟩
    obtain ⟨n', μ, -, ⟨h1, h1μ⟩, h2, h2μ⟩ := hcX X
    refine ⟨(h1μ _ ⟨X, rfl, NFacetRep.Rel.refl X⟩).trans (h2μ _ ⟨Y, rfl, hXY⟩).symm, ?_⟩
    have hYX : {c : MarkedClass H n | ∃ X' : NFacetRep H lam y₀, ⟦X'.rep⟧ = c ∧ Y.Rel X'} =
        {c : MarkedClass H n | ∃ X' : NFacetRep H lam y₀, ⟦X'.rep⟧ = c ∧ X.Rel X'} := by
      ext c
      exact exists_congr fun X' ↦ and_congr_right fun _ ↦
        ⟨fun h ↦ hXY.trans h, fun h ↦ hXY.symm.trans h⟩
    change {b | b ∈ facetClasses H' n lam' y₀ ∩ C' ∧ R ⟦X.rep⟧ b}.ncard =
      {a | a ∈ facetClasses H n lam y₀ ∩ C ∧ R a ⟦Y.rep⟧}.ncard
    rw [hS1 X haC, hS2 Y hbC, hYX, h1, h2]

/-- **The facet sums of two corresponding families agree across a wall of the second kind**
(Var26, Theorem 1): `DV19.finsum_facetClasses_eq` for `C` over `H` and `C'` over `H'`, when
related facet representatives are in `C` and in `C'` together. -/
theorem finsum_facetClasses_eq_on {H H' : Graph α β} [Finite V(H)] [Finite E(H)] [Finite V(H')]
    [Finite E(H')] (hn : 2 ≤ n) (hHc : H.Connected) (hV : 3 < V(H).encard)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hH'c : H'.Connected) (hV' : 3 < V(H').encard)
    (h3' : ∀ x ∈ V(H'), H'.degree x = 3) (lam : E(H) ≃ Fin (6 * n - 3))
    (lam' : E(H') ≃ Fin (6 * n - 3)) {i₀ : Fin (6 * n - 3)} {u v u' v' : α}
    (hk : H.IsLink (lam.symm i₀).val u v) (huv : u ≠ v)
    (hk' : H'.IsLink (lam'.symm i₀).val u' v') (huv' : u' ≠ v')
    (χ : (H'.contract {(lam'.symm i₀).val}).Iso (H.contract {(lam.symm i₀).val}))
    (hχ : ∀ e, (χ.edgeEquiv e).val = e.val)
    (hlab : ∀ e (h1 : e ∈ E(H)) (h2 : e ∈ E(H')), lam ⟨e, h1⟩ = lam' ⟨e, h2⟩)
    {y₀ : Fin (6 * n - 3) → ℝ} (hy₀ : y₀ i₀ = 0) (hpos : ∀ i, i ≠ i₀ → 0 < y₀ i)
    (hone : ∀ (P : MarkedRep H n) j, P.wall lam j y₀ = 0 →
      LinearMap.ker (P.wall lam j) = LinearMap.ker (LinearMap.proj i₀))
    (hone' : ∀ (P : MarkedRep H' n) j, P.wall lam' j y₀ = 0 →
      LinearMap.ker (P.wall lam' j) = LinearMap.ker (LinearMap.proj i₀))
    (C : Set (MarkedClass H n)) (C' : Set (MarkedClass H' n))
    (hCC : ∀ (X : NFacetRep H lam y₀) (Y : NFacetRep H' lam' y₀), X.Rel Y →
      ((⟦X.rep⟧ : MarkedClass H n) ∈ C ↔ (⟦Y.rep⟧ : MarkedClass H' n) ∈ C')) :
    ∑ᶠ c ∈ facetClasses H n lam y₀ ∩ C, c.absMult lam =
      ∑ᶠ c ∈ facetClasses H' n lam' y₀ ∩ C', c.absMult lam' := by
  classical
  have hloop : ∀ x, ¬ H.IsLink (lam.symm i₀).val x x := fun x hx ↦ by
    rcases hx.eq_and_eq_or_eq_and_eq hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact huv (h1.symm.trans h2)
    · exact huv (h1.symm.trans h2).symm
  have hloop' : ∀ x, ¬ H'.IsLink (lam'.symm i₀).val x x := fun x hx ↦ by
    rcases hx.eq_and_eq_or_eq_and_eq hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact huv' (h1.symm.trans h2)
    · exact huv' (h1.symm.trans h2).symm
  refine finsum_facetClasses_eq_of_reps hn hHc hV h3 hH'c hV' h3' lam lam' hk huv hk' huv' χ hχ
    hlab hy₀ hpos C C' hCC (fun a ha ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨ha, -⟩ := ha
    induction a using Quotient.inductionOn with
    | h P =>
      obtain ⟨X, hX⟩ := NFacetRep.exists_rep hy₀ hpos hone hloop ha
      exact ⟨X, by rw [hX]⟩
  · obtain ⟨hb, -⟩ := hb
    induction b using Quotient.inductionOn with
    | h P =>
      obtain ⟨Y, hY⟩ := NFacetRep.exists_rep hy₀ hpos hone' hloop' hb
      exact ⟨Y, by rw [hY]⟩

/-- **(N): the facet sums agree across a wall of the second kind** (Var26, Theorem 1, marked
form). Let `H`, `H'` be connected trivalent graphs (with at least four vertices) with the same
labels on their edges, whose contractions at the edge labelled `i₀` agree, and let `y₀` vanish
exactly at `i₀` and lie on no wall of `H` or `H'` other than `y_{i₀} = 0`. Then the facet classes
of `H` and of `H'` at `y₀` carry the same total `|Mult|`. Relate a class over `H` and a class
over `H'` when their facet representatives have related limits; each class is related to `n'`
classes of the other graph, all with its `|Mult|`, and `n'` depends only on the group
(`DV19.NFacetRep.exists_count_pair`), so the double counting `finsum_mem_eq_of_rel` applies. -/
theorem finsum_facetClasses_eq {H H' : Graph α β} [Finite V(H)] [Finite E(H)] [Finite V(H')]
    [Finite E(H')] (hn : 2 ≤ n) (hHc : H.Connected) (hV : 3 < V(H).encard)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hH'c : H'.Connected) (hV' : 3 < V(H').encard)
    (h3' : ∀ x ∈ V(H'), H'.degree x = 3) (lam : E(H) ≃ Fin (6 * n - 3))
    (lam' : E(H') ≃ Fin (6 * n - 3)) {i₀ : Fin (6 * n - 3)} {u v u' v' : α}
    (hk : H.IsLink (lam.symm i₀).val u v) (huv : u ≠ v)
    (hk' : H'.IsLink (lam'.symm i₀).val u' v') (huv' : u' ≠ v')
    (χ : (H'.contract {(lam'.symm i₀).val}).Iso (H.contract {(lam.symm i₀).val}))
    (hχ : ∀ e, (χ.edgeEquiv e).val = e.val)
    (hlab : ∀ e (h1 : e ∈ E(H)) (h2 : e ∈ E(H')), lam ⟨e, h1⟩ = lam' ⟨e, h2⟩)
    {y₀ : Fin (6 * n - 3) → ℝ} (hy₀ : y₀ i₀ = 0) (hpos : ∀ i, i ≠ i₀ → 0 < y₀ i)
    (hone : ∀ (P : MarkedRep H n) j, P.wall lam j y₀ = 0 →
      LinearMap.ker (P.wall lam j) = LinearMap.ker (LinearMap.proj i₀))
    (hone' : ∀ (P : MarkedRep H' n) j, P.wall lam' j y₀ = 0 →
      LinearMap.ker (P.wall lam' j) = LinearMap.ker (LinearMap.proj i₀)) :
    ∑ᶠ c ∈ facetClasses H n lam y₀, c.absMult lam =
      ∑ᶠ c ∈ facetClasses H' n lam' y₀, c.absMult lam' := by
  have h := finsum_facetClasses_eq_on hn hHc hV h3 hH'c hV' h3' lam lam' hk huv hk' huv' χ hχ
    hlab hy₀ hpos hone hone' Set.univ Set.univ fun _ _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  simpa only [Set.inter_univ] using h

/-- **The move step** (Var26, proof of Theorem 1) for families `C` over `K` and `C'` over a
Whitehead move `K'` of `K` at the edge `h`, with the same labels, that correspond at the wall `y_h =
0`: if the count of `C` is `v` at every general point, so is that of `C'`. -/
theorem markedCountOn_eq_of_isWhiteheadMoveAt {K K' : Graph α β} [Finite V(K)] [Finite E(K)]
    (hn : 2 ≤ n) (hK : K.Connected) (h3 : ∀ x ∈ V(K), K.degree x = 3) (hg : K.genus = 2 * n)
    {h a c : β} {u v : α} (hm : IsWhiteheadMoveAt K K' h a c u v) (C : Set (MarkedClass K n))
    (C' : Set (MarkedClass K' n))
    (hC' : ∀ (lam' : E(K') ≃ Fin (6 * n - 3)) (y₀ : Fin (6 * n - 3) → ℝ), (∀ i, 0 < y₀ i) →
      ∀ X Z : FacetRep lam' y₀, X.Rel Z →
        ((⟦X.rep⟧ : MarkedClass K' n) ∈ C' ↔ (⟦Z.rep⟧ : MarkedClass K' n) ∈ C'))
    (hCC' : ∀ (lam : E(K) ≃ Fin (6 * n - 3)) (lam' : E(K') ≃ Fin (6 * n - 3)),
      (∀ e (h1 : e ∈ E(K)) (h2 : e ∈ E(K')), lam ⟨e, h1⟩ = lam' ⟨e, h2⟩) →
      ∀ y₀ : Fin (6 * n - 3) → ℝ, (∀ e : E(K), e.val ≠ h → 0 < y₀ (lam e)) →
      ∀ (X : NFacetRep K lam y₀) (Y : NFacetRep K' lam' y₀), X.Rel Y →
        ((⟦X.rep⟧ : MarkedClass K n) ∈ C ↔ (⟦Y.rep⟧ : MarkedClass K' n) ∈ C'))
    {w : ℝ} (hP : ∀ lam y, IsGeneral K n lam y → markedCountOn C lam y = w)
    (lam' : E(K') ≃ Fin (6 * n - 3)) {y : Fin (6 * n - 3) → ℝ} (hy : IsGeneral K' n lam' y) :
    markedCountOn C' lam' y = w := by
  classical
  have hmAt := hm
  have hVe := hmAt.vertexSet_eq
  have hEe := hmAt.edgeSet_eq
  have : Finite V(K') := by rw [hVe]; infer_instance
  have : Finite E(K') := by rw [hEe]; infer_instance
  have hK' := hmAt.connected hK
  have h3' : ∀ x ∈ V(K'), K'.degree x = 3 := fun x hx ↦ by
    rw [hmAt.degree_eq x]
    exact h3 x (hVe ▸ hx)
  have hg' : K'.genus = 2 * n := hmAt.genus_eq.trans hg
  have hV := Graph.three_lt_encard_vertexSet h3 (by rw [hg]; omega)
  have hV' := Graph.three_lt_encard_vertexSet h3' (by rw [hg']; omega)
  -- the labels of `K'` label `K`
  set lam : E(K) ≃ Fin (6 * n - 3) :=
    (Equiv.subtypeEquivRight (p := (· ∈ E(K))) (q := (· ∈ E(K'))) fun e ↦ by rw [hEe]).trans
      lam' with hlamdef
  have hlab : ∀ e (h1 : e ∈ E(K)) (h2 : e ∈ E(K')), lam ⟨e, h1⟩ = lam' ⟨e, h2⟩ :=
    fun _ _ _ ↦ rfl
  have hk' : K'.IsLink h u v := hmAt.isLink_h
  set i₀ := lam' ⟨h, hk'.edge_mem⟩ with hi₀
  have hval' : (lam'.symm i₀).val = h := by rw [hi₀, Equiv.symm_apply_apply]
  have hval : (lam.symm i₀).val = h := by
    rw [show lam.symm i₀ = ⟨h, hmAt.1.edge_mem⟩ from lam.symm_apply_eq.mpr rfl]
  have hkK : K.IsLink (lam.symm i₀).val u v := by rw [hval]; exact hmAt.1
  have hkK' : K'.IsLink (lam'.symm i₀).val u v := by rw [hval']; exact hk'
  have huv : u ≠ v := hmAt.2.1
  obtain ⟨χ, hχ⟩ : ∃ χ : (K'.contract {(lam'.symm i₀).val}).Iso
      (K.contract {(lam.symm i₀).val}), ∀ e, (χ.edgeEquiv e).val = e.val := by
    rw [hval, hval']
    obtain ⟨φ, hφ⟩ := hmAt.exists_contractIso
    refine ⟨φ.symm, fun e ↦ ?_⟩
    have := hφ (φ.symm.edgeEquiv e)
    rw [Graph.Iso.symm_edgeEquiv, Equiv.apply_symm_apply] at this
    rw [Graph.Iso.symm_edgeEquiv]
    exact this.symm
  -- a point of the wall of `h` on no other wall of `K` or `K'`
  obtain ⟨y₀, hy₀, hpos, hker⟩ := Module.Dual.exists_eq_zero_forall_pos_ker_eq i₀
    (Sum.elim (fun p : MarkedRep K n × Fin (6 * n - 3) ↦ p.1.wall lam p.2)
      (fun p : MarkedRep K' n × Fin (6 * n - 3) ↦ p.1.wall lam' p.2))
    (by rintro (p | p) <;> exact p.1.wall_ne_zero _ p.2)
  have hone : ∀ (P : MarkedRep K n) j, P.wall lam j y₀ = 0 →
      LinearMap.ker (P.wall lam j) = LinearMap.ker (LinearMap.proj i₀) := fun P j h ↦
    hker (Sum.inl (P, j)) h
  have hone' : ∀ (P : MarkedRep K' n) j, P.wall lam' j y₀ = 0 →
      LinearMap.ker (P.wall lam' j) = LinearMap.ker (LinearMap.proj i₀) := fun P j h ↦
    hker (Sum.inr (P, j)) h
  -- near `y₀` both counts are their facet sums, which agree
  have hposK : ∀ e : E(K), e.val ≠ h → 0 < y₀ (lam e) := fun e he ↦ hpos _ fun hi ↦ by
    have : e = lam.symm i₀ := (lam.eq_symm_apply).mpr hi
    exact he (this ▸ hval)
  have hN := finsum_facetClasses_eq_on hn hK hV h3 hK' hV' h3' lam lam' hkK huv hkK' huv χ hχ
    hlab hy₀ hpos hone hone' C C' (hCC' lam lam' hlab y₀ hposK)
  obtain ⟨ε, hε, hnear⟩ := markedCountOn_eq_finsum_facetClasses_on C lam hy₀ hone
  obtain ⟨ε', hε', hnear'⟩ := markedCountOn_eq_finsum_facetClasses_on C' lam' hy₀ hone'
  obtain ⟨ŷ, hŷ, hgen, hgen'⟩ :=
    exists_isGeneral_isGeneral_mem_ball lam lam' hpos hy₀.ge (lt_min hε hε')
  have hŷε : ŷ ∈ ball y₀ ε := ball_subset_ball (min_le_left _ _) hŷ
  have hŷε' : ŷ ∈ ball y₀ ε' := ball_subset_ball (min_le_right _ _) hŷ
  -- the walk over `K'`
  have hwalk := markedCountOn_eq_of_isGeneral hn C' lam' (hC' lam') hy hgen'
  rw [hwalk, hnear' ŷ hŷε' (hgen'.1 i₀), ← hN, ← hnear ŷ hŷε (hgen.1 i₀)]
  exact hP lam ŷ hgen

/-- **The move step of Var26, Theorem 1** (marked form). If the marked count over a connected
trivalent `K` of genus `2n ≥ 4` is `C_n` at every general point, so is the count over a Whitehead
move `K'` of `K`, with any labels. The labels of `K'` label `K` (a move keeps the edges); `y₀`
vanishes exactly at the label of the moved edge `h` and lies on no other wall of `K` or `K'`;
near `y₀` the counts over `K` and `K'` are their facet sums, which agree
(`DV19.finsum_facetClasses_eq`, with `K / h ≅ K' / h` from
`Graph.IsWhiteheadMoveAt.exists_contractIso`); and the count over `K'` is the same at all general
points (4e, `DV19.markedCount_eq_of_isGeneral`, with the balance of 4d,
`DV19.FacetRep.facetClasses_balance`). -/
theorem markedCount_eq_catalan_of_isWhiteheadMove {K K' : Graph α β} [Finite V(K)]
    [Finite E(K)] (hn : 2 ≤ n) (hK : K.Connected) (h3 : ∀ x ∈ V(K), K.degree x = 3)
    (hg : K.genus = 2 * n) (hm : IsWhiteheadMove K K')
    (hP : ∀ lam y, IsGeneral K n lam y → markedCount K n lam y = catalan n)
    (lam' : E(K') ≃ Fin (6 * n - 3)) {y : Fin (6 * n - 3) → ℝ} (hy : IsGeneral K' n lam' y) :
    markedCount K' n lam' y = catalan n := by
  obtain ⟨h, a, b, u, v, hmAt⟩ := hm
  rw [← markedCountOn_univ]
  exact markedCountOn_eq_of_isWhiteheadMoveAt hn hK h3 hg hmAt Set.univ Set.univ
    (fun _ _ _ _ _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩)
    (fun _ _ _ _ _ _ _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩)
    (fun lam y h ↦ (markedCountOn_univ lam y).trans (hP lam y h)) lam' hy

end DV19
