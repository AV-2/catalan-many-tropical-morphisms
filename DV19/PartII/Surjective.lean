/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.GenericPath
public import DV19.PartII.SpacePoints
public import DV19.PartII.VeryGeneral
public import DV19.PartII.GenusTwoCount

/-!
# `Π` is surjective (Var26, Theorem 1), by the closure argument of the paper

Var26, proof of Theorem 1: "Because generic metric graphs are dense and fibers over them are
non-empty, the closed map of cone complexes `Π` is surjective onto `M_g^trop`."

Over one trivalent `H` of genus `2n`:
* the fibre over a general point is not empty, since its count is `C_n ≥ 1`
  (`DV19.exists_mem_openCone_of_isGeneral`);
* the general points are dense in the cone of `H` (`DV19.subset_closure_generalLocus`);
* the finitely many cones `{A_M z | z ≥ 0}` over `H` are closed
  (`DV19.MarkedRep.isClosed_nonnegCone`), so their union contains every `y ≥ 0`
  (`DV19.exists_nonneg_of_nonneg`), and a point of the completed cone of `H` lies in the completed
  cone of some `M` (`DV19.exists_markedRep_mem_closedCone`).

Every metric graph of genus `2n` is a point of the completed cone of a trivalent `H` (Var26, Lemmas
1.3 and 1.4), so its fibre is not empty: `DV19.spaceFibre_nonempty`.

The same cover has another proof in `DV19/Main`, by Part I's walk along segments
(`DV19.exists_isFD_mem_closedCone`); it is not used here.
-/

@[expose] public section

open Graph

open scoped Matrix Topology

namespace DV19

variable {α β : Type} {H : Graph α β} {n : ℕ}

/-- **Over a general point there is a full-dimensional morphism:** the count `C_n` is not `0`. -/
theorem exists_mem_openCone_of_isGeneral [Finite V(H)] [Finite E(H)] (hH : H.Connected)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 1 ≤ n) (hg : H.genus = 2 * n)
    (lam : E(H) ≃ Fin (6 * n - 3)) {y : E(H) → ℝ} (hy : IsGeneral H n lam (y ∘ lam.symm)) :
    ∃ P : MarkedRep H n, y ∈ P.openCone := by
  classical
  have hcount := markedCount_eq_catalan_of_one_le H hH h3 hn hg lam hy
  have hcat : (catalan n : ℝ) ≠ 0 := by
    have h1 := succ_mul_catalan_eq_centralBinom n
    have h2 := Nat.centralBinom_pos n
    have h3 : catalan n ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at h1
      omega
    exact_mod_cast h3
  obtain ⟨c, hc⟩ : ∃ c : MarkedClass H n, y ∘ lam.symm ∈ c.cone lam := by
    by_contra hno
    push Not at hno
    refine hcat (hcount ▸ ?_)
    rw [markedCount]
    exact finsum_eq_zero_of_forall_eq_zero fun c ↦ ite_eq_right (hno c)
  induction c using Quotient.inductionOn with | h P => ?_
  obtain ⟨z, hz, hzy⟩ := hc
  refine ⟨P, z ∘ (P.labelling lam).tree, fun t ↦ hz _, fun x ↦ ?_⟩
  have h1 := congrFun hzy (lam x)
  have hsrc : (P.labelling lam).source (P.marking.edgeEquiv x) = lam x := by
    simp [MarkedRep.labelling]
  rw [← hsrc, GluingDatum.Labelling.matrix_mulVec_apply] at h1
  rw [hsrc, Function.comp_apply, Equiv.symm_apply_apply] at h1
  exact h1

/-- The cone `{A_M z | z ≥ 0}` of a marked branch, read on `E(H)`, is closed: it is finitely
generated. -/
theorem MarkedRep.isClosed_nonnegCone (P : MarkedRep H n) :
    IsClosed {y : E(H) → ℝ | ∃ z : E(P.tree) → ℝ, (∀ t, 0 ≤ z t) ∧
      ∀ x, y x = ∑ t, P.datum.toDTMorphism.edgeLengthMatrix (P.marking.edgeEquiv x) t * z t} := by
  have : Finite E(H) := by
    have : Finite E(combinatorialType P.datum.graph) := inferInstance
    exact Finite.of_equiv _ P.marking.edgeEquiv.symm
  have : Fintype E(H) := Fintype.ofFinite _
  have heq : {y : E(H) → ℝ | ∃ z : E(P.tree) → ℝ, (∀ t, 0 ≤ z t) ∧
      ∀ x, y x = ∑ t, P.datum.toDTMorphism.edgeLengthMatrix (P.marking.edgeEquiv x) t * z t} =
      {y | ∃ z : E(P.tree) → ℝ, (∀ t, 0 ≤ z t) ∧
        y = ∑ t, z t • fun x ↦
          P.datum.toDTMorphism.edgeLengthMatrix (P.marking.edgeEquiv x) t} := by
    ext y
    simp only [Set.mem_ofPred_eq, funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  rw [heq]
  exact isClosed_cone _

/-- **The closure argument:** the finitely many closed cones over `H` contain the general points,
which are dense, so they cover all `y ≥ 0`. -/
theorem exists_nonneg_of_nonneg [Finite V(H)] [Finite E(H)] (hH : H.Connected)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 1 ≤ n) (hg : H.genus = 2 * n) {y : E(H) → ℝ}
    (hy : ∀ x, 0 ≤ y x) :
    ∃ (P : MarkedRep H n) (z : E(P.tree) → ℝ), (∀ t, 0 ≤ z t) ∧
      ∀ x, y x = ∑ t, P.datum.toDTMorphism.edgeLengthMatrix (P.marking.edgeEquiv x) t * z t := by
  classical
  have : Fintype V(H) := Fintype.ofFinite _
  have : Fintype E(H) := Fintype.ofFinite _
  have hE : Nat.card E(H) = 6 * n - 3 := by
    have hs := H.sum_degree_eq_two_mul_card_edgeSet'
    rw [Finset.sum_congr rfl (g := fun _ ↦ 3) fun v _ ↦ h3 _ v.property] at hs
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card] at hs
    have hg' := H.genus_def
    rw [hg, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hg'
    omega
  let lam : E(H) ≃ Fin (6 * n - 3) := Finite.equivFinOfCardEq hE
  set C : Set (E(H) → ℝ) := ⋃ P : MarkedRep H n, {y | ∃ z : E(P.tree) → ℝ, (∀ t, 0 ≤ z t) ∧
    ∀ x, y x = ∑ t, P.datum.toDTMorphism.edgeLengthMatrix (P.marking.edgeEquiv x) t * z t}
    with hC
  have hCclosed : IsClosed C := isClosed_iUnion_of_finite fun P ↦ P.isClosed_nonnegCone
  have hgen : generalLocus H n lam ⊆ C := by
    intro w hw
    obtain ⟨P, z, hz, hzw⟩ := exists_mem_openCone_of_isGeneral hH h3 hn hg lam hw.2.1
    exact Set.mem_iUnion.mpr ⟨P, z, fun t ↦ (hz t).le, hzw⟩
  have hpos : {w : E(H) → ℝ | ∀ e, 0 < w e} ⊆ C :=
    (subset_closure_generalLocus H hn hg lam).trans (closure_minimal hgen hCclosed)
  have hyC : y ∈ C := by
    have hlim : Filter.Tendsto (fun s : ℝ ↦ fun x ↦ y x + s) (𝓝[>] 0) (𝓝 y) := by
      refine tendsto_pi_nhds.mpr fun x ↦ ?_
      have : Filter.Tendsto (fun s : ℝ ↦ y x + s) (𝓝 0) (𝓝 (y x + 0)) :=
        tendsto_const_nhds.add Filter.tendsto_id
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hCclosed.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ hpos ?_)
    exact fun e ↦ add_pos_of_nonneg_of_pos (hy e) hs
  obtain ⟨P, z, hz, hzy⟩ := Set.mem_iUnion.mp hyC
  exact ⟨P, z, hz, hzy⟩

/-- **The completed cones over a trivalent `H` cover the completed cone of `H`.** -/
theorem exists_markedRep_mem_closedCone [Finite V(H)] [Finite E(H)] (hH : H.Connected)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hn : 1 ≤ n) (hg : H.genus = 2 * n) {y : E(H) → ℝ}
    (hy : y ∈ closedCone H) :
    ∃ P : MarkedRep H n,
      (fun h ↦ y (P.marking.edgeEquiv.symm h)) ∈ P.datum.toDTMorphism.closedCone := by
  classical
  obtain ⟨P, z, hz, hzy⟩ := exists_nonneg_of_nonneg hH h3 hn hg hy.1
  refine ⟨P, z, hz, ?_⟩
  have hsum : (fun h ↦ y (P.marking.edgeEquiv.symm h)) =
      P.datum.toDTMorphism.edgeLengthMatrix.mulVec z := by
    funext h
    obtain ⟨x, rfl⟩ := P.marking.edgeEquiv.surjective h
    rw [Equiv.symm_apply_apply, hzy x]
    rfl
  have hy' := (closedCone_iso P.marking hy).2
  rw [hsum] at hy'
  exact ⟨genus_contract_eq_of_genus_contract_combinatorialType P.datum.connected_graph
    P.isFD.two_le_genus (fun c hc ↦ P.datum.toDTMorphism.mem_zeroEdges_mulVec_iff hz hc) hy',
    hsum⟩

/-- **Var26, Theorem 1: `Π` is surjective.** Over every connected metric graph `Γ` of genus `2n`, of
any combinatorial type, there is a point of the space `TM(n + 1, 2n)`. -/
theorem spaceFibre_nonempty (hn : 1 ≤ n) (Γ : Realization) (hΓ : Γ.graph.Connected)
    (hg : Γ.genus = 2 * n) : (spaceFibre Γ n).Nonempty := by
  obtain ⟨α, β, H, hV, hE, ℓ, hℓ, hH, h3, hgH, hΓH⟩ :=
    Γ.exists_trivalent_tropEquiv hΓ (by omega)
  have : Finite V(H) := hV.to_subtype
  have : Finite E(H) := hE.to_subtype
  obtain ⟨P, hP⟩ := exists_markedRep_mem_closedCone hH h3 hn (hgH.trans hg) hℓ
  have hℓ' := closedCone_iso P.marking hℓ
  have : Finite V(P.tree) := P.datum.finite_vertexSet.to_subtype
  obtain ⟨p, τ, hτ, hs, hsrc⟩ := P.isFD.spaceFibre_nonempty_of_mem_closedCone hP hℓ'
  have hiso : (Realization.ofClosedCone H hV hE hℓ).TropEquiv
      (Realization.ofClosedCone (combinatorialType P.datum.graph) (Set.toFinite _)
        (Set.toFinite _) hℓ') :=
    Relation.EqvGen.rel _ _ (.isometry (.iso (isLengthIso_ofClosedCone P.marking _ _ _ _ hℓ)))
  exact ⟨p, τ, hτ, hs, hsrc.trans _ _ _
    ((Relation.EqvGen.symm _ _ hiso).trans _ _ _ (Relation.EqvGen.symm _ _ hΓH))⟩

end DV19
