/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.PathFibre
import DV19.PartII.SpaceCells
import DV19.PartII.MarkedMove
import DV19.PartII.MarkedOn
import DV19.PartII.GenusTwoCount
import DV19.ForMathlib.Graph.Blowup
import DV19.ForMathlib.Graph.ContractSingleton
import DV19.ForMathlib.Graph.IsoDegree
import DV19.Morphism.WholeCone

/-!
# The count along a path through one wall (Var26, Prop. 4.9)

Var26, Prop. 4.9 (wall crossing). Let `ω` be a path of metric graphs that avoids `Π(𝕃₂ 𝔽𝔻_g)` and
meets `Π(𝕃₁ 𝔽𝔻_g)` in a single point `H₀`. If both ends have general edge lengths, their fibres have
the same number of points, counted with `|Mult|`.

The topology of `M_g^trop` is not defined here; the path is given in the cones of trivalent graphs.
The two theorems are the two cases of the paper's proof:

* `DV19.sum_fibreAbsMult_eq_of_path_of_wall`: `H₀` is trivalent, and `ω` stays in the open cone of
  one graph `H`. (`DV19.sum_fibreAbsMult_eq_of_path_of_wall_at` is the case of one wall time.)
* `DV19.sum_fibreAbsMult_eq_of_path_of_contract`: `H₀` has a 4-valent vertex. The path runs in the
  cone of `H` to its face `H₀ = H / h` and from there, as a face `H' / h'`, into the cone of `H'`.

`DV19.limitLocus H n k` is the part of `Π(𝕃_k 𝔽𝔻_{2n})` in the cone of `H`. The proof is the
paper's: Prop. 4.1 on both sides of `H₀`, and at `H₀` the balancing condition, Prop. 4.8, for one
limit `φ₀` at a time (`DV19.GluingDatum.star_trivalent`, `DV19.GluingDatum.star_nontrivalent`). It
does not use Theorem 1, whose proof in the paper rests on this proposition. -/

@[expose] public section

open Graph Matrix Metric

open scoped Topology

namespace DV19

variable {α β α' β' : Type} {n : ℕ}

/-- Var26, §4.1: **the lengths `y ≥ 0` on `H` with `(H, y) ∈ Π(𝕃_k 𝔽𝔻_{2n})`**: `y = A_M z` for a
full-dimensional `M` with a marking `H ≅ H(M)` and target lengths `z ≥ 0` of which at least `k` are
`0`. For `k = 1` this is `DV19.wallLocus` (`DV19.limitLocus_one`). -/
def limitLocus (H : Graph α β) (n k : ℕ) : Set (E(H) → ℝ) :=
  {y | ∃ (P : MarkedRep H n) (z : E(P.tree) → ℝ), (∀ t, 0 ≤ z t) ∧ k ≤ {t | z t = 0}.ncard ∧
    ∀ x, y x = ∑ t, P.datum.toDTMorphism.edgeLengthMatrix (P.marking.edgeEquiv x) t * z t}

theorem limitLocus_one (H : Graph α β) (n : ℕ) : limitLocus H n 1 = wallLocus H n := by
  ext y
  refine exists_congr fun P ↦ exists_congr fun z ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact Set.ncard_pos (Set.toFinite _)

theorem limitLocus_anti (H : Graph α β) (n : ℕ) {k l : ℕ} (h : k ≤ l) :
    limitLocus H n l ⊆ limitLocus H n k :=
  fun _ ⟨P, z, h0, hl, hy⟩ ↦ ⟨P, z, h0, h.trans hl, hy⟩

/-- Sanity check, failing: a full-dimensional morphism has `6n - 3` target edges, so not more than
`6n` of its lengths are `0`. -/
example (H : Graph α β) (n : ℕ) : limitLocus H n (6 * n + 1) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro y ⟨P, z, -, hk, -⟩
  have h1 : {t | z t = 0}.ncard ≤ Nat.card E(P.tree) := Set.ncard_le_card _
  rw [Nat.card_eq_fintype_card, P.card_edgeSet_tree] at h1
  omega

/-! ### The walls through a point -/

/-- `y` is in `Π(𝕃_k 𝔽𝔻_{2n})` over `H` iff for some marked branch `y` is in the closed cone and
on at least `k` of its walls. -/
theorem mem_limitLocus_iff {H : Graph α β} (lam : E(H) ≃ Fin (6 * n - 3)) {y : E(H) → ℝ}
    {k : ℕ} : y ∈ limitLocus H n k ↔ ∃ P : MarkedRep H n,
      (∀ j, 0 ≤ P.wall lam j (y ∘ lam.symm)) ∧
        k ≤ {j | P.wall lam j (y ∘ lam.symm) = 0}.ncard := by
  refine exists_congr fun P ↦ ?_
  set L := P.labelling lam with hL
  have hdet := L.det_matrix_ne_zero P.isFD
  have hsum : ∀ (z : E(P.tree) → ℝ) (x : E(H)),
      ∑ t, P.datum.toDTMorphism.edgeLengthMatrix (P.marking.edgeEquiv x) t * z t =
        (L.matrix *ᵥ fun j ↦ z (L.tree.symm j)) (lam x) := by
    intro z x
    simp only [Matrix.mulVec, dotProduct]
    refine Fintype.sum_equiv L.tree _ _ fun t ↦ ?_
    simp [hL, MarkedRep.labelling, GluingDatum.Labelling.matrix, Matrix.reindex_apply]
  -- the lengths of the target edges are the values of the walls
  have hwall : ∀ z : E(P.tree) → ℝ,
      (∀ x, y x = ∑ t, P.datum.toDTMorphism.edgeLengthMatrix (P.marking.edgeEquiv x) t * z t) ↔
        ∀ j, P.wall lam j (y ∘ lam.symm) = z (L.tree.symm j) := by
    intro z
    constructor
    · intro h j
      have h1 : y ∘ lam.symm = L.matrix *ᵥ fun j ↦ z (L.tree.symm j) := by
        funext i
        rw [Function.comp_apply, h, hsum, Equiv.apply_symm_apply]
      rw [MarkedRep.wall_apply, ← hL, h1, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]
    · intro h x
      have h1 : (fun j ↦ z (L.tree.symm j)) = L.matrix⁻¹ *ᵥ (y ∘ lam.symm) :=
        funext fun j ↦ (h j).symm
      rw [hsum, h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit,
        Matrix.one_mulVec, Function.comp_apply, Equiv.symm_apply_apply]
  have hcard : ∀ z : E(P.tree) → ℝ, (∀ j, P.wall lam j (y ∘ lam.symm) = z (L.tree.symm j)) →
      {t | z t = 0}.ncard = {j | P.wall lam j (y ∘ lam.symm) = 0}.ncard := by
    intro z h
    have : {j | P.wall lam j (y ∘ lam.symm) = 0} = L.tree.symm ⁻¹' {t | z t = 0} := by
      ext j
      change P.wall lam j (y ∘ lam.symm) = 0 ↔ z (L.tree.symm j) = 0
      rw [h]
    rw [this, Set.ncard_preimage_of_injective_subset_range L.tree.symm.injective
      (by simp [L.tree.symm.surjective.range_eq])]
  constructor
  · rintro ⟨z, h0, hk, hy⟩
    have h := (hwall z).mp hy
    exact ⟨fun j ↦ (h j).symm ▸ h0 _, hcard z h ▸ hk⟩
  · rintro ⟨h0, hk⟩
    set z : E(P.tree) → ℝ := fun t ↦ P.wall lam (L.tree t) (y ∘ lam.symm) with hz
    have h : ∀ j, P.wall lam j (y ∘ lam.symm) = z (L.tree.symm j) := fun j ↦ by
      simp only [hz, Equiv.apply_symm_apply]
    exact ⟨z, fun t ↦ h0 _, (hcard z h).symm ▸ hk, (hwall z).mpr h⟩

/-- The wall locus is closed. -/
theorem isClosed_wallLocus {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (lam : E(H) ≃ Fin (6 * n - 3)) : IsClosed (wallLocus H n) := by
  have hc : ∀ (P : MarkedRep H n) j,
      Continuous fun y : E(H) → ℝ ↦ P.wall lam j (y ∘ lam.symm) := fun P j ↦
    (P.wall lam j).continuous_of_finiteDimensional.comp
      (continuous_pi fun i ↦ continuous_apply (lam.symm i))
  have h : wallLocus H n = ⋃ P : MarkedRep H n,
      (⋂ j, {y | 0 ≤ P.wall lam j (y ∘ lam.symm)}) ∩
        ⋃ j, {y | P.wall lam j (y ∘ lam.symm) = 0} := by
    ext y
    rw [← limitLocus_one, mem_limitLocus_iff lam]
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
    exact Set.ncard_pos (Set.toFinite _)
  rw [h]
  exact isClosed_iUnion_of_finite fun P ↦
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (hc P j)).inter
      (isClosed_iUnion_of_finite fun j ↦ isClosed_eq (hc P j) continuous_const)

/-- A point of the wall locus with positive coordinates exists only for `2 ≤ n`: at genus 2 every
marked cone is the open orthant (Var26, Ex. 3.4). -/
theorem two_le_of_mem_wallLocus {H : Graph α β} [Finite E(H)] {y : E(H) → ℝ}
    (hy : y ∈ wallLocus H n) (hpos : ∀ x, 0 < y x) : 2 ≤ n := by
  obtain ⟨P, -⟩ := id hy
  have lam : E(H) ≃ Fin (6 * n - 3) := Finite.equivFinOfCardEq (by
    rw [Nat.card_congr P.marking.edgeEquiv, ← P.isFD.card_edgeSet_eq, P.card_edgeSet_tree])
  have h1 := P.isFD.two_le_genus
  have h2 := P.isFD.2.2
  by_contra hn
  obtain rfl : n = 1 := by omega
  rw [← limitLocus_one, mem_limitLocus_iff lam] at hy
  obtain ⟨Q, -, hQ⟩ := hy
  obtain ⟨j, hj⟩ := (Set.ncard_pos (Set.toFinite _)).mp hQ
  have hc : y ∘ lam.symm ∈ (Q.labelling lam).cone := by
    rw [Q.cone_eq_of_one lam]
    exact fun i ↦ hpos _
  exact ((Q.mem_cone_iff lam _).mp hc j).ne' hj

/-! ### The count near a point of one wall -/

/-- **Var26, Prop. 4.9 at `H₀`, for a trivalent `H₀`**: near a point of `H` with positive lengths
off `Π(𝕃₂ 𝔽𝔻_g)`, the marked count is constant on the general points. The facet classes balance
limit by limit (`DV19.facetClasses_balance_of_reps`, Var26, Prop. 4.8). -/
theorem exists_mem_nhds_markedCount_eq {H : Graph α β} [Finite V(H)] [Finite E(H)] (hn : 2 ≤ n)
    (lam : E(H) ≃ Fin (6 * n - 3)) {y₀ : E(H) → ℝ} (hpos : ∀ x, 0 < y₀ x)
    (h2 : y₀ ∉ limitLocus H n 2) :
    ∃ U ∈ 𝓝 y₀, ∃ K : ℝ, ∀ y ∈ U, IsGeneral H n lam (y ∘ lam.symm) →
      markedCount H n lam (y ∘ lam.symm) = K := by
  set w₀ := y₀ ∘ lam.symm with hw₀
  have hw : ∀ i, 0 < w₀ i := fun i ↦ hpos _
  have hbal := facetClasses_balance_of_reps (lam := lam) hw hn Set.univ
    (fun c hc ↦ ?_) (fun _ _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩)
  · simp only [Set.inter_univ] at hbal
    obtain ⟨ε, hε, h⟩ := exists_ball_markedCount_eq lam hw hbal
    have hcont : Continuous fun y : E(H) → ℝ ↦ y ∘ lam.symm :=
      continuous_pi fun i ↦ continuous_apply (lam.symm i)
    exact ⟨_, hcont.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε), _,
      fun y hy hg ↦ h _ hy hg.2⟩
  · obtain ⟨hc, -⟩ := hc
    induction c using Quotient.inductionOn with
    | h P =>
      refine (FacetRep.exists_rep_of_unique_wall hw hc fun j k hj hk ↦ ?_).imp
        fun X hX ↦ by rw [hX]
      by_contra hjk
      have hge : ∀ i, 0 ≤ P.wall lam i w₀ := by
        have hcl : closure (P.labelling lam).cone ⊆ {y | ∀ i, 0 ≤ P.wall lam i y} := by
          refine closure_minimal (fun y hy i ↦ ((P.mem_cone_iff lam y).mp hy i).le) ?_
          rw [Set.ofPred_forall]
          exact isClosed_iInter fun i ↦ isClosed_le continuous_const
            (P.wall lam i).continuous_of_finiteDimensional
        exact hcl hc.1
      refine h2 ((mem_limitLocus_iff lam).mpr ⟨P, hge, ?_⟩)
      calc 2 = ({j, k} : Set _).ncard := (Set.ncard_pair hjk).symm
        _ ≤ _ := Set.ncard_le_ncard (Set.insert_subset hj (Set.singleton_subset_iff.mpr hk))

/-! ### Carrying an end of a path to the wall -/

/-- General points with distinct lengths are dense in the open orthant. -/
theorem exists_isGeneral_injective_mem {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (lam : E(H) ≃ Fin (6 * n - 3)) {U : Set (E(H) → ℝ)} (hU : IsOpen U) {y₀ : E(H) → ℝ}
    (hy₀ : y₀ ∈ U) (hpos : ∀ x, 0 < y₀ x) :
    ∃ z ∈ U, IsGeneral H n lam (z ∘ lam.symm) ∧ Function.Injective z := by
  let d : {p : Fin (6 * n - 3) × Fin (6 * n - 3) // p.1 ≠ p.2} →
      Module.Dual ℝ (Fin (6 * n - 3) → ℝ) :=
    fun p ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Fin (6 * n - 3) ↦ ℝ) p.val.1 -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin (6 * n - 3) ↦ ℝ) p.val.2
  have hne : ∀ p, d p ≠ 0 := by
    intro p h
    have h1 := LinearMap.congr_fun h (Pi.single p.val.1 1)
    simp [d, p.prop.symm] at h1
  set f : (MarkedRep H n × Fin (6 * n - 3)) ⊕ {p : Fin (6 * n - 3) × Fin (6 * n - 3) // p.1 ≠ p.2}
      → Module.Dual ℝ (Fin (6 * n - 3) → ℝ) :=
    Sum.elim (fun p ↦ p.1.wall lam p.2) d with hf
  have hf0 : ∀ i, f i ≠ 0 := by
    rintro (p | p)
    · exact p.1.wall_ne_zero lam p.2
    · exact hne p
  have hcont : Continuous fun w : Fin (6 * n - 3) → ℝ ↦ w ∘ lam :=
    continuous_pi fun x ↦ continuous_apply (lam x)
  have hy₀' : (y₀ ∘ lam.symm) ∘ lam = y₀ := by
    funext x
    simp
  obtain ⟨w, ⟨hwU, hwpos⟩, hw⟩ := (Module.Dual.dense_setOf_forall_ne_zero f hf0).inter_open_nonempty
    _ ((hU.preimage hcont).inter isOpen_setOf_forall_pos)
    ⟨y₀ ∘ lam.symm, by rw [Set.mem_preimage, hy₀']; exact hy₀, fun _ ↦ hpos _⟩
  have hzw : (w ∘ lam) ∘ lam.symm = w := by
    funext i
    simp
  refine ⟨w ∘ lam, hwU, hzw.symm ▸ ⟨hwpos, fun P j ↦ hw (.inl (P, j))⟩, fun a b hab ↦ ?_⟩
  by_contra h
  refine hw (.inr ⟨(lam a, lam b), lam.injective.ne h⟩) ?_
  simpa [hf, d, sub_eq_zero] using hab

/-- Carry the fibre along a path off the wall, from a point with trivial stabiliser to a general
point near the other end, where it is the marked count. -/
theorem exists_sum_fibre_eq_markedCount_of_path {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (lam : E(H) ≃ Fin (6 * n - 3)) {y₀ y₁ : E(H) → ℝ}
    (γ : Path y₀ y₁) (hpos : ∀ s x, 0 < γ s x) (hwall : ∀ s, γ s ∉ wallLocus H n)
    (h0 : HasTrivialStabilizer H y₀) (hc0 : y₀ ∈ closedCone H) {U : Set (E(H) → ℝ)}
    (hU : U ∈ 𝓝 y₁) :
    ∃ z ∈ U, IsGeneral H n lam (z ∘ lam.symm) ∧
      ∑ᶠ p ∈ fibre H n hc0, fibreAbsMult n p = markedCount H n lam (z ∘ lam.symm) := by
  have := Fintype.ofFinite E(H)
  have h1pos : ∀ x, 0 < y₁ x := fun x ↦ γ.target ▸ hpos 1 x
  have h1wall : y₁ ∉ wallLocus H n := γ.target ▸ hwall 1
  have hV : U ∩ (wallLocus H n)ᶜ ∩ {y | ∀ x, 0 < y x} ∈ 𝓝 y₁ := by
    refine Filter.inter_mem (Filter.inter_mem hU ((isClosed_wallLocus lam).isOpen_compl.mem_nhds
      h1wall)) ?_
    rw [Set.ofPred_forall]
    exact Filter.iInter_mem.mpr fun x ↦
      (isOpen_lt continuous_const (continuous_apply x)).mem_nhds (h1pos x)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨z, hz, hgen, hinj⟩ :=
    exists_isGeneral_injective_mem lam isOpen_ball (mem_ball_self hε) h1pos
  have hzpos : ∀ x, 0 < z x := (hball hz).2
  have hcz : z ∈ closedCone H := DTMorphism.mem_closedCone_of_pos hzpos
  -- the path to `y₁` followed by the segment to `z`, which stays in the ball
  have hsub : segment ℝ y₁ z ⊆ U ∩ (wallLocus H n)ᶜ ∩ {y | ∀ x, 0 < y x} :=
    ((convex_ball y₁ ε).segment_subset (mem_ball_self hε) hz).trans hball
  set δ : Path y₀ z := γ.trans (Path.segment y₁ z) with hδ
  have hδmem : ∀ s, δ s ∈ Set.range γ ∨ δ s ∈ segment ℝ y₁ z := by
    intro s
    have h : δ s ∈ Set.range δ := ⟨s, rfl⟩
    rw [hδ, Path.trans_range, Path.range_segment] at h
    exact h
  have hδpos : ∀ s x, 0 < δ s x := fun s x ↦ by
    rcases hδmem s with ⟨t, ht⟩ | h
    · exact ht ▸ hpos t x
    · exact (hsub h).2 x
  have hδwall : ∀ s, δ s ∉ wallLocus H n := fun s ↦ by
    rcases hδmem s with ⟨t, ht⟩ | h
    · exact ht ▸ hwall t
    · exact (hsub h).1.2
  have hst : HasTrivialStabilizer H z := fun f hf x ↦ hinj (hf x)
  have hfib : ∀ {a b : E(H) → ℝ} (ha : a ∈ closedCone H) (hb : b ∈ closedCone H), a = b →
      fibre H n ha = fibre H n hb := by
    rintro a b ha hb rfl
    rfl
  have h0' : δ 0 ∈ closedCone H := δ.source.symm ▸ hc0
  have h1' : δ 1 ∈ closedCone H := δ.target.symm ▸ hcz
  have h := (ncard_fibre_eq_of_path H h3 δ.continuous hδpos hδwall (δ.source.symm ▸ h0)
    (δ.target.symm ▸ hst) h0' h1').2.2.2
  rw [hfib h0' hc0 δ.source, hfib h1' hcz δ.target] at h
  exact ⟨z, (hsub (right_mem_segment ℝ y₁ z)).1.1, hgen,
    h.trans (sum_fibre_absMult_eq_markedCount H h3 hcz hzpos lam hinj).2⟩

/-- One end of a path that meets the wall only at `y_w`: its fibre is the value of the count near
`y_w`. -/
theorem sum_fibre_eq_of_path_to_wall {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (lam : E(H) ≃ Fin (6 * n - 3))
    {ω : unitInterval → E(H) → ℝ} (hω : Continuous ω) (hpos : ∀ s x, 0 < ω s x)
    {yw : E(H) → ℝ} (hyw : yw ∈ wallLocus H n) (hwall : ∀ s, ω s ∈ wallLocus H n → ω s = yw)
    (hex : ∃ s, ω s = yw) (hw0 : ω 0 ∉ wallLocus H n) (h0 : HasTrivialStabilizer H (ω 0))
    (hc0 : ω 0 ∈ closedCone H) {U : Set (E(H) → ℝ)} (hU : U ∈ 𝓝 yw) {K : ℝ}
    (hK : ∀ y ∈ U, IsGeneral H n lam (y ∘ lam.symm) → markedCount H n lam (y ∘ lam.symm) = K) :
    ∑ᶠ p ∈ fibre H n hc0, fibreAbsMult n p = K := by
  -- the first time `a` at which the path is at `yw`
  set S := {s | ω s = yw} with hS
  have hScl : IsClosed S := isClosed_eq hω continuous_const
  have haS : sInf S ∈ S := hScl.csInf_mem hex (OrderBot.bddBelow S)
  set a := sInf S with ha
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne unitInterval.nonneg' fun h ↦ hw0 ?_
    rw [h, show ω a = yw from haS]
    exact hyw
  have hnhds : ω ⁻¹' interior U ∈ 𝓝 a := by
    refine (isOpen_interior.preimage hω).mem_nhds ?_
    rw [Set.mem_preimage, show ω a = yw from haS]
    exact mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hnhds ⟨0, ha0⟩
  obtain ⟨s₁, hls, hsa⟩ := exists_between hl
  have hbefore : ∀ t ≤ s₁, ω t ∉ wallLocus H n := fun t ht h ↦
    (csInf_le (OrderBot.bddBelow S) (show t ∈ S from hwall t h)).not_gt (ht.trans_lt hsa)
  -- the path up to `s₁`
  let γ : Path (ω 0) (ω s₁) :=
    { toFun := fun t ↦ ω (t * s₁)
      continuous_toFun := hω.comp ((continuous_subtypeVal.mul continuous_const).subtype_mk _)
      source' := by rw [zero_mul]
      target' := by rw [one_mul] }
  obtain ⟨z, hz, hgen, h⟩ := exists_sum_fibre_eq_markedCount_of_path h3 lam γ
    (fun t x ↦ hpos _ x) (fun t ↦ hbefore _ unitInterval.mul_le_right) h0 hc0
    (isOpen_interior.mem_nhds (hsub ⟨hls, hsa.le⟩))
  exact h.trans (hK z (interior_subset hz) hgen)

/-! ### The face of an orthant, where `H₀` has a 4-valent vertex -/

/-- At a point of `C̄_H` with exactly one length `0`, the edge of length `0` is not a loop. -/
theorem not_isLoopAt_of_mem_closedCone {H : Graph α β} [Finite V(H)] [Finite E(H)]
    {y : E(H) → ℝ} (hy : y ∈ closedCone H) {h : E(H)} (hh : ∀ x, y x = 0 ↔ x = h) (v : α) :
    ¬ H.IsLoopAt h.val v := by
  intro hl
  have h0 : zeroEdges H y = {h.val} := by
    ext e
    simp only [zeroEdges, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨he, h0⟩
      exact congrArg Subtype.val ((hh _).mp h0)
    · rintro rfl
      exact ⟨h.prop, (hh _).mpr rfl⟩
  have hg := hy.2
  rw [h0] at hg
  have hlink : H.IsLink h.val v v := hl
  have heq : ∀ a b, Quot.mk (H.ContractLink {h.val}) a = Quot.mk _ b → a = b := by
    intro a b hab
    refine congrArg (Quot.lift id fun x y hxy ↦ ?_) hab
    obtain ⟨e, rfl, he⟩ := hxy
    rcases he.eq_and_eq_or_eq_and_eq hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact h1.trans h2.symm
  have hf := ncard_fiber_eq (G := H) (S := {h.val}) hg
    (Y := Quot.mk _ v) ⟨v, hlink.left_mem, rfl⟩
  have h1 : {x | x ∈ V(H) ∧ Quot.mk (H.ContractLink {h.val}) x = Quot.mk _ v} = {v} := by
    ext x
    refine ⟨fun hx ↦ heq _ _ hx.2, ?_⟩
    rintro rfl
    exact ⟨hlink.left_mem, rfl⟩
  have h2 : {e | e ∈ ({h.val} : Set β) ∧ ∃ x y, H.IsLink e x y ∧
      Quot.mk (H.ContractLink {h.val}) x = Quot.mk _ v} = {h.val} := by
    ext e
    refine ⟨fun he ↦ he.1, ?_⟩
    rintro rfl
    exact ⟨rfl, v, v, hlink, rfl⟩
  rw [h1, h2, Set.ncard_singleton, Set.ncard_singleton] at hf
  omega

/-- A graph with a point in a fibre of `Π` is connected, of genus `2n`, with `6n - 3` edges. -/
theorem connected_genus_card_of_mem_fibre {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (h3 : ∀ x ∈ V(H), H.degree x = 3) {y : E(H) → ℝ} (hy : y ∈ closedCone H)
    (hpos : ∀ x, 0 < y x) {p : Quot MorphismRealization.TropEquiv} (hp : p ∈ fibre H n hy) :
    H.Connected ∧ H.genus = 2 * n ∧ 1 ≤ n ∧ Nat.card E(H) = 6 * n - 3 := by
  obtain ⟨P, -⟩ := MarkedRep.exists_realizes_of_mem_fibre h3 hy hpos hp
  have hg := P.isFD.two_le_genus
  have hgn := P.isFD.2.2
  refine ⟨(P.marking.connected_iff).mp
    (connected_combinatorialType P.datum.connected_graph hg), ?_, by omega, ?_⟩
  · rw [← P.marking.genus_eq, genus_combinatorialType P.datum.connected_graph (by omega), hgn]
  · rw [Nat.card_congr P.marking.edgeEquiv, ← P.isFD.card_edgeSet_eq, P.card_edgeSet_tree]

/-- Two graphs with a common contraction of one non-loop edge each: connectedness, genus and the
number of edges pass from one to the other. -/
theorem connected_genus_card_of_contract {H : Graph α β} {H' : Graph α' β'}
    [Finite V(H)] [Finite E(H)]
    [Finite V(H')] [Finite E(H')] {h : E(H)} {h' : E(H')} (hl : ∀ v, ¬ H.IsLoopAt h.val v)
    (hl' : ∀ v, ¬ H'.IsLoopAt h'.val v) (f : (H.contract {h.val}).Iso (H'.contract {h'.val}))
    (hc : H.Connected) :
    H'.Connected ∧ H'.genus = H.genus ∧ Nat.card E(H') = Nat.card E(H) := by
  refine ⟨Connected.of_contract (f.connected_iff.mpr hc.contract), ?_, ?_⟩
  · rw [← genus_contract_singleton hl', ← genus_contract_singleton hl, f.genus_eq]
  · have h1 : ∀ {γ δ : Type} (G : Graph γ δ) [Finite E(G)] (e : E(G)),
        Nat.card E(G.contract {e.val}) + 1 = Nat.card E(G) := by
      intro γ δ G _ e
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, edgeSet_contract]
      exact Set.ncard_sdiff_singleton_add_one e.prop (Set.toFinite _)
    rw [← h1 H' h', ← h1 H h, Nat.card_congr f.edgeEquiv]

/-- The identification of the edges of two graphs with a common contraction of one edge each, the
contracted edges matched. -/
theorem exists_edgeEquiv_of_contract {H : Graph α β} {H' : Graph α' β'} (h : E(H)) (h' : E(H'))
    (f : (H.contract {h.val}).Iso (H'.contract {h'.val})) :
    ∃ σ : E(H) ≃ E(H'), σ h = h' ∧
      ∀ x : E(H.contract {h.val}), σ (ofContractEdge x) = ofContractEdge (f.edgeEquiv x) := by
  classical
  have e1 : ∀ {γ δ : Type} (G : Graph γ δ) (e : E(G)),
      ∃ k : E(G.contract {e.val}) ≃ {x : E(G) // x ≠ e}, ∀ x, (k x).val = ofContractEdge x := by
    intro γ δ G e
    exact ⟨⟨fun x ↦ ⟨ofContractEdge x, fun hx ↦ x.prop.2 (congrArg Subtype.val hx)⟩,
      fun x ↦ ⟨x.val.val, x.val.prop, fun hx ↦ x.prop (Subtype.ext hx)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩
  obtain ⟨k, hk⟩ := e1 H h
  obtain ⟨k', hk'⟩ := e1 H' h'
  refine ⟨(Equiv.optionSubtypeNe h).symm.trans
    ((Equiv.optionCongr (k.symm.trans (f.edgeEquiv.trans k'))).trans (Equiv.optionSubtypeNe h')),
    ?_, fun x ↦ ?_⟩
  · simp
  · have hx : (Equiv.optionSubtypeNe h).symm (ofContractEdge x) = some (k x) := by
      rw [Equiv.symm_apply_eq, Equiv.optionSubtypeNe_apply, Option.casesOn'_some, hk]
    simp only [Equiv.trans_apply, hx, Equiv.optionCongr_apply, Option.map_some,
      Equiv.symm_apply_apply, Equiv.optionSubtypeNe_apply, Option.casesOn'_some, hk']

/-- At a facet class of a point off `Π(𝕃₂ 𝔽𝔻_g)` on the coordinate hyperplane `y_{i₀} = 0`, the
only wall through the point is that hyperplane: `y₀ = A z` with one `z_k = 0`, and the row `i₀` of
`A ≥ 0` is supported on `k`. -/
theorem ker_wall_eq_proj_of_facet {H : Graph α β} (lam : E(H) ≃ Fin (6 * n - 3))
    {y₀ : E(H) → ℝ} (h2 : y₀ ∉ limitLocus H n 2) {i₀ : Fin (6 * n - 3)}
    (hi₀ : (y₀ ∘ lam.symm) i₀ = 0) {P : MarkedRep H n}
    (hP : (⟦P⟧ : MarkedClass H n) ∈ facetClasses H n lam (y₀ ∘ lam.symm))
    (j : Fin (6 * n - 3)) (hj : P.wall lam j (y₀ ∘ lam.symm) = 0) :
    LinearMap.ker (P.wall lam j) = LinearMap.ker (LinearMap.proj i₀) := by
  set w₀ := y₀ ∘ lam.symm with hw₀
  set L := P.labelling lam with hL
  have hdet := L.det_matrix_ne_zero P.isFD
  have hge : ∀ i, 0 ≤ P.wall lam i w₀ := by
    have hcl : closure L.cone ⊆ {y | ∀ i, 0 ≤ P.wall lam i y} := by
      refine closure_minimal (fun y hy i ↦ ((P.mem_cone_iff lam y).mp hy i).le) ?_
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const
        (P.wall lam i).continuous_of_finiteDimensional
    exact hcl hP.1
  have huniq : ∀ k, P.wall lam k w₀ = 0 → k = j := by
    intro k hk
    by_contra hkj
    refine h2 ((mem_limitLocus_iff lam).mpr ⟨P, hge, ?_⟩)
    calc 2 = ({k, j} : Set _).ncard := (Set.ncard_pair hkj).symm
      _ ≤ _ := Set.ncard_le_ncard (Set.insert_subset hk (Set.singleton_subset_iff.mpr hj))
  have hnn : ∀ a b, 0 ≤ L.matrix a b := fun a b ↦ by
    simp only [GluingDatum.Labelling.matrix, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact P.datum.toDTMorphism.edgeLengthMatrix_nonneg _ _
  -- the coordinates are the matrix applied to the walls
  have hrec : ∀ (v : Fin (6 * n - 3) → ℝ) i, v i = ∑ k, L.matrix i k * P.wall lam k v := by
    intro v i
    have h1 : L.matrix *ᵥ (L.matrix⁻¹ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mulVec]
    exact (congrFun h1 i).symm
  have hrow : ∀ k, k ≠ j → L.matrix i₀ k = 0 := by
    intro k hkj
    have h0 : ∑ k, L.matrix i₀ k * P.wall lam k w₀ = 0 := (hrec w₀ i₀).symm.trans hi₀
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hnn _ _) (hge k)).mp h0
      k (Finset.mem_univ _)
    exact (mul_eq_zero.mp h1).resolve_right fun h ↦ hkj (huniq k h)
  have hval : ∀ v : Fin (6 * n - 3) → ℝ, v i₀ = L.matrix i₀ j * P.wall lam j v := by
    intro v
    rw [hrec v i₀]
    exact Finset.sum_eq_single j (fun k _ hk ↦ by rw [hrow k hk, zero_mul])
      fun h ↦ absurd (Finset.mem_univ _) h
  have hne : L.matrix i₀ j ≠ 0 := by
    intro h
    refine hdet (Matrix.det_eq_zero_of_row_eq_zero i₀ fun k ↦ ?_)
    by_cases hk : k = j
    · rw [hk, h]
    · exact hrow k hk
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.proj_apply, hval v, mul_eq_zero,
    or_iff_right hne]

/-- `Π(𝕃_k 𝔽𝔻_g)` moves along an isomorphism of graphs. -/
theorem comp_mem_limitLocus {H : Graph α β} {H' : Graph α' β'} (φ : H.Iso H') {k : ℕ}
    {y : E(H') → ℝ}
    (hy : y ∈ limitLocus H' n k) : y ∘ φ.edgeEquiv ∈ limitLocus H n k := by
  obtain ⟨P, z, h0, hk, hzy⟩ := hy
  refine ⟨{ P with marking := φ.trans P.marking }, z, h0, hk, fun x ↦ ?_⟩
  change y (φ.edgeEquiv x) = ∑ t : E(P.tree), P.datum.toDTMorphism.edgeLengthMatrix
    ((φ.trans P.marking).edgeEquiv x) t * z t
  rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply]
  exact hzy _

/-- **Var26, Prop. 4.9 at `H₀`, for an `H₀` with a 4-valent vertex**: near a point of the face
`y_h = 0` of `H` with the other lengths positive, off `Π(𝕃₂ 𝔽𝔻_g)`, the marked count over `H` and
that over `H'` (at the point of the face `y_{h'} = 0` that is the same metric graph) take one and
the same value on the general points. -/
theorem exists_mem_nhds_markedCount_eq_of_contract {H : Graph α β} {H' : Graph α' β'}
    [Finite V(H)] [Finite E(H)] [Finite V(H')] [Finite E(H')] (hn : 2 ≤ n)
    (hHc : H.Connected) (hg : H.genus = 2 * n) (h3 : ∀ x ∈ V(H), H.degree x = 3)
    (hH'c : H'.Connected) (hg' : H'.genus = 2 * n) (h3' : ∀ x ∈ V(H'), H'.degree x = 3)
    {h : E(H)} {h' : E(H')} (hl : ∀ v, ¬ H.IsLoopAt h.val v) (hl' : ∀ v, ¬ H'.IsLoopAt h'.val v)
    (f : (H.contract {h.val}).Iso (H'.contract {h'.val})) {σ : E(H) ≃ E(H')} (hσh : σ h = h')
    (hσ : ∀ x : E(H.contract {h.val}), σ (ofContractEdge x) = ofContractEdge (f.edgeEquiv x))
    (lam : E(H) ≃ Fin (6 * n - 3)) {y₀ : E(H) → ℝ} {y₀' : E(H') → ℝ}
    (hy : y₀' ∘ σ = y₀) (hh : y₀ h = 0) (hpos : ∀ x, x ≠ h → 0 < y₀ x)
    (h2 : y₀ ∉ limitLocus H n 2) (h2' : y₀' ∉ limitLocus H' n 2) :
    ∃ K : ℝ, (∃ U ∈ 𝓝 y₀, ∀ y ∈ U, IsGeneral H n lam (y ∘ lam.symm) →
        markedCount H n lam (y ∘ lam.symm) = K) ∧
      ∃ U ∈ 𝓝 y₀', ∀ y ∈ U, IsGeneral H' n (σ.symm.trans lam) (y ∘ (σ.symm.trans lam).symm) →
        markedCount H' n (σ.symm.trans lam) (y ∘ (σ.symm.trans lam).symm) = K := by
  classical
  set lam' := σ.symm.trans lam with hlam'
  set i₀ := lam h with hi₀
  set w₀ := y₀ ∘ lam.symm with hw₀def
  have hlam'h : lam'.symm i₀ = h' := by
    simp [hlam', hi₀, hσh]
  have hw' : y₀' ∘ lam'.symm = w₀ := by
    funext i
    rw [hw₀def, ← hy]
    rfl
  have hw0 : w₀ i₀ = 0 := by simp [hw₀def, hi₀, hh]
  have hwpos : ∀ i, i ≠ i₀ → 0 < w₀ i := fun i hi ↦
    hpos _ fun hc ↦ hi (by rw [hi₀, ← hc, Equiv.apply_symm_apply])
  -- `H'`, on the edge names of `H`
  have hE : E(H).ncard = E(H').ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr σ]
  have hV : V(H').ncard = V(H).ncard := by
    have e := hg.trans hg'.symm
    rw [genus_def, genus_def] at e
    omega
  obtain ⟨eV⟩ : Nonempty (V(H') ≃ V(H)) :=
    Finite.card_eq.mp (by rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hV])
  obtain ⟨a₀, ha₀⟩ := hHc.nonempty
  set fV : α' → α := fun x ↦ if hx : x ∈ V(H') then (eV ⟨x, hx⟩).val else a₀ with hfV
  set fE : β' → β := fun e ↦ if he : e ∈ E(H') then (σ.symm ⟨e, he⟩).val else h.val with hfE
  have hfVi : Set.InjOn fV V(H') := fun x hx y hy' e ↦ by
    simp only [hfV, hx, hy', ↓reduceDIte] at e
    exact congrArg Subtype.val (eV.injective (Subtype.ext e))
  have hfEi : Set.InjOn fE E(H') := fun x hx y hy' e ↦ by
    simp only [hfE, hx, hy', ↓reduceDIte] at e
    exact congrArg Subtype.val (σ.symm.injective (Subtype.ext e))
  set K := H'.relabel fV fE with hK
  let φ : H'.Iso K := Graph.Iso.relabel hfVi hfEi
  have : Finite V(K) := Finite.of_equiv _ φ.vertexEquiv
  have : Finite E(K) := Finite.of_equiv _ φ.edgeEquiv
  have hφval : ∀ e : E(H'), (φ.edgeEquiv e).val = (σ.symm e).val := fun e ↦ by
    have h1 : (φ.edgeEquiv e).val = fE e.val := Graph.Iso.relabel_edgeEquiv hfVi hfEi e
    rw [h1]
    simp [hfE, e.prop]
  have hφσ : ∀ (e : β) (h1 : e ∈ E(H)) (h2 : e ∈ E(K)),
      φ.edgeEquiv.symm ⟨e, h2⟩ = σ ⟨e, h1⟩ := by
    intro e h1 h2
    rw [Equiv.symm_apply_eq]
    refine Subtype.ext ?_
    rw [hφval, Equiv.symm_apply_apply]
  set lamK : E(K) ≃ Fin (6 * n - 3) := φ.edgeEquiv.symm.trans lam' with hlamK
  have hKc : K.Connected := φ.connected_iff.mpr hH'c
  have h3K : ∀ x ∈ V(K), K.degree x = 3 := by
    intro x hx
    obtain ⟨v, hv⟩ := φ.vertexEquiv.surjective ⟨x, hx⟩
    have e := φ.degree_vertexEquiv v
    rw [hv] at e
    exact e.trans (h3' _ v.prop)
  have hcard : ∀ (G : Graph α β), G.genus = 2 * n → E(G).ncard = 6 * n - 3 →
      3 < V(G).encard := by
    intro G hG hGE
    rw [genus_def, hGE] at hG
    have h4 : 3 < V(G).ncard := by omega
    exact lt_of_lt_of_le (by exact_mod_cast h4) (Set.ncard_le_encard _)
  have hEH : E(H).ncard = 6 * n - 3 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr lam, Nat.card_fin]
  have hEK : E(K).ncard = 6 * n - 3 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr lamK, Nat.card_fin]
  have hgK : K.genus = 2 * n := φ.genus_eq.trans hg'
  have hlamKi : lamK.symm i₀ = φ.edgeEquiv h' := by
    simp [hlamK, ← hlam'h]
  have hkK : (lamK.symm i₀).val = h.val := by
    rw [hlamKi, hφval, ← hσh, Equiv.symm_apply_apply]
  have hkH : (lam.symm i₀).val = h.val := by rw [hi₀, Equiv.symm_apply_apply]
  -- the edge `h` of `H` and of `K`
  obtain ⟨u, v, huv⟩ := H.exists_isLink_of_mem_edgeSet h.prop
  have huvne : u ≠ v := fun e ↦ hl u (by subst e; exact huv)
  have hk : H.IsLink (lam.symm i₀).val u v := by rw [hkH]; exact huv
  obtain ⟨u₂, v₂, huv₂⟩ := H'.exists_isLink_of_mem_edgeSet h'.prop
  have huv₂ne : u₂ ≠ v₂ := fun e ↦ hl' u₂ (by subst e; exact huv₂)
  have hk' : K.IsLink (lamK.symm i₀).val (φ.vertexEquiv ⟨u₂, huv₂.left_mem⟩).val
      (φ.vertexEquiv ⟨v₂, huv₂.right_mem⟩).val := by
    rw [hlamKi]
    exact (φ.map_isLink_iff h' ⟨u₂, huv₂.left_mem⟩ ⟨v₂, huv₂.right_mem⟩).mpr huv₂
  have huvK : (φ.vertexEquiv ⟨u₂, huv₂.left_mem⟩).val ≠
      (φ.vertexEquiv ⟨v₂, huv₂.right_mem⟩).val := fun e ↦
    huv₂ne (congrArg Subtype.val (φ.vertexEquiv.injective (Subtype.ext e)))
  -- `K / h ≅ H' / h' ≅ H / h`, the identity on the edges
  have hS : ∀ e : E(K), e.val ∈ ({(lamK.symm i₀).val} : Set β) ↔
      (φ.symm.edgeEquiv e).val ∈ ({h'.val} : Set β') := by
    intro e
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff, ← Subtype.ext_iff, ← Subtype.ext_iff,
      hlamKi, Graph.Iso.symm_edgeEquiv, Equiv.symm_apply_eq]
  set χ : (K.contract {(lamK.symm i₀).val}).Iso (H.contract {(lam.symm i₀).val}) :=
    hkH ▸ (φ.symm.contract hS).trans f.symm with hχdef
  have hχ0 : ∀ e : E(K.contract {(lamK.symm i₀).val}),
      (((φ.symm.contract hS).trans f.symm).edgeEquiv e).val = e.val := by
    intro e
    set x := ((φ.symm.contract hS).trans f.symm).edgeEquiv e with hx
    have h1 : f.edgeEquiv x = (φ.symm.contract hS).edgeEquiv e := by
      rw [hx, Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, Graph.Iso.symm_edgeEquiv,
        Equiv.apply_symm_apply]
    have h2 : σ (ofContractEdge x) = φ.edgeEquiv.symm (ofContractEdge e) := by
      rw [hσ, h1]
      refine Subtype.ext ?_
      change (φ.symm.edgeEquiv (ofContractEdge e)).val = _
      rw [Graph.Iso.symm_edgeEquiv]
    have h4 := congrArg (fun z ↦ (φ.edgeEquiv z).val) h2
    simp only [Equiv.apply_symm_apply, hφval, Equiv.symm_apply_apply] at h4
    exact h4
  have hχ : ∀ e, (χ.edgeEquiv e).val = e.val := by
    have key : ∀ (k : β) (hk : h.val = k)
        (e : E(K.contract {(lamK.symm i₀).val})),
        (((hk ▸ (φ.symm.contract hS).trans f.symm :
          (K.contract {(lamK.symm i₀).val}).Iso (H.contract {k})).edgeEquiv e)).val = e.val := by
      rintro k rfl e
      exact hχ0 e
    exact key _ hkH.symm
  have hlab : ∀ e (h1 : e ∈ E(H)) (h2 : e ∈ E(K)), lam ⟨e, h1⟩ = lamK ⟨e, h2⟩ := by
    intro e h1 h2
    rw [hlamK, Equiv.trans_apply, hφσ e h1 h2, hlam', Equiv.trans_apply, Equiv.symm_apply_apply]
  -- off `Π(𝕃₂ 𝔽𝔻_g)` over `K` too
  have h2K : w₀ ∘ lamK ∉ limitLocus K n 2 := fun hc ↦ h2' <| by
    have h1 := comp_mem_limitLocus φ hc
    have h4 : (w₀ ∘ lamK) ∘ φ.edgeEquiv = y₀' := by
      funext x
      rw [← hw']
      simp [hlamK]
    rwa [h4] at h1
  have hwK : (w₀ ∘ lamK) ∘ lamK.symm = w₀ := by
    funext i
    simp
  have hwH : (w₀ ∘ lam) = y₀ := by
    funext x
    simp [hw₀def]
  -- the walls through `w₀` at the facet classes
  have honeH : ∀ P : MarkedRep H n, (⟦P⟧ : MarkedClass H n) ∈ facetClasses H n lam w₀ →
      ∀ j, P.wall lam j w₀ = 0 → LinearMap.ker (P.wall lam j) =
        LinearMap.ker (LinearMap.proj i₀) := fun P hP j hj ↦
    ker_wall_eq_proj_of_facet lam h2 hw0 hP j hj
  have honeK : ∀ P : MarkedRep K n, (⟦P⟧ : MarkedClass K n) ∈ facetClasses K n lamK w₀ →
      ∀ j, P.wall lamK j w₀ = 0 → LinearMap.ker (P.wall lamK j) =
        LinearMap.ker (LinearMap.proj i₀) := by
    intro P hP j hj
    have := ker_wall_eq_proj_of_facet lamK h2K (i₀ := i₀) (by rw [hwK]; exact hw0)
      (P := P) (by rwa [hwK]) j (by rwa [hwK])
    exact this
  have huniq : ∀ {G : Graph α β} (lamG : E(G) ≃ Fin (6 * n - 3)) (P : MarkedRep G n),
      (∀ j, P.wall lamG j w₀ = 0 → LinearMap.ker (P.wall lamG j) =
        LinearMap.ker (LinearMap.proj i₀)) →
      ∀ j k, P.wall lamG j w₀ = 0 → P.wall lamG k w₀ = 0 → j = k := by
    intro G lamG P hone j k hj hk
    by_contra hjk
    exact P.ker_wall_ne lamG hjk ((hone j hj).trans (hone k hk).symm)
  -- the two facet sums agree
  have hsum : ∑ᶠ c ∈ facetClasses H n lam w₀, c.absMult lam =
      ∑ᶠ c ∈ facetClasses K n lamK w₀, c.absMult lamK := by
    have hloopH : ∀ x, ¬ H.IsLink (lam.symm i₀).val x x := fun x ↦ by rw [hkH]; exact hl x
    have hloopK : ∀ x, ¬ K.IsLink (lamK.symm i₀).val x x := fun x hx ↦ by
      rcases hx.eq_and_eq_or_eq_and_eq hk' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact huvK (e1.symm.trans e2)
      · exact huvK (e1.symm.trans e2).symm
    have h := finsum_facetClasses_eq_of_reps hn hHc (hcard H hg hEH) h3 hKc (hcard K hgK hEK)
      h3K lam lamK hk huvne hk' huvK χ hχ hlab hw0 hwpos Set.univ Set.univ
      (fun _ _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩) (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · simpa only [Set.inter_univ] using h
    · obtain ⟨ha, -⟩ := ha
      induction a using Quotient.inductionOn with
      | h P =>
        obtain ⟨X, hX⟩ := NFacetRep.exists_rep_of_unique_wall hw0 hwpos hloopH ha
          (huniq lam P (honeH P ha))
        exact ⟨X, by rw [hX]⟩
    · obtain ⟨hb, -⟩ := hb
      induction b using Quotient.inductionOn with
      | h P =>
        obtain ⟨Y, hY⟩ := NFacetRep.exists_rep_of_unique_wall hw0 hwpos hloopK hb
          (huniq lamK P (honeK P hb))
        exact ⟨Y, by rw [hY]⟩
  -- the counts near the face
  obtain ⟨ε, hε, hnear⟩ := markedCountOn_eq_finsum_facetClasses_of_facet Set.univ lam hw0 honeH
  obtain ⟨ε', hε', hnear'⟩ :=
    markedCountOn_eq_finsum_facetClasses_of_facet Set.univ lamK hw0 honeK
  simp only [markedCountOn_univ, Set.inter_univ] at hnear hnear'
  refine ⟨∑ᶠ c ∈ facetClasses H n lam w₀, c.absMult lam, ?_, ?_⟩
  · have hcont : Continuous fun y : E(H) → ℝ ↦ y ∘ lam.symm :=
      continuous_pi fun i ↦ continuous_apply (lam.symm i)
    exact ⟨_, hcont.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε), fun y hyU hgen ↦
      hnear _ hyU (hgen.1 _)⟩
  · have hcont : Continuous fun y : E(H') → ℝ ↦ y ∘ lam'.symm :=
      continuous_pi fun i ↦ continuous_apply (lam'.symm i)
    refine ⟨_, hcont.continuousAt.preimage_mem_nhds (by rw [hw']; exact ball_mem_nhds _ hε'),
      fun y hyU hgen ↦ ?_⟩
    have hiso : markedCount K n lamK (y ∘ lam'.symm) = markedCount H' n lam' (y ∘ lam'.symm) := by
      have e := markedCountOn_iso (n := n) φ Set.univ lamK (y ∘ lam'.symm)
      have h4 : φ.edgeEquiv.trans lamK = lam' := by
        ext x
        simp [hlamK]
      rwa [Set.preimage_univ, markedCountOn_univ, markedCountOn_univ, h4] at e
    rw [← hiso, hsum]
    exact hnear' _ hyU (hgen.1 _)

/-- The end of a path that runs off the wall into a face: its fibre is the value of the count near
the point of the face. -/
theorem sum_fibre_eq_of_path_to_face {H : Graph α β} [Finite V(H)] [Finite E(H)]
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (lam : E(H) ≃ Fin (6 * n - 3))
    {ω : unitInterval → E(H) → ℝ} (hω : Continuous ω) (hpos : ∀ s, s ≠ 1 → ∀ x, 0 < ω s x)
    (hwall : ∀ s, s ≠ 1 → ω s ∉ wallLocus H n) (h0 : HasTrivialStabilizer H (ω 0))
    (hc0 : ω 0 ∈ closedCone H) {U : Set (E(H) → ℝ)} (hU : U ∈ 𝓝 (ω 1)) {K : ℝ}
    (hK : ∀ y ∈ U, IsGeneral H n lam (y ∘ lam.symm) → markedCount H n lam (y ∘ lam.symm) = K) :
    ∑ᶠ p ∈ fibre H n hc0, fibreAbsMult n p = K := by
  have hnhds : ω ⁻¹' interior U ∈ 𝓝 (1 : unitInterval) :=
    (isOpen_interior.preimage hω).mem_nhds (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hnhds ⟨0, zero_lt_one⟩
  obtain ⟨s₁, hls, hs1⟩ := exists_between hl
  have hne : ∀ t ≤ s₁, t ≠ 1 := fun t ht ↦ (ht.trans_lt hs1).ne
  let γ : Path (ω 0) (ω s₁) :=
    { toFun := fun t ↦ ω (t * s₁)
      continuous_toFun := hω.comp ((continuous_subtypeVal.mul continuous_const).subtype_mk _)
      source' := by rw [zero_mul]
      target' := by rw [one_mul] }
  obtain ⟨z, hz, hgen, h⟩ := exists_sum_fibre_eq_markedCount_of_path h3 lam γ
    (fun t x ↦ hpos _ (hne _ unitInterval.mul_le_right) x)
    (fun t ↦ hwall _ (hne _ unitInterval.mul_le_right)) h0 hc0
    (isOpen_interior.mem_nhds (hsub ⟨hls, hs1.le⟩))
  exact h.trans (hK z (interior_subset hz) hgen)

variable (H : Graph α β) [Finite V(H)] [Finite E(H)]

/-- **Var26, Prop. 4.9, for a trivalent `H₀`.** Let `H` be trivalent and `ω` a path in the open cone
of `H` that avoids `Π(𝕃₂ 𝔽𝔻_g)` and meets `Π(𝕃₁ 𝔽𝔻_g)` only in the point `ω(s₀)`; the ends are not
this point. If the ends have general edge lengths (trivial stabiliser in `Aut H`), the fibres of `Π`
over them have the same number of points, counted with `|Mult|`. -/
theorem sum_fibreAbsMult_eq_of_path_of_wall (h3 : ∀ x ∈ V(H), H.degree x = 3)
    {ω : unitInterval → E(H) → ℝ} (hω : Continuous ω) (hpos : ∀ s x, 0 < ω s x)
    (h2 : ∀ s, ω s ∉ limitLocus H n 2) {s₀ : unitInterval}
    (hwall : ∀ s, ω s ∈ wallLocus H n → ω s = ω s₀) (hw0 : ω 0 ∉ wallLocus H n)
    (hw1 : ω 1 ∉ wallLocus H n) (h0 : HasTrivialStabilizer H (ω 0))
    (h1 : HasTrivialStabilizer H (ω 1)) (hc0 : ω 0 ∈ closedCone H) (hc1 : ω 1 ∈ closedCone H) :
    ∑ᶠ p ∈ fibre H n hc0, fibreAbsMult n p = ∑ᶠ p ∈ fibre H n hc1, fibreAbsMult n p := by
  by_cases hex : ∃ s, ω s ∈ wallLocus H n
  swap
  · exact (ncard_fibre_eq_of_path H h3 hω hpos (fun s hs ↦ hex ⟨s, hs⟩) h0 h1 hc0 hc1).2.2.2
  obtain ⟨s, hs⟩ := hex
  -- `H₀ = (H, yw)`
  set yw := ω s₀ with hyw
  have hsw : ω s = yw := hwall s hs
  have hmem : yw ∈ wallLocus H n := hsw ▸ hs
  obtain ⟨P, -⟩ := id hmem
  have lam : E(H) ≃ Fin (6 * n - 3) := Finite.equivFinOfCardEq (by
    rw [Nat.card_congr P.marking.edgeEquiv, ← P.isFD.card_edgeSet_eq, P.card_edgeSet_tree])
  obtain ⟨U, hU, K, hK⟩ := exists_mem_nhds_markedCount_eq
    (two_le_of_mem_wallLocus hmem (hpos s₀)) lam (hpos s₀) (h2 s₀)
  have e0 := sum_fibre_eq_of_path_to_wall h3 lam hω hpos hmem hwall ⟨s, hsw⟩ hw0 h0 hc0 hU hK
  -- the other end: run the path backwards
  have hr0 : ω (unitInterval.symm 0) = ω 1 := by rw [unitInterval.symm_zero]
  have hc1' : ω (unitInterval.symm 0) ∈ closedCone H := hr0.symm ▸ hc1
  have e1 := sum_fibre_eq_of_path_to_wall h3 lam (ω := fun t ↦ ω (unitInterval.symm t))
    (hω.comp unitInterval.continuous_symm) (fun _ x ↦ hpos _ x) hmem (fun _ ↦ hwall _)
    ⟨unitInterval.symm s, by rw [unitInterval.symm_symm]; exact hsw⟩ (hr0.symm ▸ hw1)
    (hr0.symm ▸ h1) hc1' hU hK
  have hfib : fibre H n hc1' = fibre H n hc1 := by
    generalize_proofs
    congr 1
  rw [e0, ← hfib, e1]

/-- Var26, Prop. 4.9, for a trivalent `H₀`, when the path is at the wall at one time `s₀ ∈ (0, 1)`
only. -/
theorem sum_fibreAbsMult_eq_of_path_of_wall_at (h3 : ∀ x ∈ V(H), H.degree x = 3)
    {ω : unitInterval → E(H) → ℝ} (hω : Continuous ω) (hpos : ∀ s x, 0 < ω s x)
    (h2 : ∀ s, ω s ∉ limitLocus H n 2) {s₀ : unitInterval} (hs0 : 0 < s₀) (hs1 : s₀ < 1)
    (hwall : ∀ s, ω s ∈ wallLocus H n → s = s₀) (h0 : HasTrivialStabilizer H (ω 0))
    (h1 : HasTrivialStabilizer H (ω 1)) (hc0 : ω 0 ∈ closedCone H) (hc1 : ω 1 ∈ closedCone H) :
    ∑ᶠ p ∈ fibre H n hc0, fibreAbsMult n p = ∑ᶠ p ∈ fibre H n hc1, fibreAbsMult n p :=
  sum_fibreAbsMult_eq_of_path_of_wall H h3 hω hpos h2 (fun s hs ↦ by rw [hwall s hs])
    (fun h ↦ hs0.ne (hwall 0 h)) (fun h ↦ hs1.ne' (hwall 1 h)) h0 h1 hc0 hc1

/-- **Var26, Prop. 4.9, for an `H₀` with a 4-valent vertex.** Let `H` and `H'` be trivalent. The
path `ω` runs in the open cone of `H` and reaches at `s = 1` a point of the face where exactly the
edge `h` has length `0`, not a loop; `ω'` starts in the face of `H'` where exactly `h'` has length
`0`, and runs in the open cone of `H'`. The two graphs `H / h` and `H' / h'` are the same metric
graph `H₀`, by `f`. The path avoids `Π(𝕃₂ 𝔽𝔻_g)`, and off `H₀` also `Π(𝕃₁ 𝔽𝔻_g)`. If `ω(0)` and
`ω'(1)` have general edge lengths, the fibres of `Π` over them have the same number of points,
counted with `|Mult|`. `H' = H` is allowed. -/
theorem sum_fibreAbsMult_eq_of_path_of_contract (H' : Graph α' β') [Finite V(H')] [Finite E(H')]
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (h3' : ∀ x ∈ V(H'), H'.degree x = 3)
    {ω : unitInterval → E(H) → ℝ} {ω' : unitInterval → E(H') → ℝ} (hω : Continuous ω)
    (hω' : Continuous ω') (hpos : ∀ s, s ≠ 1 → ∀ x, 0 < ω s x)
    (hpos' : ∀ s, s ≠ 0 → ∀ x, 0 < ω' s x) (hwall : ∀ s, s ≠ 1 → ω s ∉ wallLocus H n)
    (hwall' : ∀ s, s ≠ 0 → ω' s ∉ wallLocus H' n) (h2 : ω 1 ∉ limitLocus H n 2)
    (h2' : ω' 0 ∉ limitLocus H' n 2) {h : E(H)} {h' : E(H')} (hh : ∀ x, ω 1 x = 0 ↔ x = h)
    (hh' : ∀ x, ω' 0 x = 0 ↔ x = h') (hloop : ω 1 ∈ closedCone H) (hloop' : ω' 0 ∈ closedCone H')
    (f : (H.contract {h.val}).Iso (H'.contract {h'.val}))
    (hf : ∀ x, ω' 0 (ofContractEdge (f.edgeEquiv x)) = ω 1 (ofContractEdge x))
    (h0 : HasTrivialStabilizer H (ω 0)) (h1 : HasTrivialStabilizer H' (ω' 1))
    (hc0 : ω 0 ∈ closedCone H) (hc1 : ω' 1 ∈ closedCone H') :
    ∑ᶠ p ∈ fibre H n hc0, fibreAbsMult n p = ∑ᶠ p ∈ fibre H' n hc1, fibreAbsMult n p := by
  have hl := not_isLoopAt_of_mem_closedCone hloop hh
  have hl' := not_isLoopAt_of_mem_closedCone hloop' hh'
  have h0pos : ∀ x, 0 < ω 0 x := hpos 0 zero_ne_one
  have h1pos : ∀ x, 0 < ω' 1 x := hpos' 1 one_ne_zero
  by_cases hne : fibre H n hc0 = ∅ ∧ fibre H' n hc1 = ∅
  · simp [hne.1, hne.2]
  -- one fibre has a point, so both graphs are connected of genus `2n` with `6n - 3` edges
  have hstruct : (H.Connected ∧ H.genus = 2 * n ∧ 1 ≤ n ∧ Nat.card E(H) = 6 * n - 3) ∧
      H'.Connected ∧ H'.genus = 2 * n := by
    rcases not_and_or.mp hne with hne | hne
    · obtain ⟨p, hp⟩ := Set.ne_empty_iff_nonempty.mp hne
      have s := connected_genus_card_of_mem_fibre h3 hc0 h0pos hp
      have s' := connected_genus_card_of_contract hl hl' f s.1
      exact ⟨s, s'.1, s'.2.1.trans s.2.1⟩
    · obtain ⟨p, hp⟩ := Set.ne_empty_iff_nonempty.mp hne
      have s' := connected_genus_card_of_mem_fibre h3' hc1 h1pos hp
      have s := connected_genus_card_of_contract hl' hl f.symm s'.1
      exact ⟨⟨s.1, s.2.1.trans s'.2.1, s'.2.2.1, s.2.2.trans s'.2.2.2⟩, s'.1, s'.2.1⟩
  obtain ⟨⟨hHc, hg, hn, hE⟩, hH'c, hg'⟩ := hstruct
  obtain ⟨σ, hσh, hσ⟩ := exists_edgeEquiv_of_contract h h' f
  have lam : E(H) ≃ Fin (6 * n - 3) := Finite.equivFinOfCardEq hE
  set lam' := σ.symm.trans lam with hlam'
  have hy : ω' 0 ∘ σ = ω 1 := by
    funext x
    by_cases hx : x = h
    · rw [Function.comp_apply, hx, hσh, (hh' h').mpr rfl, (hh h).mpr rfl]
    · have hx' : x.val ∈ E(H.contract {h.val}) := ⟨x.prop, fun e ↦ hx (Subtype.ext e)⟩
      have e1 : x = ofContractEdge (⟨x.val, hx'⟩ : E(H.contract {h.val})) := rfl
      rw [Function.comp_apply, e1, hσ]
      exact hf _
  -- the counts near `H₀`, over `H` and over `H'`, have one value
  obtain ⟨K, ⟨U, hU, hK⟩, ⟨U', hU', hK'⟩⟩ :
      ∃ K : ℝ, (∃ U ∈ 𝓝 (ω 1), ∀ y ∈ U, IsGeneral H n lam (y ∘ lam.symm) →
          markedCount H n lam (y ∘ lam.symm) = K) ∧
        ∃ U ∈ 𝓝 (ω' 0), ∀ y ∈ U, IsGeneral H' n lam' (y ∘ lam'.symm) →
          markedCount H' n lam' (y ∘ lam'.symm) = K := by
    rcases hn.eq_or_lt with rfl | hn2
    · -- genus 2: the count is `C_1` everywhere (Var26, Ex. 3.4)
      refine ⟨catalan 1, ⟨_, Filter.univ_mem, fun y _ hgen ↦ ?_⟩,
        ⟨_, Filter.univ_mem, fun y _ hgen ↦ ?_⟩⟩
      · exact markedCount_eq_catalan_one H hHc h3 (by simpa using hg) lam hgen.1
      · exact markedCount_eq_catalan_one H' hH'c h3' (by simpa using hg') lam' hgen.1
    · refine exists_mem_nhds_markedCount_eq_of_contract hn2 hHc hg h3 hH'c hg' h3' hl hl' f hσh
        hσ lam hy ((hh h).mpr rfl) (fun x hx ↦ ?_) h2 h2'
      exact lt_of_le_of_ne (hloop.1 x) fun e ↦ hx ((hh x).mp e.symm)
  have e0 := sum_fibre_eq_of_path_to_face h3 lam hω hpos hwall h0 hc0 hU hK
  -- the other path, run backwards
  have hr0 : ω' (unitInterval.symm 0) = ω' 1 := by rw [unitInterval.symm_zero]
  have hr1 : ω' (unitInterval.symm 1) = ω' 0 := by rw [unitInterval.symm_one]
  have hc1' : ω' (unitInterval.symm 0) ∈ closedCone H' := hr0.symm ▸ hc1
  have hne1 : ∀ s : unitInterval, s ≠ 1 → unitInterval.symm s ≠ 0 := fun s hs e ↦
    hs (by rw [← unitInterval.symm_symm s, e, unitInterval.symm_zero])
  have e1 := sum_fibre_eq_of_path_to_face h3' lam' (ω := fun t ↦ ω' (unitInterval.symm t))
    (hω'.comp unitInterval.continuous_symm) (fun s hs ↦ hpos' _ (hne1 s hs))
    (fun s hs ↦ hwall' _ (hne1 s hs)) (hr0.symm ▸ h1) hc1' (hr1.symm ▸ hU') hK'
  have hfib : fibre H' n hc1' = fibre H' n hc1 := by
    generalize_proofs
    congr 1
  rw [e0, ← hfib, e1]

end DV19
