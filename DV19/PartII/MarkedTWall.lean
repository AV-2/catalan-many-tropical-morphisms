/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.MarkedWalk
public import DV19.PartII.StarHalf
public import DV19.PartII.SourceVia
public import DV19.PartII.StarTrivalentW2
public import DV19.PartIII.TWallBranch

/-!
# The marked count at a wall of the first kind (Var26, Prop. 4.9)

Let `y₀` be a positive point on at most one wall of the marked count over `H` (labels `λ`). The
marked classes with `y₀` on the boundary of their cone (`DV19.facetClasses`) have `y₀` on one
facet each (D4). They fall into groups, one for each star of Var26, Theorem 4.10
(`DV19.GluingDatum.star_trivalent`), and each group carries half of its total `|Mult|` on each
side of the wall (D3, `DV19.GluingDatum.exists_sum_ite_mem_cone_eq_half`).

* `DV19.FacetRep`: a marked branch with `y₀` on the facet of its cone at the edge `t`, and a
  limit at `t`. Two of them are related (`DV19.FacetRep.Rel`) when an isomorphism of the limits
  carries the row labels (`DV19.GluingDatum.SourceVia`). This is an equivalence relation, and
  marked-equivalent branches are related (`DV19.FacetRep.rel_of_equiv`).
* Every facet class has a `FacetRep` (`DV19.FacetRep.exists_rep`, D4).
* The star of a `FacetRep` `X`, listed once per branch, is in bijection with the classes related
  to `X`, so the related classes carry half of their `|Mult|` on each side
  (`DV19.FacetRep.exists_finsum_rel_eq_half`, D7). The injectivity is the T-wall rigidity
  (`DV19.GluingDatum.IsStarList.eq_of_sameBranch`), a hypothesis of D7 discharged in D8.
* So the facet classes carry half of their `|Mult|` on each side near `y₀`
  (`DV19.FacetRep.facetClasses_balance`, D8): the hypothesis `hbal` of
  `DV19.markedCount_eq_of_isGeneral`.
-/

@[expose] public section

open Graph Metric

open scoped Matrix

namespace DV19

namespace GluingDatum

namespace Labelling

variable {α β α' β' : Type*} {T : Graph α β} {T' : Graph α' β'} {d m : ℕ} [T.Loopless]
  [T'.Loopless] {M : GluingDatum T d} {M' : GluingDatum T' d}

/-- An invertible cone has the point `y` on at most one facet: `A⁻¹ y` vanishes at `k` and is
positive elsewhere. -/
theorem eq_of_mem_face {L : M.Labelling m m} (hdet : L.matrix.det ≠ 0) {k k' : Fin m}
    {y : Fin m → ℝ} (hk : y ∈ L.face k) (hk' : y ∈ L.face k') : k = k' := by
  rw [L.mem_face_iff hdet] at hk hk'
  by_contra hne
  exact (hk.2 k' (Ne.symm hne)).ne' hk'.1

/-- An isomorphism of gluing datums that keeps the row labels carries the facet `k` to the facet
of the image of the tree edge with label `k`: the columns are permuted. -/
theorem mem_face_of_iso (ψ : M.Iso M') {L : M.Labelling m m} {L' : M'.Labelling m m}
    (hs : ∀ h, L'.source (ψ.typeEdgeEquiv h) = L.source h) {k : Fin m} {y : Fin m → ℝ}
    (hy : y ∈ L.face k) : y ∈ L'.face (colPerm ψ L L' k) := by
  obtain ⟨z, hzk, hzpos, rfl⟩ := hy
  refine ⟨z ∘ (colPerm ψ L L').symm, by simp [hzk], fun j hj ↦ hzpos _ fun h ↦ hj ?_, ?_⟩
  · rw [← h, Equiv.apply_symm_apply]
  · rw [matrix_eq_submatrix_of_iso ψ hs, Matrix.submatrix_mulVec_equiv]
    rfl

omit [T.Loopless] [T'.Loopless] in
/-- The column permutation sends the label of `e` to the label of `ψ(e)`. -/
theorem colPerm_tree (ψ : M.Iso M') (L : M.Labelling m m) (L' : M'.Labelling m m) (e : E(T)) :
    colPerm ψ L L' (L.tree e) = L'.tree (ψ.tree.edgeEquiv e) := by
  simp [colPerm]

end Labelling

variable {α₁ β₁ α₂ β₂ : Type*} {T₁ : Graph α₁ β₁} {T₂ : Graph α₂ β₂} [T₁.Loopless]
  [T₂.Loopless] {d m : ℕ} {M₁ : GluingDatum T₁ d} {M₂ : GluingDatum T₂ d} {t₁ : E(T₁)}
  {t₂ : E(T₂)} {M₁₀ : GluingDatum (T₁.contract {t₁.val}) d}
  {M₂₀ : GluingDatum (T₂.contract {t₂.val}) d}

/-- DV19, Lemma 69 at a facet point: labellings compatible at `t_k` have the same facet `k`, since
their matrices agree outside column `k`. -/
theorem CompatibleAt.mem_face {L₁ : M₁.Labelling m m} {L₂ : M₂.Labelling m m}
    (hc : CompatibleAt L₁ L₂ M₁₀ M₂₀) (hg₁ : M₁₀.graph.genus = M₁.graph.genus)
    (hg₂ : M₂₀.graph.genus = M₂.graph.genus) {y : Fin m → ℝ} (hy : y ∈ L₁.face (L₁.tree t₁)) :
    y ∈ L₂.face (L₂.tree t₂) := by
  obtain ⟨z, hzk, hzpos, rfl⟩ := hy
  rw [← hc.2.2.1]
  refine ⟨z, hzk, hzpos, funext fun i ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = L₁.tree t₁
  · rw [hj, hzk, mul_zero, mul_zero]
  · rw [hc.matrix_apply_of_ne hg₁ hg₂ i hj]

end GluingDatum

variable {α β : Type*} {H : Graph α β} {n : ℕ}

/-- Marked branches whose datums are isomorphic by a map keeping the row labels are equivalent:
the labels `λ` identify the markings. -/
theorem MarkedRep.equiv_of_iso (lam : E(H) ≃ Fin (6 * n - 3)) {P Q : MarkedRep H n}
    (χ : P.datum.Iso Q.datum)
    (hχ : ∀ h, (Q.labelling lam).source (χ.typeEdgeEquiv h) = (P.labelling lam).source h) :
    P.Equiv Q :=
  ⟨χ, fun x ↦ (Q.labelling lam).source.injective (by
    rw [hχ]
    simp [MarkedRep.labelling])⟩

variable (lam : E(H) ≃ Fin (6 * n - 3)) (y₀ : Fin (6 * n - 3) → ℝ)

/-- A marked branch with the point `y₀` on the facet of its cone at the tree edge `t`, with a
limit at `t` that keeps the genus and the edges of `H` (a wall of the first kind:
`DV19.GluingDatum.exists_isLimit_of_mem_face` at positive `y₀`). -/
structure FacetRep where
  /-- The marked branch. -/
  rep : MarkedRep H n
  /-- The tree edge of the facet. -/
  edge : E(rep.tree)
  /-- `y₀` is on the facet at `edge`. -/
  face : y₀ ∈ (rep.labelling lam).face ((rep.labelling lam).tree edge)
  /-- The limit at `edge`. -/
  limit : GluingDatum (rep.tree.contract {edge.val}) (n + 1)
  isLimit : limit.IsLimit rep.datum
  genus_eq : limit.graph.genus = rep.datum.graph.genus
  card_eq : Nat.card E(combinatorialType limit.graph) = 6 * n - 3

namespace FacetRep

variable {lam y₀}

instance (X : FacetRep lam y₀) : (X.rep.tree.contract {X.edge.val}).Loopless :=
  (X.rep.datum.isTree.contract _).loopless

/-- Sanity check, degenerate: for `n = 0` there are no facet representatives (no marked
branches at all). -/
example (lam : E(H) ≃ Fin (6 * 0 - 3)) (y₀ : Fin (6 * 0 - 3) → ℝ) (X : FacetRep lam y₀) :
    False := by
  have h1 := X.rep.isFD.two_le_genus
  have h2 := X.rep.isFD.2.2
  simp only [mul_zero, Nat.cast_zero] at h2
  omega

/-- Two facet representatives are *related* when an isomorphism of their limits carries the row
labels (`DV19.GluingDatum.SourceVia`). -/
def Rel (X Y : FacetRep lam y₀) : Prop :=
  ∃ f : X.limit.Iso Y.limit, GluingDatum.SourceVia (X.rep.labelling lam) (Y.rep.labelling lam) f

theorem Rel.refl (X : FacetRep lam y₀) : X.Rel X :=
  ⟨GluingDatum.Iso.refl _, GluingDatum.SourceVia.refl _⟩

theorem Rel.symm {X Y : FacetRep lam y₀} (h : X.Rel Y) : Y.Rel X :=
  let ⟨f, hf⟩ := h
  ⟨f.symm, hf.symm Y.isLimit⟩

theorem Rel.trans {X Y Z : FacetRep lam y₀} (h : X.Rel Y) (h' : Y.Rel Z) : X.Rel Z :=
  let ⟨f, hf⟩ := h
  let ⟨g, hg⟩ := h'
  ⟨f.trans g, hf.trans X.isLimit X.genus_eq Y.isLimit Y.genus_eq Y.rep.isFD.two_le_genus hg⟩

variable (lam y₀) in
/-- Being related is an equivalence relation. -/
instance setoid : Setoid (FacetRep lam y₀) where
  r := Rel
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

/-- Facet representatives of equivalent marked branches are related: the isomorphism of datums
sends the facet edge to the facet edge (the columns are permuted, `y₀` is on one facet only) and
induces an isomorphism of the limits that carries the row labels
(`DV19.GluingDatum.SourceVia.exists_of_iso`). -/
theorem rel_of_equiv {X Y : FacetRep lam y₀} (h : X.rep.Equiv Y.rep) : X.Rel Y := by
  obtain ⟨ψ, hψ⟩ := h
  have hs := MarkedRep.labelling_source_iso hψ lam
  have hface := GluingDatum.Labelling.mem_face_of_iso ψ hs X.face
  have ht : ψ.tree.edgeEquiv X.edge = Y.edge := by
    have := GluingDatum.Labelling.eq_of_mem_face
      ((Y.rep.labelling lam).det_matrix_ne_zero Y.rep.isFD) hface Y.face
    rw [GluingDatum.Labelling.colPerm_tree] at this
    exact (Y.rep.labelling lam).tree.injective this
  exact GluingDatum.SourceVia.exists_of_iso X.isLimit Y.isLimit ψ ht hs

/-- Sanity check: a facet representative is related to itself, and to any representative of an
equivalent marked branch. -/
example (X Y : FacetRep lam y₀) (h : X.rep.Equiv Y.rep) : X.Rel X ∧ Y.Rel X :=
  ⟨Rel.refl X, (rel_of_equiv h).symm⟩

/-- A facet representative is in a facet class: `y₀` is on the boundary of its cone. -/
theorem mem_facetClasses (X : FacetRep lam y₀) :
    (⟦X.rep⟧ : MarkedClass H n) ∈ facetClasses H n lam y₀ := by
  obtain ⟨z, hzk, hzpos, hy⟩ := X.face
  set L := X.rep.labelling lam
  set k := L.tree X.edge
  have hdet := L.det_matrix_ne_zero X.rep.isFD
  refine ⟨?_, fun hc ↦ ?_⟩
  · -- `y₀` is the limit of `A (z + s e_k)` as `s → 0⁺`
    set p : ℝ → Fin (6 * n - 3) → ℝ := fun s ↦ L.matrix *ᵥ (z + s • Pi.single k 1) with hp
    have hpc : Continuous p := continuous_const.matrix_mulVec
      (continuous_const.add (continuous_id.smul continuous_const))
    have h0 : p 0 = y₀ := by simp [hp, hy]
    have hcl := hpc.continuousWithinAt.mem_closure_image (s := Set.Ioi 0) (x := 0)
      (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
    rw [h0] at hcl
    refine closure_mono ?_ hcl
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨z + s • Pi.single k 1, fun j ↦ ?_, rfl⟩
    by_cases hj : j = k
    · rw [hj, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hzk,
        zero_add]
      exact hs
    · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, add_zero]
      exact hzpos j hj
  · have hc' : y₀ ∈ L.cone := hc
    exact ((L.mem_cone_iff hdet y₀).mp hc' k).ne' ((L.mem_face_iff hdet k y₀).mp X.face).1

/-- D4, with one facet: a facet class at a positive `y₀` has a facet representative on a marked
branch `P` of it, if `y₀` is on at most one of the walls of `P`. The walls are `≥ 0` on the
closed cone and one of them vanishes at `y₀`, because `y₀` is not in the open cone; so `y₀` is on
one facet, and the limit at its edge is `DV19.GluingDatum.exists_isLimit_of_mem_face`. -/
theorem exists_rep_of_unique_wall (hy₀ : ∀ i, 0 < y₀ i) {P : MarkedRep H n}
    (hP : (⟦P⟧ : MarkedClass H n) ∈ facetClasses H n lam y₀)
    (huniq : ∀ j k, P.wall lam j y₀ = 0 → P.wall lam k y₀ = 0 → j = k) :
    ∃ X : FacetRep lam y₀, X.rep = P := by
  set L := P.labelling lam
  have hdet := L.det_matrix_ne_zero P.isFD
  have hcl : closure L.cone ⊆ {y | ∀ j, 0 ≤ P.wall lam j y} := by
    refine closure_minimal (fun y hy j ↦ ((P.mem_cone_iff lam y).mp hy j).le) ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const
      (P.wall lam j).continuous_of_finiteDimensional
  have hge : ∀ j, 0 ≤ P.wall lam j y₀ := hcl hP.1
  have hnot : ¬ ∀ j, 0 < P.wall lam j y₀ := fun h ↦ hP.2 ((P.mem_cone_iff lam y₀).mpr h)
  push Not at hnot
  obtain ⟨k, hk⟩ := hnot
  have hk0 : P.wall lam k y₀ = 0 := le_antisymm hk (hge k)
  have hpos : ∀ j, j ≠ k → 0 < P.wall lam j y₀ := fun j hj ↦
    lt_of_le_of_ne (hge j) fun h ↦ hj (huniq j k h.symm hk0)
  have hface : y₀ ∈ L.face k := (L.mem_face_iff hdet k y₀).mpr ⟨hk0, hpos⟩
  obtain ⟨M₀, hlim, hg, hH⟩ := GluingDatum.exists_isLimit_of_mem_face L P.isFD hface hy₀
  exact ⟨⟨P, L.tree.symm k, by rwa [Equiv.apply_symm_apply], M₀, hlim, hg, hH⟩, rfl⟩

/-- D4. A facet class at a positive `y₀` on at most one wall has a facet representative on each
of its marked branches: the walls of one branch are distinct hyperplanes
(`DV19.MarkedRep.ker_wall_ne`), so `y₀` is on one facet of its cone
(`DV19.FacetRep.exists_rep_of_unique_wall`). -/
theorem exists_rep (hy₀ : ∀ i, 0 < y₀ i)
    (hone : ∀ (P Q : MarkedRep H n) j k, P.wall lam j y₀ = 0 → Q.wall lam k y₀ = 0 →
      LinearMap.ker (P.wall lam j) = LinearMap.ker (Q.wall lam k))
    {P : MarkedRep H n} (hP : (⟦P⟧ : MarkedClass H n) ∈ facetClasses H n lam y₀) :
    ∃ X : FacetRep lam y₀, X.rep = P :=
  exists_rep_of_unique_wall hy₀ hP fun j k hj hk ↦ by
    by_contra hjk
    exact P.ker_wall_ne lam hjk (hone P P j k hj hk)

/-- D7, a member of the star of `X` is a facet representative related to `X`: mark it through
the wall (`DV19.GluingDatum.exists_iso_of_compatibleAt`), put it on the standard tree types
(`DV19.GluingDatum.IsFD.exists_markedRep_equiv`), carry the facet across (Lemma 69,
`DV19.GluingDatum.CompatibleAt.mem_face`, and `DV19.GluingDatum.Labelling.mem_face_of_iso`), and
compose the identifications of the limits (`DV19.GluingDatum.SourceVia.trans`). -/
theorem exists_rel_of_compatibleMember (X : FacetRep lam y₀) (hy₀ : ∀ i, 0 < y₀ i)
    (N : GluingDatum.CompatibleMember (X.rep.labelling lam) X.limit) (f : X.limit.Iso N.limit)
    (hf : GluingDatum.CompatibleVia (X.rep.labelling lam) N.labelling f)
    (hN : N.datum.IsFD (2 * n)) :
    ∃ (Y : FacetRep lam y₀) (ψ : N.datum.Iso Y.rep.datum), X.Rel Y ∧
      ∀ h, (Y.rep.labelling lam).source (ψ.typeEdgeEquiv h) = N.labelling.source h := by
  have hgN : N.limit.graph.genus = N.datum.graph.genus := by
    obtain ⟨f', -⟩ := N.compatibleAt.2.2.2.2.2
    rw [f'.toGraphIso.genus_eq, X.genus_eq, X.rep.isFD.2.2, hN.2.2]
  -- the marking of `N`, and `N` on the standard tree types
  obtain ⟨g', hg'⟩ := GluingDatum.exists_iso_of_compatibleAt X.rep.isFD hN N.compatibleAt
    X.genus_eq X.card_eq lam X.rep.marking (fun e ↦ by simp [MarkedRep.labelling])
  obtain ⟨Q, ψ, hψ⟩ := hN.exists_markedRep_equiv g'
  have hs : ∀ h, (Q.labelling lam).source (ψ.typeEdgeEquiv h) = N.labelling.source h := by
    intro h
    obtain ⟨x, rfl⟩ := g'.edgeEquiv.surjective h
    rw [hψ x, hg' x]
    simp [MarkedRep.labelling]
  -- the facet of `Q` and its limit
  have hfQ := GluingDatum.Labelling.mem_face_of_iso ψ hs
    (N.compatibleAt.mem_face X.genus_eq hgN X.face)
  rw [GluingDatum.Labelling.colPerm_tree] at hfQ
  obtain ⟨M₀, hlim, hg, hH⟩ :=
    GluingDatum.exists_isLimit_of_mem_face (Q.labelling lam) Q.isFD hfQ hy₀
  let Y : FacetRep lam y₀ := ⟨Q, (Q.labelling lam).tree.symm
    ((Q.labelling lam).tree (ψ.tree.edgeEquiv N.edge)), by rwa [Equiv.apply_symm_apply], M₀,
    hlim, hg, hH⟩
  have ht : ψ.tree.edgeEquiv N.edge = Y.edge := by simp [Y]
  obtain ⟨ψ₀, hψ₀⟩ := GluingDatum.SourceVia.exists_of_iso N.isLimit Y.isLimit ψ ht hs
  exact ⟨Y, ψ, ⟨f.trans ψ₀, hf.sourceVia.trans X.isLimit X.genus_eq N.isLimit hgN
    hN.two_le_genus hψ₀⟩, hs⟩

open scoped Classical in
/-- D7, **a group carries half of its `|Mult|` on each side** (Var26, Prop. 4.9, marked form).
Let `N` be the star of `X` (Var26, Theorem 4.10, `DV19.GluingDatum.star_trivalent`), each branch
once, with `∑ Mult = 0`, and suppose that members of the star carrying the same labelled datum
are equal (`hinj`, the T-wall rigidity). Then the marked classes related to `X` are the classes
of the members of the star, each once: a member gives a related class
(`DV19.FacetRep.exists_rel_of_compatibleMember`); a related class gives a compatible member
(`DV19.GluingDatum.Labelling.exists_compatibleAt_via`, with its row labels by
`DV19.GluingDatum.SourceVia.source_eq`), which is a member of the star by completeness; and equal
classes give the same labelled datum
(`DV19.GluingDatum.CompatibleMember.sameBranch_of_source_iso`). So near `y₀`, off the facet, they
carry half of their `|Mult|` on each side (`DV19.GluingDatum.exists_sum_ite_mem_cone_eq_half`). -/
theorem exists_finsum_rel_eq_half (X : FacetRep lam y₀) (hy₀ : ∀ i, 0 < y₀ i) {r : ℕ}
    {N : Fin r → GluingDatum.CompatibleMember (X.rep.labelling lam) X.limit}
    {f : ∀ q, X.limit.Iso (N q).limit}
    (hs : GluingDatum.IsStarList (2 * n) (X.rep.labelling lam) X.limit N f)
    (hsum : ∑ q, (N q).labelling.signedMult = 0)
    (hinj : ∀ q q', (N q).SameBranch (N q') → q = q') :
    ∃ ε > 0, ∀ ŷ : Fin (6 * n - 3) → ℝ, (∀ i, 0 < ŷ i) →
      ŷ ∉ (X.rep.labelling lam).face ((X.rep.labelling lam).tree X.edge) → dist y₀ ŷ < ε →
      ∑ᶠ c ∈ {c : MarkedClass H n | ∃ Z : FacetRep lam y₀, ⟦Z.rep⟧ = c ∧ X.Rel Z},
          (if ŷ ∈ c.cone lam then c.absMult lam else 0) =
        (∑ᶠ c ∈ {c : MarkedClass H n | ∃ Z : FacetRep lam y₀, ⟦Z.rep⟧ = c ∧ X.Rel Z},
          c.absMult lam) / 2 := by
  obtain ⟨ε, hε, hhalf⟩ :=
    GluingDatum.exists_sum_ite_mem_cone_eq_half (X.rep.labelling lam) X.rep.isFD X.genus_eq
      X.face N hs.2.1 hsum
  have hgN : ∀ q, (N q).limit.graph.genus = (N q).datum.graph.genus := fun q ↦ by
    obtain ⟨f', -⟩ := (N q).compatibleAt.2.2.2.2.2
    rw [f'.toGraphIso.genus_eq, X.genus_eq, X.rep.isFD.2.2, (hs.2.1 q).2.2]
  -- the facet representatives of the members of the star
  choose Y ψ hXY hψ using fun q ↦
    exists_rel_of_compatibleMember X hy₀ (N q) (f q) (hs.1 q) (hs.2.1 q)
  let φ : Fin r → MarkedClass H n := fun q ↦ ⟦(Y q).rep⟧
  have hcone : ∀ q, (φ q).cone lam = (N q).labelling.cone := fun q ↦
    (GluingDatum.Labelling.cone_eq_of_iso (ψ q) (hψ q)).symm
  have habs : ∀ q, (φ q).absMult lam = |(N q).labelling.signedMult| := fun q ↦
    (GluingDatum.Labelling.abs_signedMult_eq_of_iso (ψ q) (hψ q)).symm
  -- Each branch once
  have hφinj : Function.Injective φ := by
    intro q q' h
    have h' : (Y q).rep.Equiv (Y q').rep := Quotient.exact h
    obtain ⟨χ, hχ⟩ := h'
    have hs' := MarkedRep.labelling_source_iso hχ lam
    refine hinj q q' (GluingDatum.CompatibleMember.sameBranch_of_source_iso X.rep.isFD
      X.genus_eq (hs.2.1 q) (hs.2.1 q') ((ψ q).trans (χ.trans (ψ q').symm)) fun h ↦ ?_)
    rw [GluingDatum.Iso.typeEdgeEquiv_trans, GluingDatum.Iso.typeEdgeEquiv_trans, ← hψ q',
      GluingDatum.Iso.typeEdgeEquiv_apply_symm, hs', hψ q]
  -- every related class is the class of a member of the star
  have hsurj : ∀ Z : FacetRep lam y₀, X.Rel Z → ∃ q, (Y q).rep.Equiv Z.rep := by
    rintro Z ⟨f₁, hf₁⟩
    have hm₂ : Nat.card E(combinatorialType Z.rep.datum.graph) = 6 * n - 3 := by
      rw [Nat.card_congr (Z.rep.labelling lam).source, Nat.card_fin]
    obtain ⟨L₂, hc, hv⟩ := GluingDatum.Labelling.exists_compatibleAt_via (X.rep.labelling lam)
      X.isLimit Z.isLimit f₁ X.genus_eq Z.genus_eq (by rw [X.card_eq]; omega) hm₂
    have hsrc : L₂.source = (Z.rep.labelling lam).source :=
      GluingDatum.SourceVia.source_eq X.isLimit X.genus_eq X.rep.isFD.two_le_genus Z.isLimit
        Z.genus_eq (Z.card_eq.trans hm₂.symm) hv.sourceVia hf₁
    let N' : GluingDatum.CompatibleMember (X.rep.labelling lam) X.limit :=
      ⟨Fin (6 * n - 2), Fin (6 * n - 3), Z.rep.tree, Z.rep.datum, L₂, Z.edge, Z.limit, hc⟩
    obtain ⟨q, hb⟩ := hs.2.2.2 N' f₁ hv Z.rep.isFD
    obtain ⟨ω, -, hω⟩ := hb.sameBranch X.genus_eq (hgN q) (hs.1 q) hv
    refine ⟨q, MarkedRep.equiv_of_iso lam ((ψ q).symm.trans ω) fun h ↦ ?_⟩
    rw [GluingDatum.Iso.typeEdgeEquiv_trans, ← hsrc]
    change L₂.source (ω.typeEdgeEquiv ((ψ q).symm.typeEdgeEquiv h)) = _
    rw [hω, ← hψ q, GluingDatum.Iso.typeEdgeEquiv_apply_symm]
  have hG : {c : MarkedClass H n | ∃ Z : FacetRep lam y₀, ⟦Z.rep⟧ = c ∧ X.Rel Z} =
      Set.range φ := by
    ext c
    constructor
    · rintro ⟨Z, rfl, hXZ⟩
      obtain ⟨q, hq⟩ := hsurj Z hXZ
      exact ⟨q, Quotient.sound hq⟩
    · rintro ⟨q, rfl⟩
      exact ⟨Y q, rfl, hXY q⟩
  refine ⟨ε, hε, fun ŷ hpos hface hd ↦ ?_⟩
  rw [hG, finsum_mem_range hφinj, finsum_mem_range hφinj, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  simp only [hcone, habs]
  exact hhalf ŷ hpos hface hd

end FacetRep

open scoped Classical in
/-- **The balance at a wall of the first kind, from the representatives**: if every facet class
of `C` at the positive point `y₀` has a facet representative, and `C` is a union of groups of
related representatives, the facet classes in `C` carry half of their total `|Mult|` on each side
of the wall. Each group is balanced by itself, so `y₀` may lie on several walls. -/
theorem facetClasses_balance_of_reps {H : Graph α β} [Finite V(H)] [Finite E(H)]
    {lam : E(H) ≃ Fin (6 * n - 3)} {y₀ : Fin (6 * n - 3) → ℝ} (hy₀ : ∀ i, 0 < y₀ i)
    (hn : 2 ≤ n) (C : Set (MarkedClass H n))
    (hrep : ∀ c ∈ facetClasses H n lam y₀ ∩ C,
      ∃ X : FacetRep lam y₀, (⟦X.rep⟧ : MarkedClass H n) = c)
    (hC : ∀ X Z : FacetRep lam y₀, X.Rel Z →
      ((⟦X.rep⟧ : MarkedClass H n) ∈ C ↔ (⟦Z.rep⟧ : MarkedClass H n) ∈ C)) :
    ∃ ε > 0, ∀ y ∈ ball y₀ ε, IsGeneral H n lam y →
      ∑ᶠ P ∈ facetClasses H n lam y₀ ∩ C, (if y ∈ P.cone lam then P.absMult lam else 0) =
        (∑ᶠ P ∈ facetClasses H n lam y₀ ∩ C, P.absMult lam) / 2 := by
  set F := facetClasses H n lam y₀ ∩ C with hF
  have hX : ∀ c ∈ F, ∃ X : FacetRep lam y₀, (⟦X.rep⟧ : MarkedClass H n) = c := hrep
  choose X hXc using hX
  -- the group of a facet class, and its radius
  set G : ∀ c ∈ F, Set (MarkedClass H n) := fun c hc ↦
    {c' | ∃ Z : FacetRep lam y₀, ⟦Z.rep⟧ = c' ∧ (X c hc).Rel Z} with hG
  have hε : ∀ c (hc : c ∈ F), ∃ ε > 0, ∀ ŷ : Fin (6 * n - 3) → ℝ, (∀ i, 0 < ŷ i) →
      ŷ ∉ ((X c hc).rep.labelling lam).face (((X c hc).rep.labelling lam).tree (X c hc).edge) →
      dist y₀ ŷ < ε →
      ∑ᶠ c' ∈ G c hc, (if ŷ ∈ c'.cone lam then c'.absMult lam else 0) =
        (∑ᶠ c' ∈ G c hc, c'.absMult lam) / 2 := by
    intro c hc
    obtain ⟨r, N, f, hs, hsum⟩ := GluingDatum.star_trivalent ((X c hc).rep.labelling lam)
      (X c hc).rep.isFD (X c hc).isLimit (X c hc).genus_eq (X c hc).card_eq
    exact FacetRep.exists_finsum_rel_eq_half (X c hc) hy₀ hs hsum fun q q' hq ↦
      GluingDatum.IsStarList.eq_of_sameBranch (X c hc).rep.isFD (X c hc).isLimit
        (X c hc).genus_eq (X c hc).card_eq (by omega) hs hq
  choose ε hεpos hεc using hε
  set ε' : MarkedClass H n → ℝ := fun c ↦ if hc : c ∈ F then ε c hc else 1 with hε'
  have hV : IsOpen (⋂ c ∈ F, ball y₀ (ε' c)) :=
    (Set.toFinite F).isOpen_biInter fun _ _ ↦ isOpen_ball
  have hy₀V : y₀ ∈ ⋂ c ∈ F, ball y₀ (ε' c) := Set.mem_iInter₂.mpr fun c hc ↦
    mem_ball_self (by simp only [hε', hc, ↓reduceDIte]; exact hεpos c hc)
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV y₀ hy₀V
  refine ⟨δ, hδ, fun ŷ hŷ hgen ↦ ?_⟩
  have hŷV := Set.mem_iInter₂.mp (hδV hŷ)
  -- the groups partition the facet classes in `C`
  set κ : MarkedClass H n → Option (Quotient (FacetRep.setoid lam y₀)) :=
    fun c ↦ if hc : c ∈ F then some ⟦X c hc⟧ else none with hκ
  have hκF : ∀ c (hc : c ∈ F), κ c = some ⟦X c hc⟧ := fun c hc ↦ dite_eq_left hc
  have hfib : ∀ c (hc : c ∈ F), {c' | c' ∈ F ∧ κ c' = κ c} = G c hc := by
    intro c hc
    ext c'
    constructor
    · rintro ⟨hc', hκc'⟩
      rw [hκF c' hc', hκF c hc, Option.some.injEq] at hκc'
      exact ⟨X c' hc', hXc c' hc', (Quotient.exact hκc').symm⟩
    · rintro ⟨Z, rfl, hZ⟩
      have hZF : (⟦Z.rep⟧ : MarkedClass H n) ∈ F :=
        ⟨Z.mem_facetClasses, (hC (X c hc) Z hZ).mp (by rw [hXc c hc]; exact hc.2)⟩
      refine ⟨hZF, ?_⟩
      rw [hκF _ hZF, hκF c hc, Option.some.injEq]
      exact Quotient.sound (show X _ hZF ≈ X c hc from FacetRep.Rel.trans
        (FacetRep.rel_of_equiv (Quotient.exact (hXc _ hZF))) hZ.symm)
  set Fs := (Set.toFinite F).toFinset with hFs
  have hT : ∀ c (hc : c ∈ F), ((Fs.filter fun c' ↦ κ c' = κ c : Finset _) : Set _) = G c hc := by
    intro c hc
    rw [← hfib c hc, Finset.coe_filter]
    simp [hFs]
  -- each group carries half of its total
  have hgrp : ∀ c ∈ Fs, ∑ c' ∈ Fs with κ c' = κ c,
      (if ŷ ∈ c'.cone lam then c'.absMult lam else 0) =
      (∑ c' ∈ Fs with κ c' = κ c, c'.absMult lam) / 2 := by
    intro c hcs
    have hc : c ∈ F := (Set.Finite.mem_toFinset _).mp hcs
    rw [← finsum_mem_coe_finset, ← finsum_mem_coe_finset, hT c hc]
    refine hεc c hc ŷ hgen.1 (fun hface ↦ ?_) ?_
    · have := ((((X c hc).rep.labelling lam).mem_face_iff
        (((X c hc).rep.labelling lam).det_matrix_ne_zero (X c hc).rep.isFD) _ ŷ).mp hface).1
      exact hgen.2 (X c hc).rep _ this
    · have := hŷV c hc
      simp only [hε', hc, ↓reduceDIte, mem_ball] at this
      rwa [dist_comm]
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite F),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite F), ← hFs,
    ← Finset.sum_fiberwise_of_maps_to (t := Fs.image κ) (g := κ)
      (fun c hc ↦ Finset.mem_image_of_mem κ hc),
    ← Finset.sum_fiberwise_of_maps_to (t := Fs.image κ) (g := κ)
      (fun c hc ↦ Finset.mem_image_of_mem κ hc), Finset.sum_div]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  obtain ⟨c, hcs, rfl⟩ := Finset.mem_image.mp hb
  exact hgrp c hcs

open scoped Classical in
/-- **The balance at a wall of the first kind for a family `C`** (Var26, Prop. 4.9): if `C` is a
union of groups of related facet representatives at `y₀`, the facet classes in `C` carry half of
their total `|Mult|` on each side of the wall. -/
theorem facetClasses_balance_on {H : Graph α β} [Finite V(H)] [Finite E(H)]
    {lam : E(H) ≃ Fin (6 * n - 3)} {y₀ : Fin (6 * n - 3) → ℝ} (hy₀ : ∀ i, 0 < y₀ i)
    (hone : ∀ (P Q : MarkedRep H n) j k, P.wall lam j y₀ = 0 → Q.wall lam k y₀ = 0 →
      LinearMap.ker (P.wall lam j) = LinearMap.ker (Q.wall lam k))
    (hn : 2 ≤ n) (C : Set (MarkedClass H n))
    (hC : ∀ X Z : FacetRep lam y₀, X.Rel Z →
      ((⟦X.rep⟧ : MarkedClass H n) ∈ C ↔ (⟦Z.rep⟧ : MarkedClass H n) ∈ C)) :
    ∃ ε > 0, ∀ y ∈ ball y₀ ε, IsGeneral H n lam y →
      ∑ᶠ P ∈ facetClasses H n lam y₀ ∩ C, (if y ∈ P.cone lam then P.absMult lam else 0) =
        (∑ᶠ P ∈ facetClasses H n lam y₀ ∩ C, P.absMult lam) / 2 := by
  refine facetClasses_balance_of_reps hy₀ hn C (fun c ↦ ?_) hC
  rintro ⟨hc, -⟩
  induction c using Quotient.inductionOn with
  | h P =>
    obtain ⟨X, hXP⟩ := FacetRep.exists_rep hy₀ hone hc
    exact ⟨X, by rw [hXP]⟩

/-- **The walk inside one graph** (Var26, §4) for a family `C` of classes that is a union of stars
at every positive point: its count is the same at all general points. -/
theorem markedCountOn_eq_of_isGeneral {H : Graph α β} [Finite V(H)] [Finite E(H)] (hn : 2 ≤ n)
    (C : Set (MarkedClass H n)) (lam : E(H) ≃ Fin (6 * n - 3))
    (hC : ∀ (y₀ : Fin (6 * n - 3) → ℝ), (∀ i, 0 < y₀ i) → ∀ X Z : FacetRep lam y₀, X.Rel Z →
      ((⟦X.rep⟧ : MarkedClass H n) ∈ C ↔ (⟦Z.rep⟧ : MarkedClass H n) ∈ C))
    {y y' : Fin (6 * n - 3) → ℝ} (hy : IsGeneral H n lam y) (hy' : IsGeneral H n lam y') :
    markedCountOn C lam y = markedCountOn C lam y' :=
  markedCountOn_eq_of_forall_balance C lam
    (fun y₀ hy₀ hone ↦ facetClasses_balance_on hy₀ hone hn C (hC y₀ hy₀)) hy hy'

namespace FacetRep

variable {lam y₀}

open scoped Classical in
/-- **The balance at a wall of the first kind** (Var26, Prop. 4.9, marked form). Let `y₀` be
positive and on at most one wall. Near `y₀`, at general points, the facet classes
(`DV19.facetClasses`) carry half of their total `|Mult|` on each side. The facet classes fall
into groups, the classes of related facet representatives (`DV19.FacetRep.setoid`); a facet class
has a representative (D4, `DV19.FacetRep.exists_rep`), and the group of its representative `X`
carries half of its total on each side (`DV19.FacetRep.exists_finsum_rel_eq_half`, with the star
of `X` from `DV19.GluingDatum.star_trivalent`). Members of a star with the same labelled datum
are equal by the T-wall rigidity (`DV19.GluingDatum.IsStarList.eq_of_sameBranch`), which needs
genus `2n ≥ 3`. -/
theorem facetClasses_balance [Finite V(H)] [Finite E(H)] (hy₀ : ∀ i, 0 < y₀ i)
    (hone : ∀ (P Q : MarkedRep H n) j k, P.wall lam j y₀ = 0 → Q.wall lam k y₀ = 0 →
      LinearMap.ker (P.wall lam j) = LinearMap.ker (Q.wall lam k))
    (hn : 2 ≤ n) :
    ∃ ε > 0, ∀ y ∈ ball y₀ ε, IsGeneral H n lam y →
      ∑ᶠ P ∈ facetClasses H n lam y₀, (if y ∈ P.cone lam then P.absMult lam else 0) =
        (∑ᶠ P ∈ facetClasses H n lam y₀, P.absMult lam) / 2 := by
  have h := facetClasses_balance_on hy₀ hone hn Set.univ
    fun _ _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  simpa only [Set.inter_univ] using h

end FacetRep

end DV19
