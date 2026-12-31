/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.GenericPath
public import DV19.PartIII.Volume
public import DV19.PartII.GenusTwoCount

/-!
# Symmetries of a cell (Var26, §3.2, Lemmas 3.3 and 3.4)

Let `φ` be full-dimensional and `H = H(φ)`; in Lean, a marked branch `P : DV19.MarkedRep H n`, whose
marking identifies `H` with `H(φ)`. Its open cone `C_φ` is `P.openCone`.

* `DV19.MarkedRep.autOn`: `Aut_φ H(φ)`, the permutations of `E(H)` that come from automorphisms of
  `φ` (`DV19.GluingDatum.edgeAut`, through the marking). It is a subgroup of `Aut H`,
  `Graph.edgeAut` (`DV19.MarkedRep.autOn_le_edgeAut`).
* `DV19.MarkedRep.realizes_tropEquiv_iff`: **Lemma 3.3.** Two points of `C_φ` define isomorphic
  tropical morphisms iff they lie in the same orbit of `Aut_φ H(φ)`.
* `DV19.MarkedRep.ncard_fibre_inter_cell`, `DV19.MarkedRep.ncard_fibre_inter_cell_mul`:
  **Lemma 3.4.** The number of points of the fibre over `(H, y)` in the cell `C_φ / ≅`.
* `DV19.fibre_subset_iUnion_cell`, `DV19.MarkedRep.cell_eq_or_disjoint`: the decomposition (S) of
  the fibre into the cells.

The group acts by `γ · y = y ∘ γ⁻¹`; an orbit is the same set with `y ∘ γ`. The paper states Lemma
3.3 for every `φ` of full rank; here `φ` is full-dimensional, the only case for which `DV19.fibre`
is defined. -/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type} {H : Graph α β} {n : ℕ}

namespace MarkedRep

/-- Var26, §3.2: **`Aut_φ H(φ)`**, read on `E(H)` through the marking: the permutations of `E(H)`
that the marking turns into those of `DV19.GluingDatum.edgeAut`, the ones induced by automorphisms
of `φ`. -/
def autOn (P : MarkedRep H n) : Subgroup (Equiv.Perm E(H)) :=
  P.datum.edgeAut.comap P.marking.edgeEquiv.permCongrHom.toMonoidHom

/-- `σ` lies in `Aut_φ H(φ)` iff some automorphism `ψ` of `φ` acts on `H(φ)` as `σ` does on `H`. -/
theorem mem_autOn (P : MarkedRep H n) {σ : Equiv.Perm E(H)} : σ ∈ P.autOn ↔
    ∃ ψ : P.datum.Iso P.datum,
      ∀ x, ψ.typeEdgeEquiv (P.marking.edgeEquiv x) = P.marking.edgeEquiv (σ x) := by
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ, fun x ↦ ?_⟩
    rw [hψ]
    simp
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ, Equiv.ext fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := P.marking.edgeEquiv.surjective y
    rw [hψ]
    simp

/-- `Aut_φ H(φ)` is a subgroup of `Aut H`: its elements are induced by automorphisms of the graph
`H`. -/
theorem autOn_le_edgeAut (P : MarkedRep H n) : P.autOn ≤ H.edgeAut := by
  intro σ hσ
  obtain ⟨ψ, hψ⟩ := P.mem_autOn.mp hσ
  obtain ⟨f, hf⟩ := ψ.exists_marking P.isFD.two_le_genus (Graph.Iso.refl _)
  refine ⟨P.marking.trans (f.trans P.marking.symm), Equiv.ext fun x ↦ ?_⟩
  have h1 : f.edgeEquiv (P.marking.edgeEquiv x) = P.marking.edgeEquiv (σ x) := by
    rw [← hψ x]
    simpa using (hf (P.marking.edgeEquiv x)).symm
  simp [Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv, h1]

/-- A realization of `P`, read through an automorphism `f` of `H`. -/
private theorem Realizes.remark {P : MarkedRep H n} {y : E(H) → ℝ} {τ : MorphismRealization}
    (h : P.Realizes y τ) (f : H.Iso H) :
    (P.withMarking (f.trans P.marking)).Realizes (y ∘ f.edgeEquiv) τ := by
  obtain ⟨ℓ, hℓ, hy, hτ⟩ := h
  refine ⟨ℓ, hℓ, fun x ↦ ?_, hτ⟩
  change ∑ t : E(P.tree), P.datum.toDTMorphism.edgeLengthMatrix
    ((f.trans P.marking).edgeEquiv x) t * ℓ t = y (f.edgeEquiv x)
  rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply]
  exact hy _

/-- Marked branches with equivalent realizations: an isomorphism `ψ` of their datums and the
automorphism `f` of `H` by which it moves the markings and the lengths. -/
private theorem exists_iso_of_realizes_tropEquiv {P Q : MarkedRep H n} {y₁ y₂ : E(H) → ℝ}
    {τ₁ τ₂ : MorphismRealization} (h₁ : P.Realizes y₁ τ₁) (h₂ : Q.Realizes y₂ τ₂)
    (h : τ₁.TropEquiv τ₂) :
    ∃ (ψ : P.datum.Iso Q.datum) (f : H.Iso H),
      (∀ x, ψ.typeEdgeEquiv (P.marking.edgeEquiv x) = Q.marking.edgeEquiv (f.edgeEquiv x)) ∧
        ∀ x, y₂ (f.edgeEquiv x) = y₁ x := by
  classical
  obtain ⟨ℓ, hℓ, hy, hτ⟩ := h₁
  obtain ⟨ℓ', hℓ', hy', hτ'⟩ := h₂
  have hR : (P.datum.realization ℓ hℓ).TropEquiv (Q.datum.realization ℓ' hℓ') :=
    (Relation.EqvGen.symm _ _ hτ).trans _ _ _ (h.trans _ _ _ hτ')
  obtain ⟨g, hg⟩ := GluingDatum.isIso_of_tropEquiv P.isFD Q.isFD hR
  obtain ⟨ψ, hψ⟩ := GluingDatum.exists_iso_tree_eq g
  obtain ⟨k, hk⟩ := ψ.exists_marking P.isFD.two_le_genus (Graph.Iso.refl _)
  set f := P.marking.trans (k.trans Q.marking.symm) with hf
  have hmark : ∀ x, ψ.typeEdgeEquiv (P.marking.edgeEquiv x) =
      Q.marking.edgeEquiv (f.edgeEquiv x) := by
    intro x
    have h1 : k.edgeEquiv (P.marking.edgeEquiv x) =
        ψ.typeEdgeEquiv (P.marking.edgeEquiv x) := by
      simpa using (hk (P.marking.edgeEquiv x)).symm
    simp [hf, Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv, h1]
  refine ⟨ψ, f, hmark, fun x ↦ ?_⟩
  rw [← hy' (f.edgeEquiv x), ← hy x, ← hmark]
  refine (Fintype.sum_equiv ψ.tree.edgeEquiv _ _ fun s ↦ ?_).symm
  rw [ψ.edgeLengthMatrix_apply_eq, hψ]
  congr 1
  exact (hg s).symm

/-- **Var26, Lemma 3.3.** Let `y₁`, `y₂` lie in `C_φ` and let `τ₁`, `τ₂` be the tropical morphisms
that they define. These are isomorphic, up to tropical modification, iff `y₁` and `y₂` lie in the
same orbit of `Aut_φ H(φ)`. (`Realizes` contains that `y₁`, `y₂` lie in `C_φ`.) -/
theorem realizes_tropEquiv_iff [Finite E(H)] (P : MarkedRep H n) {y₁ y₂ : E(H) → ℝ}
    {τ₁ τ₂ : MorphismRealization} (h₁ : P.Realizes y₁ τ₁) (h₂ : P.Realizes y₂ τ₂) :
    τ₁.TropEquiv τ₂ ↔ ∃ σ ∈ P.autOn, y₂ = y₁ ∘ σ.symm := by
  constructor
  · intro h
    obtain ⟨ψ, f, hf, hy⟩ := exists_iso_of_realizes_tropEquiv h₁ h₂ h
    refine ⟨f.edgeEquiv, P.mem_autOn.mpr ⟨ψ, hf⟩, funext fun x ↦ ?_⟩
    rw [Function.comp_apply, ← hy (f.edgeEquiv.symm x), Equiv.apply_symm_apply]
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨f, hf⟩ := P.autOn_le_edgeAut hσ
    obtain ⟨ψ, hψ⟩ := P.mem_autOn.mp hσ
    have lam : E(H) ≃ Fin (6 * n - 3) := Finite.equivFinOfCardEq (by
      rw [Nat.card_congr P.marking.edgeEquiv, ← P.isFD.card_edgeSet_eq, P.card_edgeSet_tree])
    have h₂' := h₂.remark f
    have hcomp : (y₁ ∘ σ.symm) ∘ f.edgeEquiv = y₁ := by
      funext x
      simp [hf]
    rw [hcomp] at h₂'
    refine MarkedRep.Realizes.tropEquiv lam ?_ h₁ h₂'
    refine ⟨ψ, fun x ↦ ?_⟩
    change ψ.typeEdgeEquiv (P.marking.edgeEquiv x) = (f.trans P.marking).edgeEquiv x
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, hψ, hf]

/-- **The cell `C_φ / ≅`** of the space of tropical morphisms: the classes, under isomorphism and
tropical modification, of the tropical morphisms that the points of `C_φ` define. -/
def cell (P : MarkedRep H n) : Set (Quot MorphismRealization.TropEquiv) :=
  {p | ∃ y τ, Quot.mk _ τ = p ∧ P.Realizes y τ}

/-- The points of `C_φ` are those that define a tropical morphism. -/
theorem mem_openCone_iff_exists_realizes (P : MarkedRep H n) {y : E(H) → ℝ} :
    y ∈ P.openCone ↔ ∃ τ, P.Realizes y τ := by
  classical
  constructor
  · rintro ⟨z, hz, hzy⟩
    let ℓ : Fin (6 * n - 3) → ℝ := fun t ↦ if ht : t ∈ E(P.tree) then z ⟨t, ht⟩ else 1
    have hℓ : ∀ t ∈ E(P.tree), 0 < ℓ t := fun t ht ↦ by
      simp only [ℓ, ht, ↓reduceDIte]
      exact hz _
    refine ⟨P.datum.realization ℓ hℓ, ℓ, hℓ, fun x ↦ ?_, Relation.EqvGen.refl _⟩
    rw [hzy x]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [ℓ, t.prop, ↓reduceDIte, Subtype.coe_eta]
  · rintro ⟨τ, ℓ, hℓ, hy, -⟩
    exact ⟨fun t ↦ ℓ t.val, fun t ↦ hℓ _ t.prop, fun x ↦ (hy x).symm⟩

/-- A realization of `P` is a realization, up to equivalence, of each datum isomorphic to it. -/
private theorem cell_subset_of_iso [Finite E(H)] {P Q : MarkedRep H n}
    (ψ : P.datum.Iso Q.datum) : P.cell ⊆ Q.cell := by
  rintro p ⟨y, τ, rfl, h⟩
  have lam : E(H) ≃ Fin (6 * n - 3) := Finite.equivFinOfCardEq (by
    rw [Nat.card_congr P.marking.edgeEquiv, ← P.isFD.card_edgeSet_eq, P.card_edgeSet_tree])
  obtain ⟨κ, hκ⟩ := MarkedRep.exists_equiv_withMarking P Q ψ
  have hmem := h.mem_cone lam
  rw [MarkedRep.Equiv.cone_eq hκ lam] at hmem
  obtain ⟨τ', h'⟩ := (Q.withMarking κ).exists_realizes lam hmem
  have htt' := MarkedRep.Realizes.tropEquiv lam hκ h h'
  obtain ⟨ℓ, hℓ, hy, hτ⟩ := h'
  refine ⟨fun x ↦ y (κ.edgeEquiv.symm (Q.marking.edgeEquiv x)), τ',
    (Quot.sound htt').symm, ℓ, hℓ, fun x ↦ ?_, hτ⟩
  have h1 := hy (κ.edgeEquiv.symm (Q.marking.edgeEquiv x))
  change ∑ t : E(Q.tree), Q.datum.toDTMorphism.edgeLengthMatrix
    (κ.edgeEquiv (κ.edgeEquiv.symm (Q.marking.edgeEquiv x))) t * ℓ t = _ at h1
  rwa [Equiv.apply_symm_apply] at h1

/-- Equal classes are tropically equivalent. -/
private theorem tropEquiv_of_quot_eq {τ τ' : MorphismRealization}
    (h : (Quot.mk MorphismRealization.TropEquiv τ) = Quot.mk _ τ') : τ.TropEquiv τ' := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Var26, equation (S): two cells are equal, if their datums are isomorphic, or disjoint. -/
theorem cell_eq_or_disjoint (P Q : MarkedRep H n) :
    Nonempty (P.datum.Iso Q.datum) ∧ P.cell = Q.cell ∨
      IsEmpty (P.datum.Iso Q.datum) ∧ Disjoint P.cell Q.cell := by
  rcases isEmpty_or_nonempty (P.datum.Iso Q.datum) with h | h
  · refine .inr ⟨h, Set.disjoint_left.mpr ?_⟩
    rintro p ⟨y, τ, rfl, h₁⟩ ⟨y', τ', hτ', h₂⟩
    obtain ⟨ψ, -⟩ := exists_iso_of_realizes_tropEquiv h₁ h₂ (tropEquiv_of_quot_eq hτ'.symm)
    exact h.false ψ
  · obtain ⟨ψ⟩ := h
    have key : ∀ (A B : MarkedRep H n), A.datum.Iso B.datum → A.cell ⊆ B.cell := by
      intro A B χ p hp
      obtain ⟨y, τ, hq, hr⟩ := hp
      have : Finite E(H) := by
        have : Finite E(combinatorialType A.datum.graph) := inferInstance
        exact Finite.of_equiv _ A.marking.edgeEquiv.symm
      exact cell_subset_of_iso χ ⟨y, τ, hq, hr⟩
    exact .inl ⟨⟨ψ⟩, Set.Subset.antisymm (key P Q ψ) (key Q P ψ.symm)⟩

/-- The open cone is stable under `Aut_φ H(φ)`. -/
private theorem comp_symm_mem_openCone [Finite E(H)] (P : MarkedRep H n) {z : E(H) → ℝ}
    (hz : z ∈ P.openCone) {σ : Equiv.Perm E(H)} (hσ : σ ∈ P.autOn) :
    z ∘ σ.symm ∈ P.openCone := by
  obtain ⟨τ, h⟩ := P.mem_openCone_iff_exists_realizes.mp hz
  obtain ⟨f, hf⟩ := P.autOn_le_edgeAut (inv_mem hσ)
  obtain ⟨ψ, hψ⟩ := P.mem_autOn.mp (inv_mem hσ)
  have lam : E(H) ≃ Fin (6 * n - 3) := Finite.equivFinOfCardEq (by
    rw [Nat.card_congr P.marking.edgeEquiv, ← P.isFD.card_edgeSet_eq, P.card_edgeSet_tree])
  have h' := h.remark f
  have heq : P.Equiv (P.withMarking (f.trans P.marking)) := by
    refine ⟨ψ, fun x ↦ ?_⟩
    change ψ.typeEdgeEquiv (P.marking.edgeEquiv x) = (f.trans P.marking).edgeEquiv x
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, hψ, hf]
  have hmem := h'.mem_cone lam
  rw [← MarkedRep.Equiv.cone_eq heq lam] at hmem
  obtain ⟨τ', h''⟩ := P.exists_realizes lam hmem
  have hcomp : z ∘ f.edgeEquiv = z ∘ σ.symm := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, hf, Equiv.Perm.inv_def]
  rw [hcomp] at h''
  exact P.mem_openCone_iff_exists_realizes.mpr ⟨τ', h''⟩

/-- Two orbits of `Aut_φ H(φ)` are equal iff the second point lies in the first one. -/
private theorem orbit_eq_iff (P : MarkedRep H n) (a b : E(H) → ℝ) :
    {z' | ∃ σ ∈ P.autOn, z' = a ∘ σ.symm} = {z' | ∃ σ ∈ P.autOn, z' = b ∘ σ.symm} ↔
      ∃ σ ∈ P.autOn, b = a ∘ σ.symm := by
  constructor
  · intro h
    have hb : b ∈ {z' | ∃ σ ∈ P.autOn, z' = b ∘ σ.symm} := ⟨1, one_mem _, rfl⟩
    rw [← h] at hb
    exact hb
  · rintro ⟨σ, hσ, rfl⟩
    ext w
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      refine ⟨ρ * σ⁻¹, mul_mem hρ (inv_mem hσ), funext fun x ↦ ?_⟩
      simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]
    · rintro ⟨ρ, hρ, rfl⟩
      refine ⟨ρ * σ, mul_mem hρ hσ, funext fun x ↦ ?_⟩
      simp [Equiv.Perm.mul_def]

/-- **Var26, Lemma 3.4, first statement.** Let `y ∈ C_φ`. The number of points of the fibre over
`(H, y)` in the cell `C_φ / ≅` is the number of the orbits of `Aut_φ H(φ)` in `(Aut H · y) ∩ C_φ`.
-/
theorem ncard_fibre_inter_cell [Finite V(H)] [Finite E(H)] (P : MarkedRep H n) {y : E(H) → ℝ}
    (hy : y ∈ closedCone H) (hyP : y ∈ P.openCone) :
    (fibre H n hy ∩ P.cell).ncard =
      ((fun z : E(H) → ℝ ↦ {z' | ∃ σ ∈ P.autOn, z' = z ∘ σ.symm}) ''
        (Set.range (fun γ : H.Iso H ↦ y ∘ γ.edgeEquiv) ∩ P.openCone)).ncard := by
  classical
  set S := Set.range (fun γ : H.Iso H ↦ y ∘ γ.edgeEquiv) ∩ P.openCone with hS
  have lam : E(H) ≃ Fin (6 * n - 3) := Finite.equivFinOfCardEq (by
    rw [Nat.card_congr P.marking.edgeEquiv, ← P.isFD.card_edgeSet_eq, P.card_edgeSet_tree])
  have hpos : ∀ e, 0 < y e := by
    obtain ⟨τ, h⟩ := P.mem_openCone_iff_exists_realizes.mp hyP
    intro e
    have := (P.labelling lam).pos_of_mem_cone (h.mem_cone lam) (lam e)
    simpa using this
  have h3 : ∀ x ∈ V(H), H.degree x = 3 := fun x hx ↦ by
    rw [← P.marking.degree_vertexEquiv ⟨x, hx⟩]
    exact P.isFD.degree_combinatorialType_eq_three (P.marking.vertexEquiv ⟨x, hx⟩).property
  -- the class of the tropical morphism at a point of `S`
  choose τ hτ using fun z : S ↦ P.mem_openCone_iff_exists_realizes.mp z.prop.2
  set F : S → Quot MorphismRealization.TropEquiv := fun z ↦ Quot.mk _ (τ z) with hF
  have hrange : fibre H n hy ∩ P.cell = Set.range F := by
    ext p
    constructor
    · rintro ⟨hpf, w, τ₀, rfl, hr⟩
      obtain ⟨P', τ', hq, hr'⟩ := MarkedRep.exists_realizes_of_mem_fibre h3 hy hpos hpf
      obtain ⟨-, f, -, hw⟩ := exists_iso_of_realizes_tropEquiv hr hr'
        (tropEquiv_of_quot_eq hq.symm)
      have hwS : w ∈ S :=
        ⟨⟨f, funext hw⟩, P.mem_openCone_iff_exists_realizes.mpr ⟨τ₀, hr⟩⟩
      exact ⟨⟨w, hwS⟩, Quot.sound (MarkedRep.Realizes.tropEquiv lam (MarkedRep.Equiv.refl P)
        (hτ ⟨w, hwS⟩) hr)⟩
    · rintro ⟨⟨z, hz⟩, rfl⟩
      refine ⟨?_, z, τ ⟨z, hz⟩, rfl, hτ ⟨z, hz⟩⟩
      obtain ⟨γ, hγ⟩ := hz.1
      have h' := (hτ ⟨z, hz⟩).remark γ.symm
      have hzy : z ∘ γ.symm.edgeEquiv = y := by
        funext x
        rw [← hγ]
        simp [Graph.Iso.symm_edgeEquiv]
      change (P.withMarking (γ.symm.trans P.marking)).Realizes (z ∘ γ.symm.edgeEquiv) _ at h'
      rw [hzy] at h'
      exact h'.mem_fibre hy hpos
  set G : (E(H) → ℝ) → Set (E(H) → ℝ) := fun z ↦ {z' | ∃ σ ∈ P.autOn, z' = z ∘ σ.symm} with hG
  have hker : Setoid.ker F = Setoid.ker (fun z : S ↦ G z.val) := by
    refine Setoid.ext fun a b ↦ ?_
    change F a = F b ↔ G a.val = G b.val
    rw [hG, orbit_eq_iff]
    constructor
    · intro h
      exact (P.realizes_tropEquiv_iff (hτ a) (hτ b)).mp (tropEquiv_of_quot_eq h)
    · intro h
      exact Quot.sound ((P.realizes_tropEquiv_iff (hτ a) (hτ b)).mpr h)
  have himage : G '' S = Set.range (fun z : S ↦ G z.val) := Set.image_eq_range _ _
  rw [hrange, himage, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (Setoid.quotientKerEquivRange F),
    ← Nat.card_congr (Setoid.quotientKerEquivRange (fun z : S ↦ G z.val)), hker]

/-- **Var26, Lemma 3.4, second statement.** If moreover the edge lengths are general (`y` has
trivial stabiliser in `Aut H`), then `|Π⁻¹(H, y) ∩ (C_φ / ≅)| = |(Aut H · y) ∩ C_φ| / |Aut_φ H(φ)|`,
written as a product. -/
theorem ncard_fibre_inter_cell_mul [Finite V(H)] [Finite E(H)] (P : MarkedRep H n)
    {y : E(H) → ℝ} (hy : y ∈ closedCone H) (hyP : y ∈ P.openCone)
    (hst : HasTrivialStabilizer H y) :
    (fibre H n hy ∩ P.cell).ncard * Nat.card P.autOn =
      (Set.range (fun γ : H.Iso H ↦ y ∘ γ.edgeEquiv) ∩ P.openCone).ncard := by
  classical
  rw [P.ncard_fibre_inter_cell hy hyP]
  set S := Set.range (fun γ : H.Iso H ↦ y ∘ γ.edgeEquiv) ∩ P.openCone with hS
  set G : (E(H) → ℝ) → Set (E(H) → ℝ) := fun z ↦ {z' | ∃ σ ∈ P.autOn, z' = z ∘ σ.symm} with hG
  have hclosed : ∀ z ∈ S, ∀ σ ∈ P.autOn, z ∘ σ.symm ∈ S := by
    rintro z ⟨⟨γ, hγ⟩, hz⟩ σ hσ
    obtain ⟨f, hf⟩ := P.autOn_le_edgeAut (inv_mem hσ)
    refine ⟨⟨f.trans γ, funext fun x ↦ ?_⟩, comp_symm_mem_openCone P hz hσ⟩
    rw [← hγ]
    simp [Graph.Iso.trans_edgeEquiv, hf, Equiv.Perm.inv_def]
  choose r hr using fun o : G '' S ↦ o.prop
  let Φ : (G '' S) × P.autOn → S := fun p ↦
    ⟨r p.1 ∘ (p.2 : Equiv.Perm E(H)).symm, hclosed _ (hr p.1).1 _ p.2.prop⟩
  have hGΦ : ∀ p, G (Φ p).val = p.1.val := fun p ↦ by
    rw [← (hr p.1).2]
    exact ((orbit_eq_iff P (r p.1) (Φ p).val).mpr ⟨p.2, p.2.prop, rfl⟩).symm
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨o, σ⟩ ⟨o', σ'⟩ h
      have ho : o = o' := Subtype.ext (by
        rw [← hGΦ (o, σ), ← hGΦ (o', σ'), h])
      subst ho
      have h' : r o ∘ (σ : Equiv.Perm E(H)).symm = r o ∘ (σ' : Equiv.Perm E(H)).symm :=
        congrArg Subtype.val h
      obtain ⟨γ, hγ⟩ := (hr o).1.1
      obtain ⟨f, hf⟩ := P.autOn_le_edgeAut (mul_mem (inv_mem σ.prop) σ'.prop)
      have hfix : ∀ x, r o (f.edgeEquiv x) = r o x := by
        intro x
        have h1 := congrFun h' ((σ' : Equiv.Perm E(H)) x)
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
        rw [hf]
        exact h1
      have htriv := hst (γ.symm.trans (f.trans γ)) fun x ↦ by
        have h1 := hfix (γ.edgeEquiv.symm x)
        rw [← hγ] at h1
        simpa [Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv] using h1
      have hfid : ∀ x, f.edgeEquiv x = x := fun x ↦ by
        have h1 := htriv (γ.edgeEquiv x)
        simp only [Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv, Equiv.trans_apply,
          Equiv.symm_apply_apply] at h1
        exact γ.edgeEquiv.injective h1
      have h1 : (σ : Equiv.Perm E(H))⁻¹ * σ' = 1 := by
        rw [← hf]
        exact Equiv.ext hfid
      exact Prod.ext rfl (Subtype.ext (inv_mul_eq_one.mp h1))
    · rintro ⟨z, hz⟩
      let o : G '' S := ⟨G z, z, hz, rfl⟩
      obtain ⟨σ, hσ, h⟩ := (orbit_eq_iff P (r o) z).mp (hr o).2
      exact ⟨(o, ⟨σ, hσ⟩), Subtype.ext h.symm⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective Φ hΦ)

end MarkedRep

/-- Var26, equation (S): over a trivalent `H` with positive lengths every point of the fibre lies in
a cell `C_φ / ≅` with `H(φ) ≅ H`. -/
theorem fibre_subset_iUnion_cell [Finite V(H)] [Finite E(H)] (h3 : ∀ x ∈ V(H), H.degree x = 3)
    {y : E(H) → ℝ} (hy : y ∈ closedCone H) (hpos : ∀ e, 0 < y e) :
    fibre H n hy ⊆ ⋃ P : MarkedRep H n, P.cell := by
  intro p hp
  obtain ⟨P, τ, rfl, h⟩ := MarkedRep.exists_realizes_of_mem_fibre h3 hy hpos hp
  exact Set.mem_iUnion.mpr ⟨P, y, τ, rfl, h⟩

end DV19
