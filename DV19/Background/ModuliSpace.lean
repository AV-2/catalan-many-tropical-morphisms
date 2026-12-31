/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.Essential
public import DV19.ForMathlib.Graph.Blowup
public import DV19.ForMathlib.Graph.ContractIso
public import DV19.ForMathlib.Graph.Contract

/-!
# Trivalent types and the closed cones of the moduli space

DV19, §1.4. A graph is *trivalent* if all its vertices are trivalent. Lemma 6: "Let `g ≥ 2` and
`H₀` be a genus-`g` combinatorial type. There exists `H` in `𝔾_g` such that there is a sequence of
edge contractions of `H` that yield a graph isomorphic to `H₀`."

For a graph `G`, `C_G = ℝ_{>0}^{E(G)}`, and its completion `C̄_G` is the set of `ℓ : E(G) → ℝ_{≥0}`
for which `(G, ℓ)` has genus `g`, where `(G, ℓ)` means the metric graph `(G', ℓ|_{G'})` obtained by
contracting the edges of length 0. Def. 7: `M_g^trop = (⊔_{H ∈ 𝔾_g} C̄_H) / ≅`, identifying
isometric points, with the quotient topology.

Metric graphs are represented by realizations, and this file does not give `M_g^trop` a topology;
`DV19/PartII/Spaces.lean` does (his change). What the paper uses of it is here: the closed cones
`C̄_H` (`DV19.closedCone`), the realization of each of their points
(`DV19.Realization.ofClosedCone`), and that every metric graph of genus `g ≥ 2` is equivalent
under tropical modification to a point of some `C̄_H` with `H` trivalent
(`DV19.Realization.exists_trivalent_tropEquiv`). That point is unique up to isometry by Lemma 5.

## Main definitions

* `DV19.closedCone H`: the cone `C̄_H`.
* `DV19.Realization.ofClosedCone H ℓ`: the realization `(H / {ℓ = 0}, ℓ)`.

## Main statements

* `DV19.exists_trivalent_contract` (Lemma 6).
* `DV19.Realization.exists_trivalent_tropEquiv` (§1.4, after Def. 7).
* `DV19.closedCone_iso`, `DV19.isLengthIso_ofClosedCone`: `C̄_H` and the metric graphs of its
  points are invariant under isomorphisms of `H` (`Graph.Iso.contract`).
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type} (H : Graph α β)

/-- DV19, Lemma 6, with the contracted edges inside `E(H)`. A combinatorial type `H₀` of genus
`g ≥ 2` is, up to isomorphism, the contraction `H / S` of a connected trivalent graph `H` of genus
`g` along a set `S` of its edges. The bound `2 ≤ g` is not needed
(`Graph.exists_trivalent_iso_contract`): it follows from the valencies, `2|E| ≥ 3|V|`. -/
theorem exists_trivalent_contract_subset {α₀ β₀ : Type*} (H₀ : Graph α₀ β₀) [Finite V(H₀)]
    [Finite E(H₀)] (hc : H₀.Connected) (_hg : 2 ≤ H₀.genus)
    (h3 : ∀ x ∈ V(H₀), 3 ≤ H₀.degree x) :
    ∃ (α β : Type) (H : Graph α β) (S : Set β), V(H).Finite ∧ E(H).Finite ∧ H.Connected ∧
      S ⊆ E(H) ∧ H.genus = H₀.genus ∧ (∀ x ∈ V(H), H.degree x = 3) ∧
      Nonempty ((H.contract S).Iso H₀) :=
  Graph.exists_trivalent_iso_contract H₀ hc h3

/-- DV19, Lemma 6. A combinatorial type `H₀` of genus `g ≥ 2` (connected, of minimum valency at
least 3) is, up to isomorphism, a contraction of a connected trivalent graph `H` of genus `g`. -/
theorem exists_trivalent_contract {α₀ β₀ : Type*} (H₀ : Graph α₀ β₀) [Finite V(H₀)]
    [Finite E(H₀)] (hc : H₀.Connected) (hg : 2 ≤ H₀.genus)
    (h3 : ∀ x ∈ V(H₀), 3 ≤ H₀.degree x) :
    ∃ (α β : Type) (H : Graph α β) (S : Set β), V(H).Finite ∧ E(H).Finite ∧ H.Connected ∧
      H.genus = H₀.genus ∧ (∀ x ∈ V(H), H.degree x = 3) ∧ Nonempty ((H.contract S).Iso H₀) := by
  obtain ⟨α, β, H, S, hV, hE, hH, -, hgH, h3H, hiso⟩ :=
    exists_trivalent_contract_subset H₀ hc hg h3
  exact ⟨α, β, H, S, hV, hE, hH, hgH, h3H, hiso⟩

/-- DV19, §1.4. The edges of length zero of `ℓ : E(H) → ℝ`. -/
def zeroEdges (ℓ : E(H) → ℝ) : Set β :=
  {e | ∃ he : e ∈ E(H), ℓ ⟨e, he⟩ = 0}

/-- DV19, §1.4. The closed cone `C̄_H`: the length functions `ℓ : E(H) → ℝ_{≥0}` for which
`(H, ℓ)` has genus `g(H)`, that is, every cycle of `H` has positive length: contracting the edges
of length 0 keeps the genus. -/
def closedCone : Set (E(H) → ℝ) :=
  {ℓ | (∀ e, 0 ≤ ℓ e) ∧ (H.contract (zeroEdges H ℓ)).genus = H.genus}

open scoped Classical in
/-- DV19, §1.4. The metric graph `(H, ℓ)` for `ℓ` in `C̄_H`: the edges of length 0 are contracted,
and the others keep their lengths. -/
noncomputable def Realization.ofClosedCone (hV : V(H).Finite) (hE : E(H).Finite)
    {ℓ : E(H) → ℝ} (hℓ : ℓ ∈ closedCone H) : Realization where
  V := Quot (H.ContractLink (zeroEdges H ℓ))
  E := β
  graph := H.contract (zeroEdges H ℓ)
  length e := if he : e ∈ E(H) then ℓ ⟨e, he⟩ else 0
  finite_vertexSet := hV.image _
  finite_edgeSet := hE.subset Set.sdiff_subset
  length_pos e he := by
    obtain ⟨he₁, he₂⟩ := he
    show 0 < if he : e ∈ E(H) then ℓ ⟨e, he⟩ else 0
    rw [dite_eq_left (show e ∈ E(H) from he₁)]
    exact lt_of_le_of_ne (hℓ.1 _) fun h ↦ he₂ ⟨he₁, h.symm⟩

/-- DV19, §1.4, after Def. 7: "Given a metric graph `𝐆`, by Lemma 5 and 6 there is a point in
`M_g^trop` corresponding to a graph `𝐇` that is equivalent to `𝐆` under tropical modification."
Every connected realization of genus `g ≥ 2` is equivalent under isometry and tropical
modification to `(H, ℓ)` for a connected trivalent `H` of genus `g` and some `ℓ ∈ C̄_H`. -/
theorem Realization.exists_trivalent_tropEquiv (Γ : Realization) (hΓ : Γ.graph.Connected)
    (hg : 2 ≤ Γ.genus) :
    ∃ (α β : Type) (H : Graph α β) (hV : V(H).Finite) (hE : E(H).Finite) (ℓ : E(H) → ℝ)
      (hℓ : ℓ ∈ closedCone H), H.Connected ∧ (∀ x ∈ V(H), H.degree x = 3) ∧
      H.genus = Γ.genus ∧ Γ.TropEquiv (Realization.ofClosedCone H hV hE hℓ) := by
  classical
  have : Finite V(Γ.graph) := Γ.finite_vertexSet.to_subtype
  have : Finite E(Γ.graph) := Γ.finite_edgeSet.to_subtype
  have hg' : 2 ≤ Γ.graph.genus := hg
  have hc₀ := connected_combinatorialType hΓ hg'
  have hgen₀ := genus_combinatorialType hΓ (by omega : 1 ≤ Γ.graph.genus)
  obtain ⟨α, β, H, S, hV, hE, hH, hSE, hgH, h3, ⟨ι⟩⟩ :=
    exists_trivalent_contract_subset (DV19.combinatorialType Γ.graph) hc₀ (by omega)
      fun x hx ↦ three_le_degree_combinatorialType hΓ hg' hx
  -- lengths `0` on `S` and the chain lengths elsewhere
  have hmemC : ∀ e ∈ E(H), e ∉ S → e ∈ E(H.contract S) := fun e he heS ↦ by
    rw [edgeSet_contract]
    exact ⟨he, heS⟩
  let ℓ : E(H) → ℝ := fun e ↦ if he : e.val ∈ S then 0 else
    chainLength Γ.length (ι.edgeEquiv ⟨e.val, hmemC e.val e.prop he⟩).val
  have hpos : ∀ (e : β) (he : e ∈ E(H)) (heS : e ∉ S), 0 < ℓ ⟨e, he⟩ := fun e he heS ↦ by
    simp only [ℓ, heS, ↓reduceDIte]
    exact Γ.combinatorialType.length_pos _ (ι.edgeEquiv _).prop
  have hzero : zeroEdges H ℓ = S := by
    ext e
    constructor
    · rintro ⟨he, h0⟩
      by_contra heS
      exact (hpos e he heS).ne' h0
    · intro heS
      exact ⟨hSE heS, by simp only [ℓ, heS, ↓reduceDIte]⟩
  have hℓC : ℓ ∈ closedCone H := by
    refine ⟨fun e ↦ ?_, ?_⟩
    · by_cases heS : e.val ∈ S
      · simp only [ℓ, heS, ↓reduceDIte, le_refl]
      · exact (hpos e.val e.prop heS).le
    · rw [hzero, ← ι.genus_eq, hgH]
  -- `(H, ℓ)` is `(H(Γ), ℓ_H)` through `ι`
  have key : ∀ T, T = S → IsLengthIso (DV19.combinatorialType Γ.graph) (chainLength Γ.length)
      (H.contract T) (fun e ↦ if he : e ∈ E(H) then ℓ ⟨e, he⟩ else 0) := by
    intro T hT
    rw [hT]
    refine ⟨ι.symm, fun h ↦ ?_⟩
    obtain ⟨he, heS⟩ : (ι.symm.edgeEquiv h).val ∈ E(H) \ S :=
      (Set.ext_iff.mp edgeSet_contract _).mp (ι.symm.edgeEquiv h).prop
    have hsub : (⟨(ι.symm.edgeEquiv h).val, hmemC _ he heS⟩ : E(H.contract S)) =
        ι.symm.edgeEquiv h := Subtype.ext rfl
    simp only [he, ↓reduceDIte, ℓ, heS, hsub, Iso.edgeEquiv_apply_symm_edgeEquiv]
  refine ⟨α, β, H, hV, hE, ℓ, hℓC, hH, h3, hgH.trans hgen₀, ?_⟩
  exact (Realization.tropEquiv_combinatorialType Γ hΓ hg).trans _ _ _
    (.rel _ _ (.isometry (.iso (key _ hzero))))

end DV19

namespace DV19

variable {α β α' β' : Type} {H : Graph α β} {H' : Graph α' β'}

/-- An edge of `H` is in `zeroEdges H ℓ` exactly when its length is zero. -/
@[simp]
theorem mem_zeroEdges_iff {ℓ : E(H) → ℝ} (e : E(H)) : e.val ∈ zeroEdges H ℓ ↔ ℓ e = 0 :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨e.prop, h⟩⟩

/-- An isomorphism `f : H ≅ H'` matches the edges of length zero of `y` with those of
`y ∘ f⁻¹`. -/
theorem mem_zeroEdges_iff_of_iso (f : H.Iso H') (y : E(H) → ℝ) (e : E(H)) :
    e.val ∈ zeroEdges H y ↔
      (f.edgeEquiv e).val ∈ zeroEdges H' (fun h ↦ y (f.edgeEquiv.symm h)) := by
  rw [DV19.mem_zeroEdges_iff, DV19.mem_zeroEdges_iff, Equiv.symm_apply_apply]

/-- DV19, §1.4: the closed cone is invariant under isomorphism: `y ∈ C̄_H` carried along
`f : H ≅ H'` lies in `C̄_{H'}`. -/
theorem closedCone_iso (f : H.Iso H') {y : E(H) → ℝ} (hy : y ∈ closedCone H) :
    (fun h ↦ y (f.edgeEquiv.symm h)) ∈ closedCone H' :=
  ⟨fun h ↦ hy.1 _, by
    rw [(f.contract (mem_zeroEdges_iff_of_iso f y)).genus_eq, hy.2, f.genus_eq]⟩

open scoped Classical in
/-- The length of an edge `e` of `H` in the metric graph `(H, ℓ)` of `ℓ ∈ C̄_H` is `ℓ e`. -/
theorem Realization.length_ofClosedCone (H : Graph α β) (hV : V(H).Finite) (hE : E(H).Finite)
    {ℓ : E(H) → ℝ} (hℓ : ℓ ∈ closedCone H) (e : E(H)) :
    (Realization.ofClosedCone H hV hE hℓ).length e.val = ℓ e := by
  change (if he : e.val ∈ E(H) then ℓ ⟨e.val, he⟩ else 0) = ℓ e
  simp only [e.prop, ↓reduceDIte]

/-- DV19, §1.4: the metric graph `(H, y)` of a point of the closed cone, carried along
`f : H ≅ H'`, is isomorphic (with its lengths) to `(H', y ∘ f⁻¹)`. -/
theorem isLengthIso_ofClosedCone (f : H.Iso H') (hV : V(H).Finite) (hE : E(H).Finite)
    (hV' : V(H').Finite) (hE' : E(H').Finite) {y : E(H) → ℝ} (hy : y ∈ closedCone H) :
    IsLengthIso (Realization.ofClosedCone H hV hE hy).graph
      (Realization.ofClosedCone H hV hE hy).length
      (Realization.ofClosedCone H' hV' hE' (closedCone_iso f hy)).graph
      (Realization.ofClosedCone H' hV' hE' (closedCone_iso f hy)).length := by
  refine ⟨f.contract (mem_zeroEdges_iff_of_iso f y), fun e ↦ ?_⟩
  have h₁ := Realization.length_ofClosedCone H' hV' hE' (closedCone_iso f hy)
    (f.edgeEquiv (ofContractEdge e))
  simp only [Equiv.symm_apply_apply] at h₁
  exact h₁.trans (Realization.length_ofClosedCone H hV hE hy (ofContractEdge e)).symm

end DV19
