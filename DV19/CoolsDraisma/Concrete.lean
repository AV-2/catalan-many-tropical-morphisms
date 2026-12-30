/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.OfEnds
public import DV19.Background.DanglingCount
public import DV19.Background.ChainLabel
public import DV19.Background.DanglingIso
public import DV19.CoolsDraisma.GenusTwo

/-!
# Concrete DT-morphisms, checked by `decide`

For [CD18]'s small explicit constructions (CoolsDraisma/GenusThreeConcrete) every graph is an
`ofEnds` graph on a finite type (ForMathlib/Graph/OfEnds), and every property needed for
`DV19.CoolsDraisma.HasFullDimensionalMorphism` is reduced to a decidable statement about the lists
of ends:
* `DV19.DTMorphism.IsDTData`, `DV19.DTMorphism.ofData`: the DT-morphism (Def. 10) from its data;
* `DV19.deleteDangling_ofEnds_eq`: `G̃` by counting (Background/DanglingCount);
* `DV19.IsLabelData`, `DV19.exists_iso_of_isLabelData`: the combinatorial type from a labelling
  certificate (Background/ChainLabel), with "one chain per label" witnessed by `next` pointers;
* `DV19.hasFullDimensionalMorphism_ofEnds`: full rank from a triangular pattern of nonzero entries
  of `A_φ` (`Matrix.rank_eq_card_height_of_triangular`).
`DV19.CoolsDraisma.HasFullDimensionalMorphism.of_iso` moves the result along an isomorphism.
-/

@[expose] public section

open Graph Finset

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [DecidableEq α'] [DecidableEq β']

/-- The valency in `ofEnds` as a decidable count. -/
def endsDegree (ends : β → α × α) (x : α) : ℕ :=
  ∑ e : β, ((if (ends e).1 = x then 1 else 0) + if (ends e).2 = x then 1 else 0)

/-- The checks for a DT-morphism between `ofEnds` graphs, all decidable: a homomorphism on ends,
positive indices, balancing as `Finset` sums and the RH-condition with valencies by counting. -/
def IsDTData [Fintype β'] (eG : β → α × α) (eT : β' → α' × α') (fV : α → α') (fE : β → β')
    (mV : α → ℕ) (mE : β → ℕ) : Prop :=
  (∀ f, (fV (eG f).1 = (eT (fE f)).1 ∧ fV (eG f).2 = (eT (fE f)).2) ∨
      (fV (eG f).1 = (eT (fE f)).2 ∧ fV (eG f).2 = (eT (fE f)).1)) ∧
  (∀ x, 0 < mV x) ∧ (∀ f, 0 < mE f) ∧
  (∀ x t, (fV x = (eT t).1 ∨ fV x = (eT t).2) →
    mV x = ∑ f ∈ univ.filter (fun f ↦ (x = (eG f).1 ∨ x = (eG f).2) ∧ fE f = t), mE f) ∧
  (∀ x, (0 : ℤ) ≤ ((endsDegree eG x : ℤ) - 2) - ((endsDegree eT (fV x) : ℤ) - 2) * mV x)

instance [Fintype α'] [Fintype β'] (eG : β → α × α) (eT : β' → α' × α') (fV : α → α')
    (fE : β → β') (mV : α → ℕ) (mE : β → ℕ) : Decidable (IsDTData eG eT fV fE mV mE) := by
  unfold IsDTData
  infer_instance

omit [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β'] in
/-- A conditional `finsum` over the subtype of a set that is everything, as a `Finset` sum. -/
theorem finsum_subtype_univ_cond {M : Type*} [AddCommMonoid M] {S : Set β} (hS : ∀ x, x ∈ S)
    (P : β → Prop) [DecidablePred P] (g : β → M) :
    ∑ᶠ (x : S) (_ : P x.val), g x.val = ∑ x ∈ univ.filter P, g x := by
  classical
  rw [finsum_congr fun x ↦ finsum_eq_if, finsum_eq_sum_of_fintype, Finset.sum_filter]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hS) _ _ fun _ ↦ rfl

variable [Fintype α'] [Fintype β'] {eG : β → α × α} {eT : β' → α' × α'} {fV : α → α'}
  {fE : β → β'} {mV : α → ℕ} {mE : β → ℕ}

/-- The DT-morphism given by checked data (`DV19.DTMorphism.IsDTData`). -/
def ofData [(ofEnds eG).Loopless] [(ofEnds eT).Loopless] (h : IsDTData eG eT fV fE mV mE) :
    DTMorphism (ofEnds eG) (ofEnds eT) where
  vertexMap x := ⟨fV x.val, Set.mem_univ _⟩
  edgeMap f := ⟨fE f.val, by simp⟩
  map_isLink f x y hl := by
    change (ofEnds eT).IsLink (fE f.val) (fV x.val) (fV y.val)
    rw [ofEnds_isLink]
    rw [ofEnds_isLink] at hl
    rcases hl with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases h.1 f.val with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [hx, hy] <;> tauto
  vertexIndex x := mV x.val
  edgeIndex f := mE f.val
  vertexIndex_pos x := h.2.1 _
  edgeIndex_pos f := h.2.2.1 _
  balancing A e' he' := by
    rw [ofEnds_inc] at he'
    rw [h.2.2.2.1 A.val e'.val he']
    have : ∀ f : E(ofEnds eG), ((ofEnds eG).Inc f.val A.val ∧
        (⟨fE f.val, by simp⟩ : E(ofEnds eT)) = e') ↔
        ((A.val = (eG f.val).1 ∨ A.val = (eG f.val).2) ∧ fE f.val = e'.val) := fun f ↦ by
      rw [ofEnds_inc, Subtype.ext_iff]
    simp only [this]
    exact (finsum_subtype_univ_cond (fun f ↦ by simp) _ mE).symm
  rh A := by
    change (0 : ℤ) ≤ ((ofEnds eG).degree A.val - 2) -
      ((ofEnds eT).degree (fV A.val) - 2) * mV A.val
    rw [degree_ofEnds, degree_ofEnds]
    exact h.2.2.2.2 A.val

omit [DecidableEq β] [Fintype α'] in
theorem ofData_hasDegree [(ofEnds eG).Loopless] [(ofEnds eT).Loopless]
    (h : IsDTData eG eT fV fE mV mE) {k : ℕ}
    (hk : ∀ v : α', ∑ x ∈ univ.filter (fun x ↦ fV x = v), mV x = k) : (ofData h).HasDegree k := by
  intro v
  rw [degreeAt]
  have : ∀ A : V(ofEnds eG), (ofData h).vertexMap A = v ↔ fV A.val = v.val := fun A ↦
    Subtype.ext_iff
  simp only [this]
  exact (finsum_subtype_univ_cond (fun x ↦ Set.mem_univ x) _ mV).trans (hk v.val)

end DTMorphism

section Label

variable {α β α₀ β₀ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [Fintype α₀] [Fintype β₀] [DecidableEq α₀] [DecidableEq β₀]

/-- The edges of `ofEnds eG` with both ends in `S`. -/
abbrev KEdge (eG : β → α × α) (S : Finset α) (f : β) : Prop := (eG f).1 ∈ S ∧ (eG f).2 ∈ S

/-- An edge of `ofEnds eG` with both ends in `S`, at `x`. -/
abbrev KInc (eG : β → α × α) (S : Finset α) (f : β) (x : α) : Prop :=
  (x = (eG f).1 ∨ x = (eG f).2) ∧ KEdge eG S f

/-- The number of edges with both ends in `S` at `x`. -/
abbrev KDeg (eG : β → α × α) (S : Finset α) (x : α) : ℕ :=
  (univ.filter fun f ↦ KInc eG S f x).card

/-- Decidable data for `DV19.isoCombinatorialTypeOfLab` when `G = ofEnds eG` and
`G̃ = G.induce S`: `σ` is a bijection onto the vertices of `S` of valency `≠ 2`; labels are
constant across divalent vertices; following `next` from an edge reaches the representative of its
label through divalent vertices; and the multiplicities match those of `ofEnds eM`. -/
def IsLabelData (eG : β → α × α) (eM : β₀ → α₀ × α₀) (S : Finset α) (σ : α₀ → α)
    (lab : β → β₀) (next : β → β) (rep : β₀ → β) (N : ℕ) : Prop :=
  (∀ a, σ a ∈ S ∧ KDeg eG S (σ a) ≠ 2) ∧ (∀ a b, σ a = σ b → a = b) ∧
  (∀ x ∈ S, KDeg eG S x ≠ 2 → ∃ a, σ a = x) ∧
  (∀ f g x, x ∈ S → KDeg eG S x = 2 → KInc eG S f x → KInc eG S g x → lab f = lab g) ∧
  (∀ e, KEdge eG S (rep e) ∧ lab (rep e) = e ∧ next (rep e) = rep e) ∧
  (∀ f, KEdge eG S f → KEdge eG S (next f) ∧ lab (next f) = lab f ∧
    (f ≠ rep (lab f) → ∃ x ∈ S, KDeg eG S x = 2 ∧ KInc eG S f x ∧ KInc eG S (next f) x)) ∧
  (∀ f, KEdge eG S f → next^[N] f = rep (lab f)) ∧
  (∀ e a, ∑ f ∈ univ.filter (fun f ↦ KEdge eG S f ∧ lab f = e),
    ((if (eG f).1 = σ a then 1 else 0) + if (eG f).2 = σ a then 1 else 0) =
      (if (eM e).1 = a then 1 else 0) + if (eM e).2 = a then 1 else 0)

-- The conjunction of eight decidable clauses exceeds the default instance size.
set_option synthInstance.maxSize 2048 in
instance (eG : β → α × α) (eM : β₀ → α₀ × α₀) (S : Finset α) (σ : α₀ → α) (lab : β → β₀)
    (next : β → β) (rep : β₀ → β) (N : ℕ) :
    Decidable (IsLabelData eG eM S σ lab next rep N) := by
  unfold IsLabelData
  infer_instance

variable {eG : β → α × α} {eM : β₀ → α₀ × α₀} {S : Finset α} {σ : α₀ → α} {lab : β → β₀}
  {next : β → β} {rep : β₀ → β} {N : ℕ}

omit [Fintype α] [DecidableEq β] [Fintype α₀] [Fintype β₀] in
/-- The combinatorial type of a concrete graph, from checked labelling data. -/
theorem exists_iso_of_isLabelData [Finite α] (hl : ∀ f, (eG f).1 ≠ (eG f).2)
    (hD : (ofEnds eG).deleteDangling = (ofEnds eG).induce ↑S)
    (h : IsLabelData eG eM S σ lab next rep N) :
    ∃ ι : (ofEnds eM).Iso (combinatorialType (ofEnds eG)), ∀ e,
      (ι.edgeEquiv e).val = {f | f ∈ E((ofEnds eG).deleteDangling) ∧ lab f = e.val} := by
  obtain ⟨hσ₁, hσ₂, hσ₃, hst, hrep, hnext, hN, hm⟩ := h
  have hE : ∀ f, f ∈ E((ofEnds eG).deleteDangling) ↔ KEdge eG S f := fun f ↦ by
    rw [hD, edgeSet_induce_ofEnds]
    rfl
  have hI : ∀ f x, (ofEnds eG).deleteDangling.Inc f x ↔ KInc eG S f x := fun f x ↦ by
    rw [hD, induce_ofEnds_inc]
  have hDeg : ∀ x, (ofEnds eG).deleteDangling.degree x = KDeg eG S x := fun x ↦ by
    rw [hD, degree_induce_ofEnds hl]
  have hV : ∀ x, x ∈ V((ofEnds eG).deleteDangling) ↔ x ∈ S := fun x ↦ by
    rw [hD, vertexSet_induce, Finset.mem_coe]
  have hess : ∀ x, x ∈ essentialVertices (ofEnds eG) ↔ x ∈ S ∧ KDeg eG S x ≠ 2 := fun x ↦ by
    rw [essentialVertices, Set.mem_ofPred_eq, hV, hDeg]
  have hstep : ∀ f g, ChainStep (ofEnds eG) f g → lab f = lab g := by
    rintro f g ⟨x, hx2, hfx, hgx⟩
    rw [hDeg] at hx2
    rw [hI] at hfx hgx
    have hxS : x ∈ S := by
      rcases hfx with ⟨rfl | rfl, h1, h2⟩
      exacts [h1, h2]
    exact hst f g x hxS hx2 hfx hgx
  have hiter : ∀ k f, KEdge eG S f → Relation.EqvGen (ChainStep (ofEnds eG)) f (next^[k] f) ∧
      KEdge eG S (next^[k] f) ∧ lab (next^[k] f) = lab f := by
    intro k
    induction k with
    | zero => exact fun f hf ↦ ⟨Relation.EqvGen.refl _, hf, rfl⟩
    | succ k ih =>
      intro f hf
      obtain ⟨h1, h2, h3⟩ := ih f hf
      rw [Function.iterate_succ_apply']
      obtain ⟨n1, n2, n3⟩ := hnext _ h2
      refine ⟨h1.trans _ _ _ ?_, n1, n2.trans h3⟩
      by_cases hr : next^[k] f = rep (lab (next^[k] f))
      · rw [hr, (hrep _).2.2]
        exact Relation.EqvGen.refl _
      · obtain ⟨x, hxS, hx2, hfx, hgx⟩ := n3 hr
        exact Relation.EqvGen.rel _ _ ⟨x, (hDeg x).trans hx2, (hI _ x).mpr hfx, (hI _ x).mpr hgx⟩
  have hconn : ∀ f ∈ E((ofEnds eG).deleteDangling), ∀ g ∈ E((ofEnds eG).deleteDangling),
      lab f = lab g → Relation.EqvGen (ChainStep (ofEnds eG)) f g := by
    intro f hf g hg hfg
    rw [hE] at hf hg
    have h1 := (hiter N f hf).1
    have h2 := (hiter N g hg).1
    rw [hN f hf] at h1
    rw [hN g hg, ← hfg] at h2
    exact h1.trans _ _ _ h2.symm
  have hbij : Set.BijOn σ V(ofEnds eM) (essentialVertices (ofEnds eG)) := by
    refine ⟨fun a _ ↦ (hess _).mpr (hσ₁ a), fun a _ b _ hab ↦ hσ₂ a b hab, fun x hx ↦ ?_⟩
    obtain ⟨a, ha⟩ := hσ₃ x ((hess x).mp hx).1 ((hess x).mp hx).2
    exact ⟨a, Set.mem_univ _, ha⟩
  have hmult : ∀ e ∈ E(ofEnds eM), ∀ a ∈ V(ofEnds eM),
      ∑ᶠ f ∈ {f | f ∈ E((ofEnds eG).deleteDangling) ∧ lab f = e},
        (ofEnds eG).deleteDangling.incMult f (σ a) = (ofEnds eM).incMult e a := by
    intro e _ a _
    rw [incMult_ofEnds, ← hm e a, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    have hset : (Set.toFinite {f | f ∈ E((ofEnds eG).deleteDangling) ∧ lab f = e}).toFinset =
        univ.filter fun f ↦ KEdge eG S f ∧ lab f = e := by
      ext f
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
      rw [hE]
    rw [hset]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [hD, incMult_induce_ofEnds (mem_filter.mp hf).2.1]
  exact ⟨isoCombinatorialTypeOfLab (fun _ _ ↦ by simp) hstep hconn hbij hmult, fun _ ↦ rfl⟩

omit [DecidableEq β] [Fintype α₀] [Fintype β₀] [DecidableEq α₀] [DecidableEq β₀] in
/-- `G̃` of a concrete graph by counting (`DV19.deleteDangling_eq_of_le`): the part on `S` has all
valencies at least 2 and the genus of `G`, which is at least 1. -/
theorem deleteDangling_ofEnds_eq (hl : ∀ f, (eG f).1 ≠ (eG f).2) (hG : (ofEnds eG).Connected)
    (hg : Fintype.card α ≤ Fintype.card β) (hS : S.Nonempty) (h2 : ∀ x ∈ S, 2 ≤ KDeg eG S x)
    (hc : ((univ.filter fun f ↦ (eG f).1 ∈ S ∧ (eG f).2 ∈ S).card : ℤ) - S.card =
      (Fintype.card β : ℤ) - Fintype.card α) :
    (ofEnds eG).deleteDangling = (ofEnds eG).induce ↑S := by
  have := ofEnds_loopless hl
  refine deleteDangling_eq_of_le hG (by rw [genus_ofEnds]; omega)
    (induce_le fun _ _ ↦ Set.mem_univ _) (by simpa using hS) (fun x hx ↦ ?_) ?_
  · rw [degree_induce_ofEnds hl]
    exact h2 x hx
  · rw [genus_induce_ofEnds, genus_ofEnds]
    omega

end Label

section FullDim

variable {α β α' β' α₀ β₀ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [Fintype α'] [Fintype β'] [DecidableEq α'] [DecidableEq β']
  [Fintype α₀] [Fintype β₀] [DecidableEq α₀] [DecidableEq β₀]
  {eG : β → α × α} {eT : β' → α' × α'} {eM : β₀ → α₀ × α₀} {fV : α → α'} {fE : β → β'}
  {mV : α → ℕ} {mE : β → ℕ} {S : Finset α} {σ : α₀ → α} {lab : β → β₀} {next : β → β}
  {rep : β₀ → β} {N : ℕ}

omit [DecidableEq β] [Fintype α'] [Fintype α₀] in
/-- [CD18], for concrete data: a checked DT-morphism between `ofEnds` graphs, with `G̃` on `S`,
a labelling certificate for `ofEnds eM`, and a triangular pattern of nonzero entries in `A_φ`
(row `e` has its pivot column `c e`, rows ordered by `r`), shows that `ofEnds eM` has a
full-dimensional morphism. -/
theorem hasFullDimensionalMorphism_ofEnds [Finite α'] (hl : ∀ f, (eG f).1 ≠ (eG f).2)
    (hlT : ∀ t, (eT t).1 ≠ (eT t).2) (h : DTMorphism.IsDTData eG eT fV fE mV mE) {k : ℕ}
    (hk : ∀ v, ∑ x ∈ univ.filter (fun x ↦ fV x = v), mV x = k) (hG : (ofEnds eG).Connected)
    (hT : (ofEnds eT).IsTree) (hD : (ofEnds eG).deleteDangling = (ofEnds eG).induce ↑S)
    (hL : IsLabelData eG eM S σ lab next rep N) (r : β₀ → ℕ) (hr : Function.Injective r)
    (c : β₀ → β') (hdiag : ∀ e, ∃ f, KEdge eG S f ∧ lab f = e ∧ fE f = c e)
    (hlow : ∀ e e', r e < r e' → ∀ f, KEdge eG S f → lab f = e' → fE f ≠ c e)
    (hE : (Fintype.card β₀ : ℤ) = 3 * (ofEnds eM).genus - 3) :
    CoolsDraisma.HasFullDimensionalMorphism (ofEnds eM) k := by
  classical
  have := ofEnds_loopless hl
  have := ofEnds_loopless hlT
  obtain ⟨ι, hι⟩ := exists_iso_of_isLabelData hl hD hL
  let φ := DTMorphism.ofData h
  have : Fintype E(ofEnds eT) := Fintype.ofFinite _
  refine ⟨α, β, α', β', ofEnds eG, ofEnds eT, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, φ, hT, hG, DTMorphism.ofData_hasDegree h hk,
    ⟨ι⟩, ?_⟩
  have : Fintype E(combinatorialType (ofEnds eG)) := Fintype.ofEquiv _ ι.edgeEquiv
  let _ : LinearOrder E(ofEnds eM) := LinearOrder.lift' (fun e ↦ r e.val)
    fun a b hab ↦ Subtype.ext (hr hab)
  have hent : ∀ (i : E(ofEnds eM)) (t : β'), φ.edgeLengthMatrix (ι.edgeEquiv i) ⟨t, by simp⟩ ≠ 0 ↔
      ∃ f, KEdge eG S f ∧ lab f = i.val ∧ fE f = t := by
    intro i t
    rw [DTMorphism.edgeLengthMatrix_ne_zero_iff, hι]
    constructor
    · rintro ⟨f, ⟨hf, hfl⟩, hft⟩
      rw [hD, edgeSet_induce_ofEnds] at hf
      exact ⟨f.val, hf, hfl, congrArg Subtype.val hft⟩
    · rintro ⟨f, hf, hfl, hft⟩
      refine ⟨⟨f, by simp⟩, ⟨?_, hfl⟩, Subtype.ext hft⟩
      rw [hD, edgeSet_induce_ofEnds]
      exact hf
  have hrank := Matrix.rank_eq_card_height_of_triangular
    (φ.edgeLengthMatrix.submatrix ι.edgeEquiv id) (fun e ↦ ⟨c e.val, by simp⟩) ?_ ?_
  · rw [φ.finrank_span_cone_eq_rank, ← Matrix.rank_submatrix _ ι.edgeEquiv (Equiv.refl _)]
    change ((Matrix.submatrix φ.edgeLengthMatrix ι.edgeEquiv id).rank : ℤ) = _
    rw [hrank, ← hE, Fintype.card_congr (Equiv.subtypeUnivEquiv fun e ↦ by simp)]
  · exact fun i ↦ (hent i _).mpr (hdiag i.val)
  · intro i j hij
    by_contra hne
    obtain ⟨f, hf, hfl, hft⟩ := (hent j _).mp hne
    exact hlow i.val j.val hij f hf hfl hft

end FullDim


namespace CoolsDraisma

/-- `DV19.CoolsDraisma.HasFullDimensionalMorphism` is invariant under isomorphism. -/
theorem HasFullDimensionalMorphism.of_iso {α β α₀ β₀ : Type} {H : Graph α β} {H' : Graph α₀ β₀}
    (ι : H.Iso H') {k : ℕ} (h : HasFullDimensionalMorphism H' k) :
    HasFullDimensionalMorphism H k := by
  obtain ⟨α', β', α'', β'', G, T, hG, hT, h1, h2, h3, h4, φ, hTt, hGc, hk, ⟨κ⟩, hd⟩ := h
  exact ⟨α', β', α'', β'', G, T, hG, hT, h1, h2, h3, h4, φ, hTt, hGc, hk, ⟨ι.trans κ⟩,
    by rw [hd, ι.genus_eq]⟩

end CoolsDraisma

end DV19
