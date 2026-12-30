/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.Dangling
public import DV19.Gluing.Basic
public import DV19.Morphism.Basic
public import DV19.Background.CombinatorialType
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Sanity examples for the core definitions

For each core definition: an example where it holds and one where it fails, on small concrete
graphs taken from the paper where possible.

* The *tripod* `tripod`: one trivalent vertex `0` joined to three leaves `1, 2, 3`. It is the
  base tree of DV19's Figure `fig-gluing` (L734), and it is a tree of genus 0.
* `thetaDatum` (DV19, Figure `fig-gluing`, left): the gluing datum of degree 2 over the tripod
  that glues the two sheets at each leaf and nowhere else. Its graph `W/∼` is the theta graph
  with each edge subdivided once.
* The gluing relations of Figure `fig-gluing`, right: both sheets glued at the trivalent vertex
  and along its three edges. They fail the Riemann–Hurwitz condition.
-/

@[expose] public section

open Graph

namespace DV19.CoreSanity

/-! ### The tripod -/

/-- The tripod: vertices `Fin 4`, edges `Fin 3`; the edge `t` joins the centre `0` to the leaf
`t.succ`. -/
def tripod : Graph (Fin 4) (Fin 3) where
  vertexSet := Set.univ
  IsLink t x y := (x = 0 ∧ y = t.succ) ∨ (x = t.succ ∧ y = 0)
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro t x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

@[simp]
theorem tripod_isLink {t : Fin 3} {x y : Fin 4} :
    tripod.IsLink t x y ↔ (x = 0 ∧ y = t.succ) ∨ (x = t.succ ∧ y = 0) := Iff.rfl

@[simp]
theorem vertexSet_tripod : V(tripod) = Set.univ := rfl

@[simp]
theorem edgeSet_tripod : E(tripod) = Set.univ := by
  ext t
  simp only [Set.mem_univ, iff_true]
  exact ⟨0, t.succ, Or.inl ⟨rfl, rfl⟩⟩

theorem tripod_inc {t : Fin 3} {x : Fin 4} : tripod.Inc t x ↔ x = 0 ∨ x = t.succ := by
  constructor
  · rintro ⟨y, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨t.succ, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩

instance : tripod.Loopless where
  not_isLoopAt t x h := by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Fin.succ_ne_zero t (h₂.symm.trans h₁)
    · exact Fin.succ_ne_zero t (h₁.symm.trans h₂)

/-- The tripod is a tree (DV19's "connected, genus 0"). -/
theorem tripod_isTree : tripod.IsTree := by
  rw [isTree_iff_connected_and_genus_eq_zero]
  refine ⟨connected_iff_forall_reachable.mpr ⟨⟨0, trivial⟩, ?_⟩, ?_⟩
  · have h0 : ∀ x : Fin 4, tripod.Reachable 0 x := by
      intro x
      by_cases hx : x = 0
      · exact hx ▸ Reachable.refl (Set.mem_univ _)
      · obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr hx
        exact IsLink.reachable (e := t) (Or.inl ⟨rfl, rfl⟩)
    exact fun x y _ _ ↦ (h0 x).symm.trans (h0 y)
  · simp [genus_def, Set.ncard_univ]

/-- The centre of the tripod is trivalent. -/
theorem tripod_degree_zero : tripod.degree 0 = 3 := by
  rw [degree_eq_incidenceCount, incidenceCount_def]
  have : tripod.incidenceSet 0 = Set.univ := by
    ext t
    simp [incidenceSet, tripod_inc]
  simp [this, Set.ncard_univ]

/-- A leaf of the tripod is monovalent. -/
theorem tripod_degree_succ (s : Fin 3) : tripod.degree s.succ = 1 := by
  rw [degree_eq_incidenceCount, incidenceCount_def]
  have : tripod.incidenceSet s.succ = {s} := by
    ext t
    simp [incidenceSet, tripod_inc, Fin.succ_ne_zero, eq_comm]
  simp [this]

/-- Fails: the theta graph (three parallel edges) is connected but has genus 2, so it is not a
tree. -/
example : ¬ (banana (0 : ℕ) 1 ({0, 1, 2} : Set ℕ)).IsTree := by
  have : Finite V(banana (0 : ℕ) 1 ({0, 1, 2} : Set ℕ)) := by
    simp only [vertexSet_banana]; infer_instance
  have : Finite E(banana (0 : ℕ) 1 ({0, 1, 2} : Set ℕ)) := by
    simp only [edgeSet_banana]; infer_instance
  rw [isTree_iff_connected_and_genus_eq_zero]
  rintro ⟨-, h⟩
  simp [genus_def, Set.ncard_insert_of_notMem] at h

/-! ### The theta gluing datum (DV19, Figure `fig-gluing`, left) -/

/-- The gluing relations above the vertices: none at the centre (`⊥`), both sheets glued at a
leaf (`⊤`). -/
def thetaV (x : Fin 4) : Setoid (Fin 2) where
  r i j := x ≠ 0 ∨ i = j
  iseqv := ⟨fun _ ↦ Or.inr rfl, fun h ↦ h.imp id Eq.symm, fun h₁ h₂ ↦ by
    rcases h₁ with h | rfl
    · exact Or.inl h
    · exact h₂⟩

theorem thetaV_apply {x : Fin 4} {i j : Fin 2} : thetaV x i j ↔ x ≠ 0 ∨ i = j := Iff.rfl

theorem thetaV_zero : thetaV 0 = ⊥ := by
  ext i j
  rw [Setoid.bot_def]
  simp [thetaV_apply]

theorem thetaV_succ (s : Fin 3) : thetaV s.succ = ⊤ := by
  ext i j
  rw [Setoid.top_def]
  simp [thetaV_apply, Fin.succ_ne_zero]

/-- The elementary connectedness steps of the theta datum. -/
abbrev thetaStep := GluingStep tripod (d := 2) (fun v ↦ thetaV v.val) (fun _ ↦ ⊥)

/-- The vertex `x` of `W = tripod × [2]` on sheet `i`. -/
abbrev wV (x : Fin 4) (i : Fin 2) : (V(tripod) ⊕ E(tripod)) × Fin 2 :=
  (.inl ⟨x, Set.mem_univ _⟩, i)

/-- The edge `t` of `W = tripod × [2]` on sheet `i`. -/
abbrev wE (t : Fin 3) (i : Fin 2) : (V(tripod) ⊕ E(tripod)) × Fin 2 :=
  (.inr ⟨t, by simp⟩, i)

theorem theta_leaf_glue (s : Fin 3) (i j : Fin 2) :
    Relation.EqvGen thetaStep (wV s.succ i) (wV s.succ j) :=
  .rel _ _ ⟨rfl, thetaV_apply.mpr (Or.inl (Fin.succ_ne_zero s))⟩

theorem theta_edge_leaf (t : Fin 3) (i : Fin 2) :
    Relation.EqvGen thetaStep (wE t i) (wV t.succ i) :=
  .rel _ _ ⟨tripod_inc.mpr (Or.inr rfl), rfl⟩

theorem theta_edge_centre (t : Fin 3) (i : Fin 2) :
    Relation.EqvGen thetaStep (wE t i) (wV 0 i) :=
  .rel _ _ ⟨tripod_inc.mpr (Or.inl rfl), rfl⟩

theorem theta_centre_base (i : Fin 2) : Relation.EqvGen thetaStep (wV 0 i) (wV 1 0) :=
  ((theta_edge_centre 0 i).symm).trans _ _ _ ((theta_edge_leaf 0 i).trans _ _ _
    (theta_leaf_glue 0 i 0))

theorem theta_toBase (p : (V(tripod) ⊕ E(tripod)) × Fin 2) :
    Relation.EqvGen thetaStep p (wV 1 0) := by
  rcases p with ⟨⟨v, hv⟩ | ⟨t, ht⟩, i⟩
  · by_cases h : v = 0
    · subst h
      exact theta_centre_base i
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr h
      exact ((theta_edge_leaf s i).symm).trans _ _ _
        ((theta_edge_centre s i).trans _ _ _ (theta_centre_base i))
  · exact (theta_edge_centre t i).trans _ _ _ (theta_centre_base i)

/-- The Riemann–Hurwitz sum at the centre of the tripod when every term is `1`: it is `3`. -/
theorem tripod_rhSum_zero {f : E(tripod) → ℕ} (hf : ∀ t, f t = 1) :
    ∑ᶠ (t : E(tripod)) (_ : tripod.Inc t.val (0 : Fin 4)), f t = 3 := by
  classical
  have hterm : ∀ t : E(tripod), (∑ᶠ (_ : tripod.Inc t.val (0 : Fin 4)), f t) = 1 := by
    intro t
    rw [finsum_eq_if]
    simp [tripod_inc, hf]
  have : Fintype E(tripod) := Fintype.ofFinite _
  rw [finsum_congr hterm, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, edgeSet_tripod,
    Set.ncard_univ]
  simp

/-- DV19, Figure `fig-gluing`, left: the gluing datum of degree 2 over the tripod, gluing the two
sheets at each leaf. Its graph `W/∼` is the theta graph with every edge subdivided. -/
def thetaDatum : GluingDatum tripod 2 where
  vertexRel v := thetaV v.val
  edgeRel _ := ⊥
  isTree := tripod_isTree
  finite_vertexSet := Set.toFinite _
  finite_edgeSet := Set.toFinite _
  pos := by decide
  refinement _ _ _ := bot_le
  connectedness p q := (theta_toBase p).trans _ _ _ (theta_toBase q).symm
  rh := by
    rintro ⟨v, -⟩ i
    by_cases h : v = 0
    · subst h
      have hA : {j | thetaV 0 i j} = {i} := by
        ext j
        simp [thetaV_apply, eq_comm]
      have hsum := tripod_rhSum_zero (f := fun t ↦
        (Quotient.mk (⊥ : Setoid (Fin 2)) '' {i}).ncard) (fun _ ↦ by simp)
      simp only [hA, hsum, Set.ncard_singleton, tripod_degree_zero]
      decide
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr h
      have hA : {j | thetaV s.succ i j} = Set.univ := by
        ext j
        simp [thetaV_apply, Fin.succ_ne_zero]
      simp only [hA, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
        tripod_degree_succ]
      omega

/-! ### The Riemann–Hurwitz failure of Figure `fig-gluing`, right -/

/-- DV19, Figure `fig-gluing`, right: both sheets glued at the trivalent vertex and along all
three of its edges. The class `A = {1, 2}` meets each edge in one class, and
`(1 + 1 + 1) - 2 = 1 < 2 = |A| · (3 - 2)`: no gluing datum has these relations. -/
example : ¬ ∃ M : GluingDatum tripod 2,
    M.vertexRel ⟨0, Set.mem_univ _⟩ = ⊤ ∧ ∀ t, M.edgeRel t = ⊤ := by
  rintro ⟨M, hv, he⟩
  have hA : {j | M.vertexRel ⟨0, Set.mem_univ _⟩ 0 j} = Set.univ := by
    refine Set.eq_univ_of_forall fun j ↦ ?_
    rw [Set.mem_ofPred_eq, hv, Setoid.top_def]
    trivial
  have hone (t : E(tripod)) : (Quotient.mk (M.edgeRel t) '' Set.univ).ncard = 1 := by
    rw [Set.ncard_eq_one]
    refine ⟨Quotient.mk (M.edgeRel t) 0, ?_⟩
    ext x
    refine Quotient.inductionOn x fun j ↦ ?_
    have hj : M.edgeRel t j 0 := by
      rw [he, Setoid.top_def]
      trivial
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ Quotient.sound hj, fun _ ↦ ⟨j, rfl⟩⟩
  have hsum := tripod_rhSum_zero hone
  have h := M.rh ⟨0, Set.mem_univ _⟩ 0
  rw [hA] at h
  dsimp only at h
  rw [hsum, tripod_degree_zero, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

/-! ### A DT-morphism of degree 2 (DV19, Def. 10) -/

/-- The digon: vertices `0, 1` joined by the two parallel edges `0, 1`; genus 1. -/
local notation "digon" => banana (0 : ℕ) 1 ({0, 1} : Set ℕ)

/-- The segment: vertices `0, 1` joined by the edge `0`; a tree. -/
local notation "segment" => banana (0 : ℕ) 1 ({0} : Set ℕ)

instance : (digon).Loopless := ⟨fun _ _ h ↦ by simp [banana_isLoopAt] at h⟩

instance : (segment).Loopless := ⟨fun _ _ h ↦ by simp [banana_isLoopAt] at h⟩

theorem mem_vertexSet_banana_zero_one {F : Set ℕ} {a : ℕ} (ha : a ∈ V(banana (0 : ℕ) 1 F)) :
    a = 0 ∨ a = 1 := by
  simpa using ha

theorem incidenceCount_banana_zero_one {F : Set ℕ} {a : ℕ} (ha : a ∈ V(banana (0 : ℕ) 1 F)) :
    (banana (0 : ℕ) 1 F).incidenceCount a = F.ncard := by
  rcases mem_vertexSet_banana_zero_one ha with rfl | rfl
  · exact incidenceCount_banana_left _ _ _
  · rw [banana_comm]
    exact incidenceCount_banana_left _ _ _

theorem digon_degree {a : ℕ} (ha : a ∈ V(digon)) : (digon).degree a = 2 := by
  rw [degree_eq_incidenceCount, incidenceCount_banana_zero_one ha, Set.ncard_pair (by decide)]

theorem segment_degree {a : ℕ} (ha : a ∈ V(segment)) : (segment).degree a = 1 := by
  rw [degree_eq_incidenceCount, incidenceCount_banana_zero_one ha, Set.ncard_singleton]

/-- Every edge of the segment is the edge `0`. -/
theorem segment_edge_eq (e e' : E(segment)) : e = e' := by
  obtain ⟨e, he⟩ := e
  obtain ⟨e', he'⟩ := e'
  simp only [edgeSet_banana, Set.mem_singleton_iff] at he he'
  subst he he'
  rfl

/-- In the digon every edge meets every vertex and maps to the edge of the segment, so a
balancing sum of `1`s is `2`. -/
theorem digon_balancing_sum {a : ℕ} (ha : a ∈ V(digon)) (f : E(digon) → E(segment))
    (e' : E(segment)) :
    ∑ᶠ (e : E(digon)) (_ : (digon).Inc e.val a ∧ f e = e'), (1 : ℕ) = 2 := by
  classical
  have hterm (e : E(digon)) :
      (∑ᶠ (_ : (digon).Inc e.val a ∧ f e = e'), (1 : ℕ)) = 1 := by
    rw [finsum_eq_if, ite_eq_left_iff]
    intro h
    exact absurd ⟨banana_inc.mpr ⟨e.prop, mem_vertexSet_banana_zero_one ha⟩,
      segment_edge_eq _ _⟩ h
  rw [finsum_congr hterm, finsum_set_coe_eq_finsum_mem (f := fun _ ↦ (1 : ℕ)), finsum_one,
    edgeSet_banana, Set.ncard_pair (by decide)]

/-- DV19, Def. 10: the digon double-covers the segment. Each vertex has index `2` and each edge
index `1`; the balancing sum at each vertex is `1 + 1 = 2`, and `r_φ = 0 - (1 - 2) · 2 = 2`. -/
def digonCover : DTMorphism (digon) (segment) where
  vertexMap A := ⟨A.val, A.prop⟩
  edgeMap _ := ⟨0, by simp⟩
  map_isLink _ _ _ h := ⟨rfl, h.2⟩
  vertexIndex _ := 2
  edgeIndex _ := 1
  vertexIndex_pos _ := by decide
  edgeIndex_pos _ := by decide
  balancing A e' _ := (digon_balancing_sum A.prop _ e').symm
  rh A := by
    rw [digon_degree A.prop, segment_degree A.prop]
    decide

theorem digonCover_r (A : V(digon)) : digonCover.r A = 2 := by
  rw [DTMorphism.r, digon_degree A.prop, segment_degree (digonCover.vertexMap A).prop]
  rfl

/-- The digon cover has degree 2: above each vertex of the segment lies one vertex of index 2. -/
theorem digonCover_hasDegree : digonCover.HasDegree 2 := by
  classical
  intro v
  have hv : v.val ∈ V(digon) := by simpa using v.prop
  rw [DTMorphism.degreeAt, finsum_eq_single _ ⟨v.val, hv⟩ fun A hA ↦ ?_]
  · have hm : digonCover.vertexMap ⟨v.val, hv⟩ = v := Subtype.ext rfl
    rw [finsum_eq_if, ite_eq_left hm]
    rfl
  · rw [finsum_eq_if, ite_eq_right_iff]
    exact fun h ↦ absurd (Subtype.ext (congrArg Subtype.val h)) hA

/-- Fails: with every index `1`, balancing fails on the digon, since two edges sit above the
one edge of the segment. -/
example : ¬ ∃ φ : DTMorphism (digon) (segment),
    (∀ A, φ.vertexIndex A = 1) ∧ ∀ e, φ.edgeIndex e = 1 := by
  rintro ⟨φ, hV, hE⟩
  let A : V(digon) := ⟨0, by simp⟩
  let e₀ : E(digon) := ⟨0, by simp⟩
  have hinc : (segment).Inc (φ.edgeMap e₀).val (φ.vertexMap A).val :=
    banana_inc.mpr ⟨(φ.edgeMap e₀).prop, mem_vertexSet_banana_zero_one (φ.vertexMap A).prop⟩
  have h := φ.balancing A _ hinc
  simp only [hV, hE] at h
  rw [digon_balancing_sum A.prop φ.edgeMap _] at h
  exact absurd h (by decide)

/-! ### Dangling parts: the theta graph with a tail (DV19, Def. 4 and §1.3) -/

/-- The theta graph with a tail: the edges `0, 1, 2` join the vertices `0` and `1`, and the edge
`3` joins `1` to the leaf `2`. Its genus is 2, its dangling part is the edge `3` and the vertex
`2`, `G̃` is the theta graph and `H = G̃`. -/
def thetaTail : Graph ℕ ℕ where
  vertexSet := {0, 1, 2}
  IsLink e x y :=
    (e ≤ 2 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨ (e = 3 ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)))
  isLink_symm _ _ := ⟨fun _ _ h ↦ by omega⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h₁ h₂
    omega
  left_mem_of_isLink := by
    intro e x y h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

theorem thetaTail_isLink {e x y : ℕ} : thetaTail.IsLink e x y ↔
    (e ≤ 2 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
      (e = 3 ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1))) := Iff.rfl

@[simp]
theorem vertexSet_thetaTail : V(thetaTail) = {0, 1, 2} := rfl

instance : Finite V(thetaTail) := inferInstanceAs (Finite ({0, 1, 2} : Set ℕ))

theorem thetaTail_inc {e x : ℕ} :
    thetaTail.Inc e x ↔ (e ≤ 2 ∧ (x = 0 ∨ x = 1)) ∨ (e = 3 ∧ (x = 1 ∨ x = 2)) := by
  constructor
  · rintro ⟨y, h⟩
    rw [thetaTail_isLink] at h
    omega
  · intro h
    rcases h with ⟨he, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact ⟨1, thetaTail_isLink.mpr (by omega)⟩
    · exact ⟨0, thetaTail_isLink.mpr (by omega)⟩
    · exact ⟨2, thetaTail_isLink.mpr (by omega)⟩
    · exact ⟨1, thetaTail_isLink.mpr (by omega)⟩

theorem thetaTail_connected : thetaTail.Connected := by
  have h1 : ∀ x ∈ V(thetaTail), thetaTail.Reachable 1 x := by
    intro x hx
    simp only [vertexSet_thetaTail, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact IsLink.reachable (e := 0) (thetaTail_isLink.mpr (by omega))
    · exact Reachable.refl (by simp)
    · exact IsLink.reachable (e := 3) (thetaTail_isLink.mpr (by omega))
  exact connected_iff_forall_reachable.mpr ⟨⟨0, by simp⟩, fun x y hx hy ↦
    (h1 x hx).symm.trans (h1 y hy)⟩

/-- After deleting the tail, the leaf `2` is a component by itself. -/
theorem thetaTail_leaf_isConnectedComponentOf :
    (noEdge {2} ℕ).IsConnectedComponentOf (thetaTail.deleteEdges {3}) := by
  have hc : noEdge {2} ℕ ≤c thetaTail.deleteEdges {3} := by
    refine ⟨⟨noEdge_le_iff.mpr (by simp), fun e x y h hx hy ↦ ?_⟩, fun e x h hx ↦ ?_⟩
    · simp only [deleteEdges_isLink, thetaTail_isLink, Set.mem_singleton_iff] at h
      have hx : x = 2 := hx
      have hy : y = 2 := hy
      omega
    · simp only [deleteEdges_inc, thetaTail_inc, Set.mem_singleton_iff] at h
      have hx : x = 2 := hx
      omega
  refine isConnectedComponentOf_iff.mpr ⟨hc, ⟨2, rfl⟩, fun K _ hne hle ↦ ?_⟩
  refine Graph.ext ((hne.subset_singleton_iff).mp (by simpa using hle.vertexSet_mono))
    fun e x y ↦ ⟨fun h ↦ IsLink.mono hle h, fun h ↦ by simp at h⟩

/-- DV19, Def. 4: the tail is a dangling edge. -/
theorem thetaTail_isDanglingEdge_three : thetaTail.IsDanglingEdge 3 := by
  have hlink : thetaTail.IsLink 3 2 1 := thetaTail_isLink.mpr (by omega)
  have hb : thetaTail.IsBridge 3 := isBridge_iff_exists_not_reachable_deleteEdges.mpr
    ⟨2, 1, hlink, fun hr ↦ by
      simpa using thetaTail_leaf_isConnectedComponentOf.isClosedSubgraph.mem_vertexSet_of_reachable
        (x := 2) rfl hr⟩
  refine ⟨hlink.edge_mem, ?_, ⟨_, thetaTail_leaf_isConnectedComponentOf⟩,
    thetaTail_leaf_isConnectedComponentOf.connected, isForest_noEdge _⟩
  rw [hb.componentCount_deleteEdges, componentCount_eq_one_iff.mpr thetaTail_connected]

/-- DV19, Def. 4: an edge of the theta part is not dangling; deleting it leaves `G` connected. -/
theorem thetaTail_not_isDanglingEdge {e : ℕ} (he : e ≤ 2) : ¬ thetaTail.IsDanglingEdge e := by
  rintro ⟨-, h, -⟩
  have hlink : thetaTail.IsLink e 0 1 := thetaTail_isLink.mpr (by omega)
  obtain ⟨f, hf₁, hf₂⟩ : ∃ f, f ≤ 2 ∧ f ≠ e := by
    by_cases h0 : e = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  have hf : (thetaTail.deleteEdges {e}).IsLink f 0 1 :=
    ⟨thetaTail_isLink.mpr (by omega), by simpa using hf₂⟩
  have hnb : ¬ thetaTail.IsBridge e := fun hb ↦ hb.not_reachable_deleteEdges hlink hf.reachable
  rw [componentCount_deleteEdges_of_not_isBridge hnb,
    componentCount_eq_one_iff.mpr thetaTail_connected] at h
  exact absurd h (by decide)

/-- DV19, Def. 4: the leaf is a dangling vertex. -/
theorem thetaTail_isDanglingVertex_two : thetaTail.IsDanglingVertex 2 := by
  refine ⟨by simp, fun e he ↦ ?_⟩
  obtain rfl : e = 3 := by
    rw [thetaTail_inc] at he
    omega
  exact thetaTail_isDanglingEdge_three

/-- DV19, Def. 4: a vertex of the theta part is not dangling. -/
theorem thetaTail_not_isDanglingVertex_zero : ¬ thetaTail.IsDanglingVertex 0 :=
  fun h ↦ thetaTail_not_isDanglingEdge (Nat.zero_le 2) (h.2 0 (thetaTail_inc.mpr (by omega)))

/-! ### `G̃` and the combinatorial type of the theta graph with a tail (DV19, §1.3) -/

local notation "theta" => banana (0 : ℕ) 1 ({0, 1, 2} : Set ℕ)

instance : (theta).Loopless := ⟨fun _ _ h ↦ by simp [banana_isLoopAt] at h⟩

theorem thetaTail_edge_le {e : ℕ} (he : e ∈ E(thetaTail)) : e ≤ 3 := by
  obtain ⟨x, y, h⟩ := he
  omega

theorem thetaTail_isDanglingEdge_iff {e : ℕ} : thetaTail.IsDanglingEdge e ↔ e = 3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ thetaTail_isDanglingEdge_three⟩
  have := thetaTail_edge_le h.1
  by_contra hne
  exact thetaTail_not_isDanglingEdge (by omega) h

theorem thetaTail_isDanglingVertex_iff {x : ℕ} : thetaTail.IsDanglingVertex x ↔ x = 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ thetaTail_isDanglingVertex_two⟩
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by simpa using h.1
  by_contra hne
  exact thetaTail_not_isDanglingEdge (Nat.zero_le 2) (h.2 0 (thetaTail_inc.mpr (by omega)))

/-- DV19, §1.2: deleting the dangling tail of the theta graph with a tail leaves the theta graph. -/
theorem thetaTail_deleteDangling : thetaTail.deleteDangling = theta := by
  have hE : {e | thetaTail.IsDanglingEdge e} = {3} :=
    Set.ext fun _ ↦ thetaTail_isDanglingEdge_iff
  have hV : {x | thetaTail.IsDanglingVertex x} = {2} :=
    Set.ext fun _ ↦ thetaTail_isDanglingVertex_iff
  rw [deleteDangling, hE, hV]
  refine Graph.ext ?_ fun e x y ↦ ?_
  · ext x
    simp only [vertexSet_deleteVerts, vertexSet_deleteEdges, vertexSet_thetaTail,
      vertexSet_banana, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · simp only [deleteVerts_isLink, deleteEdges_isLink, thetaTail_isLink, banana_isLink,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- The non-dangling valency (DV19, L818) of a vertex of the theta part is 3. -/
example : thetaTail.ndDegree 0 = 3 := by
  rw [ndDegree, thetaTail_deleteDangling, incidenceCount_banana_left]
  simp [Set.ncard_insert_of_notMem]

/-- The non-dangling valency of the dangling vertex is 0. -/
example : thetaTail.ndDegree 2 = 0 := by
  have h : (theta).incidenceSet 2 = ∅ := by
    ext e
    simp [incidenceSet, banana_inc]
  rw [ndDegree, thetaTail_deleteDangling, incidenceCount_def, h, Set.ncard_empty]

theorem theta_degree {x : ℕ} (hx : x ∈ V(theta)) : (theta).degree x = 3 := by
  rw [degree_eq_incidenceCount, incidenceCount_banana_zero_one hx]
  simp [Set.ncard_insert_of_notMem]

/-- DV19, §1.3: the essential vertices of the theta graph with a tail are the two trivalent
vertices `0, 1`; the leaf `2` is dangling. -/
theorem thetaTail_essentialVertices : DV19.essentialVertices thetaTail = {0, 1} := by
  ext x
  simp only [DV19.essentialVertices, thetaTail_deleteDangling]
  refine ⟨fun ⟨hx, _⟩ ↦ by simpa using hx, fun hx ↦ ⟨by simpa using hx, ?_⟩⟩
  rw [theta_degree (by simpa using hx)]
  decide

/-- No two edges of `G̃` meet at a divalent vertex, so each chain is a single edge. -/
theorem thetaTail_chain {e : ℕ} (he : e ≤ 2) : DV19.chain thetaTail e = {e} := by
  have hstep : ∀ f g, ¬ DV19.ChainStep thetaTail f g := by
    rintro f g ⟨x, h2, hf, -⟩
    rw [thetaTail_deleteDangling] at h2 hf
    rw [theta_degree hf.vertex_mem] at h2
    exact absurd h2 (by decide)
  have heq : ∀ f g, Relation.EqvGen (DV19.ChainStep thetaTail) f g → f = g := by
    intro f g h
    induction h with
    | rel _ _ h => exact absurd h (hstep _ _)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  ext f
  simp only [DV19.chain, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, h⟩ ↦ (heq _ _ h).symm, fun h ↦ ⟨?_, h ▸ Relation.EqvGen.refl _⟩⟩
  rw [thetaTail_deleteDangling, h, edgeSet_banana]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- The ends of the chain `{e}` are the two essential vertices, each once. -/
theorem thetaTail_chainEnds {e : ℕ} (he : e ≤ 2) : DV19.chainEnds thetaTail {e} = {0, 1} := by
  have hinc : ∀ x, (theta).incMult e x = if x = 0 ∨ x = 1 then 1 else 0 := by
    intro x
    have hl : ¬ (theta).IsLoopAt e x := fun h ↦ by simp at h
    simp only [incMult, hl, ↓reduceIte, banana_inc, Set.mem_insert_iff, Set.mem_singleton_iff]
    congr 1
    simp only [eq_iff_iff, and_iff_right_iff_imp]
    intro
    omega
  rw [DV19.chainEnds, finsum_mem_singleton, thetaTail_essentialVertices,
    finsum_mem_pair (by decide), thetaTail_deleteDangling, hinc, hinc]
  rfl

/-- DV19, §1.3: in the combinatorial type `H` of the theta graph with a tail, each edge `{e}` of
the theta part links `0` and `1`. -/
example : (DV19.combinatorialType thetaTail).IsLink {0} 0 1 := by
  refine ⟨⟨0, ?_, (thetaTail_chain (by decide)).symm⟩, ?_, ?_, thetaTail_chainEnds (by decide)⟩
  · rw [thetaTail_deleteDangling]
    simp
  · simp [thetaTail_essentialVertices]
  · simp [thetaTail_essentialVertices]

/-- Fails: the dangling leaf `2` is not a vertex of `H`. -/
example : 2 ∉ V(DV19.combinatorialType thetaTail) := by
  simp [thetaTail_essentialVertices]

end DV19.CoreSanity
