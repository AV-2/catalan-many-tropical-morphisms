/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Morphism.Cone
public import DV19.ForMathlib.Graph.Forest
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

/-!
# Local properties of DT-morphisms to trees

DV19, §3.3. The paper states these for a gluing datum `M = (T, d, ∼)` and its DT-morphism
`φ = φ_M : G → T`; by Lemma 46 every DT-morphism to a tree is isomorphic to some `φ_M`, so we
state them for a DT-morphism `φ : G → T` to a tree. "`M` is change-minimal" is
`M.toDTMorphism.IsChangeMinimal`, and so on. In the paper's notation `|A| = m_φ(A)` and
`|e| = m_φ(e)` (the class `[x, k]` is a subset of `[d]` of that size).

An edge `h` of `H(φ)` is a chain of edges of `G` (`DV19.combinatorialType`): it *passes through*
an edge `e` of `G` if `e ∈ h`, *over* an edge `t` of `T` if some `e ∈ h` maps to `t`, and *above*
a vertex `v` of `T` if some `e ∈ h` has an end above `v`.

## Main definitions

* `Graph.ndEdges G x`: the non-dangling edges at `x`, the paper's `E_nd(x)`.
* Def. 47: `DV19.DTMorphism.IsChangeMinimalAt`, `NoReturnAt`, `PassOnceAt`.
* Def. 48: `DV19.DTMorphism.IsChangeMinimal`, `DanglingNoGlue`, `NoReturn`, `PassOnce`.

## Main statements

Lemma 50 (zero change) and its case Lemma 25, Remark 51 (change-minimal leaves), Lemmas 52–55,
Corollary 56,
Proposition 57 (local properties, five cases), Corollary 58 (image of a path), Lemmas 59 and 60,
Proposition 61 (the edge-length map is local).
-/

@[expose] public section

open Graph

namespace Graph

variable {α β : Type*} (G : Graph α β)

/-- DV19, §3.3. The *non-dangling edges* at `x`, the paper's `E_nd(x)`, as a set of edges of `G`.
Its size is `G.ndDegree x` when `G` is loopless. -/
def ndEdges (x : α) : Set E(G) :=
  {e | G.Inc e.val x ∧ ¬ G.IsDanglingEdge e.val}

variable {G}

/-- The non-dangling valency counts the non-dangling edges at `x`: an edge of `G̃` at `x` is a
non-dangling edge of `G`, and a non-dangling edge has no dangling end. -/
theorem ndDegree_eq_ncard_ndEdges (x : α) : G.ndDegree x = (G.ndEdges x).ncard := by
  have h : Subtype.val '' G.ndEdges x = G.deleteDangling.incidenceSet x := by
    ext e
    simp only [ndEdges, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨⟨-, y, hl⟩, hnd⟩
      exact ⟨y, deleteDangling_isLink.mpr ⟨hl, hnd, fun hx ↦ hnd (hx.2 e hl.inc_left),
        fun hy ↦ hnd (hy.2 e hl.inc_right)⟩⟩
    · rintro ⟨y, hl⟩
      obtain ⟨hl, hnd, -, -⟩ := deleteDangling_isLink.mp hl
      exact ⟨⟨hl.edge_mem, y, hl⟩, hnd⟩
  rw [ndDegree, incidenceCount_def, ← h, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- A vertex of valency 1 in a loopless graph has exactly one edge. -/
theorem exists_inc_iff_of_degree_eq_one [G.Loopless] {x : α} (hx : G.degree x = 1) :
    ∃ t : E(G), ∀ s : E(G), G.Inc s.val x ↔ s = t := by
  rw [degree_eq_incidenceCount, incidenceCount_def, Set.ncard_eq_one] at hx
  obtain ⟨t, ht⟩ := hx
  have hmem : ∀ s, G.Inc s x ↔ s = t := fun s ↦ by
    rw [← Set.mem_singleton_iff, ← ht]
    exact Iff.rfl
  exact ⟨⟨t, Inc.edge_mem ((hmem t).mpr rfl)⟩, fun s ↦ (hmem s.val).trans
    ⟨fun h ↦ Subtype.ext h, fun h ↦ h ▸ rfl⟩⟩

/-- A vertex of valency 2 in a loopless graph has exactly two edges. -/
theorem exists_inc_iff_of_degree_eq_two [G.Loopless] {x : α} (hx : G.degree x = 2) :
    ∃ t₁ t₂ : E(G), t₁ ≠ t₂ ∧ ∀ s : E(G), G.Inc s.val x ↔ s = t₁ ∨ s = t₂ := by
  rw [degree_eq_incidenceCount, incidenceCount_def, Set.ncard_eq_two] at hx
  obtain ⟨a, b, hab, ht⟩ := hx
  have hmem : ∀ s, G.Inc s x ↔ s = a ∨ s = b := fun s ↦
    (Set.ext_iff.mp ht s).trans (by simp)
  refine ⟨⟨a, Inc.edge_mem ((hmem a).mpr (.inl rfl))⟩, ⟨b, Inc.edge_mem ((hmem b).mpr (.inr rfl))⟩,
    fun h ↦ hab (congrArg Subtype.val h), fun s ↦ (hmem s.val).trans ?_⟩
  simp [Subtype.ext_iff]

/-- A set of edges at `x` has at most `val x` elements. -/
theorem card_le_degree [G.Loopless] [Finite E(G)] {x : α} (s : Finset E(G))
    (hs : ∀ e ∈ s, G.Inc e.val x) : s.card ≤ G.degree x := by
  classical
  have := Fintype.ofFinite E(G)
  rw [degree_eq_incidenceCount, incidenceCount_eq_card_filter]
  exact Finset.card_le_card fun e he ↦ by simpa using hs e he

end Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T)

/-! ### Passing over edges and above vertices -/

/-- The edge `h` of `H(φ)` passes over the edge `t` of `T`: some edge of `G` in `h` maps to `t`. -/
def PassesOver (h : E(combinatorialType G)) (t : E(T)) : Prop :=
  ∃ e : E(G), e.val ∈ h.val ∧ φ.edgeMap e = t

/-- The edge `h` of `H(φ)` passes above the vertex `v` of `T`: some edge of `G` in `h` has an end
above `v`. -/
def PassesAbove (h : E(combinatorialType G)) (v : V(T)) : Prop :=
  ∃ e : E(G), e.val ∈ h.val ∧ ∃ A : V(G), φ.vertexMap A = v ∧ G.Inc e.val A.val

/-! ### Definitions 47 and 48 -/

/-- DV19, Def. 47. A vertex `v` of `T` is *change-minimal* if `ch v + val v = 3`. -/
def IsChangeMinimalAt (v : V(T)) : Prop :=
  φ.change v + T.degree v.val = 3

/-- DV19, Def. 47. A vertex `A` of `G` satisfies *no-return* if at least two non-dangling edges
at `A` lie above different edges of `T`: `|φ(E_nd(A))| ≥ 2`. -/
def NoReturnAt (A : V(G)) : Prop :=
  2 ≤ (φ.edgeMap '' G.ndEdges A.val).ncard

/-- DV19, Def. 47. An edge `h` of `H(φ)` satisfies *pass-once* if `φ` is injective on the edges of
`h` whose image is not incident to a leaf of `T`. -/
def PassOnceAt (h : E(combinatorialType G)) : Prop :=
  Set.InjOn φ.edgeMap
    {e : E(G) | e.val ∈ h.val ∧ ∀ v : V(T), T.Inc (φ.edgeMap e).val v.val → T.degree v.val ≠ 1}

/-- DV19, Def. 48. `φ` is *change-minimal* if every vertex of `T` is. -/
def IsChangeMinimal : Prop :=
  ∀ v, φ.IsChangeMinimalAt v

/-- DV19, Def. 48. *Dangling-no-glue*: every dangling vertex and every dangling edge of `G` has
index 1 (`|[x, k]| = 1` for dangling `[x, k]`). -/
def DanglingNoGlue : Prop :=
  (∀ A : V(G), G.IsDanglingVertex A.val → φ.vertexIndex A = 1) ∧
    ∀ e : E(G), G.IsDanglingEdge e.val → φ.edgeIndex e = 1

/-- DV19, Def. 48. *No-return*: every non-dangling vertex `A` of `G` with `φ(A)` not monovalent
satisfies no-return. -/
def NoReturn : Prop :=
  ∀ A : V(G), ¬ G.IsDanglingVertex A.val → T.degree (φ.vertexMap A).val ≠ 1 → φ.NoReturnAt A

/-- DV19, Def. 48. *Pass-once*: every edge of `H(φ)` satisfies pass-once. -/
def PassOnce : Prop :=
  ∀ h, φ.PassOnceAt h

/-! ### Statements

The paper's standing assumptions: `G` is finite and connected, `T` is a finite tree. -/

variable [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)]

omit [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)] in
/-- Full rank means that the columns of `A_φ` are linearly independent. -/
theorem HasFullRank.linearIndependent [Fintype E(T)] (hfr : φ.HasFullRank) :
    LinearIndependent ℝ φ.edgeLengthMatrix.col :=
  linearIndependent_iff_card_eq_finrank_span.mpr (by
    rw [Set.finrank, Matrix.finrank_span_range_col]
    exact hfr.symm)

omit [Finite V(G)] [Finite V(T)] in
open Finset in
/-- DV19, Lemma 54 (nd. `r_φ` formula), at one vertex: if the dangling edges at `A` have index 1,
then `r_φ(A) = nd(A) - 2 + 2|A| - (|e₁| + … + |e_r|)`, the sum over the non-dangling edges at
`A`. -/
theorem r_eq_of_forall_inc_isDanglingEdge (A : V(G))
    (hd : ∀ e : E(G), G.Inc e.val A.val → G.IsDanglingEdge e.val → φ.edgeIndex e = 1) :
    φ.r A = (G.ndDegree A.val : ℤ) - 2 + 2 * φ.vertexIndex A -
      ∑ᶠ (e : E(G)) (_ : e ∈ G.ndEdges A.val), (φ.edgeIndex e : ℤ) := by
  classical
  have := Fintype.ofFinite E(G)
  set s : Finset E(G) := {e | G.Inc e.val A.val}
  set n : Finset E(G) := {e | e ∈ G.ndEdges A.val}
  have hn : s.filter (fun e ↦ ¬ G.IsDanglingEdge e.val) = n := by
    ext e
    simp only [n, s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  -- The dangling edges at `A` have index 1 and contribute nothing.
  have hd' : ∑ e ∈ s.filter (fun e ↦ G.IsDanglingEdge e.val), ((φ.edgeIndex e : ℤ) - 1) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by
      obtain ⟨he₁, he₂⟩ := Finset.mem_filter.mp he
      rw [hd e (by simpa [s] using he₁) he₂]
      simp
  have hcard : (G.ndDegree A.val : ℤ) = n.card := by
    rw [ndDegree_eq_ncard_ndEdges, show G.ndEdges A.val = (n : Set E(G)) by
        ext; simp [n],
      Set.ncard_coe_finset]
  rw [φ.r_eq A, finsum_cond_eq_sum_of_cond_iff _ (t := s) (by simp [s]),
    finsum_cond_eq_sum_of_cond_iff _ (t := n) (by simp [n]),
    ← Finset.sum_filter_add_sum_filter_not s (fun e ↦ G.IsDanglingEdge e.val), hd', hn, hcard,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

omit [Finite V(G)] [Finite V(T)] in
/-- If `r_φ(A) = 0`, `nd(A) = 2` and the dangling edges at `A` have index 1, then both
non-dangling edges at `A` have index `|A|` (the first step of the proof of DV19, Lemma 50). -/
theorem edgeIndex_eq_vertexIndex_of_r_eq_zero {A : V(G)} (hr : φ.r A = 0)
    (hnd : G.ndDegree A.val = 2)
    (hd : ∀ e : E(G), G.Inc e.val A.val → G.IsDanglingEdge e.val → φ.edgeIndex e = 1) :
    ∀ e ∈ G.ndEdges A.val, φ.edgeIndex e = φ.vertexIndex A := by
  have h2 := φ.r_eq_of_forall_inc_isDanglingEdge A hd
  rw [ndDegree_eq_ncard_ndEdges, Set.ncard_eq_two] at hnd
  obtain ⟨e₁, e₂, hne, h12⟩ := hnd
  rw [hr, h12, finsum_mem_pair hne, ndDegree_eq_ncard_ndEdges, h12, Set.ncard_pair hne] at h2
  have hi₁ := φ.edgeIndex_le_vertexIndex (show e₁ ∈ G.ndEdges A.val by rw [h12]; simp).1
  have hi₂ := φ.edgeIndex_le_vertexIndex (show e₂ ∈ G.ndEdges A.val by rw [h12]; simp).1
  intro e he
  rw [h12] at he
  rcases he with rfl | rfl <;> omega

omit [Finite V(G)] [Finite V(T)] [Finite E(T)] in
/-- An edge at `A` of index `|A|` is the only edge at `A` above its image. -/
theorem eq_of_edgeIndex_eq_vertexIndex {A : V(G)} {e f : E(G)} (he : G.Inc e.val A.val)
    (hf : G.Inc f.val A.val) (hef : φ.edgeMap e = φ.edgeMap f)
    (hidx : φ.edgeIndex e = φ.vertexIndex A) : e = f := by
  classical
  have := Fintype.ofFinite E(G)
  by_contra hne
  have hsum := φ.sum_edgeIndex_filter A (φ.map_inc he)
  have hle := Finset.add_le_sum (f := φ.edgeIndex) (fun _ _ ↦ Nat.zero_le _)
    (s := {g : E(G) | G.Inc g.val A.val ∧ φ.edgeMap g = φ.edgeMap e})
    (by simpa using he) (by simpa [hef] using hf) hne
  have := φ.edgeIndex_pos f
  omega

omit [Finite V(T)] [Finite E(T)] in
/-- The common core of DV19, Lemmas 25 and 50, with any common index. Let `t₁, t₂` be edges at
`v`, and `h` an edge of `H(φ)` that passes over no other edge at `v`. If every vertex `A` of `h`
above `v` is divalent in `G̃`, its two non-dangling edges lie above different edges of `T` and
have the same index `κ A`, then `a_{h t₁} = a_{h t₂}`: both equal `∑_A 1 / κ A`. -/
theorem edgeLengthMatrix_apply_eq_of_forall_ndEdges {v : V(T)} {t₁ t₂ : E(T)}
    (ht₁ : T.Inc t₁.val v.val) (ht₂ : T.Inc t₂.val v.val) {h : E(combinatorialType G)}
    (hsub : ∀ e : E(G), e.val ∈ h.val → T.Inc (φ.edgeMap e).val v.val →
      φ.edgeMap e = t₁ ∨ φ.edgeMap e = t₂)
    (hdeg : ∀ A : V(G), φ.vertexMap A = v → (∃ e ∈ h.val, G.Inc e A.val) →
      G.deleteDangling.degree A.val = 2)
    (κ : V(G) → ℕ)
    (hidx : ∀ A : V(G), φ.vertexMap A = v → (∃ e ∈ h.val, G.Inc e A.val) →
      ∀ e ∈ G.ndEdges A.val, φ.edgeIndex e = κ A)
    (hne : ∀ A : V(G), φ.vertexMap A = v → (∃ e ∈ h.val, G.Inc e A.val) →
      ∀ e ∈ G.ndEdges A.val, ∀ e' ∈ G.ndEdges A.val, e ≠ e' → φ.edgeMap e ≠ φ.edgeMap e') :
    φ.edgeLengthMatrix h t₁ = φ.edgeLengthMatrix h t₂ := by
  classical
  have := Fintype.ofFinite E(G)
  have := Fintype.ofFinite V(G)
  -- The edges of `h` are non-dangling edges of `G`.
  have hlink : ∀ {f : β}, f ∈ h.val → ∃ a b, G.deleteDangling.IsLink f a b := fun hf ↦
    exists_isLink_of_mem_edgeSet (mem_edgeSet_deleteDangling_of_mem hf)
  have hfnd : ∀ {f : β}, f ∈ h.val → ¬ G.IsDanglingEdge f := fun hf ↦ by
    obtain ⟨a, b, hab⟩ := hlink hf
    exact (deleteDangling_isLink.mp hab).2.1
  -- The vertices of `h` above `v`.
  let Bs : Finset V(G) := {B | φ.vertexMap B = v ∧ ∃ e ∈ h.val, G.Inc e B.val}
  have hkey : ∀ B ∈ Bs, G.ndDegree B.val = 2 ∧
      (∀ e ∈ G.ndEdges B.val, φ.edgeIndex e = κ B) ∧
      ∀ e : E(G), G.Inc e.val B.val → (e.val ∈ h.val ↔ e ∈ G.ndEdges B.val) := by
    intro B hB
    simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    obtain ⟨hBv, e₀, he₀h, he₀B⟩ := hB
    have hi₀ : G.deleteDangling.Inc e₀ B.val := he₀B.deleteDangling (hfnd he₀h)
    have hdeg' := hdeg B hBv ⟨e₀, he₀h, he₀B⟩
    have hnd : G.ndDegree B.val = 2 := by rwa [ndDegree, ← degree_eq_incidenceCount]
    refine ⟨hnd, hidx B hBv ⟨e₀, he₀h, he₀B⟩, fun e he ↦ ⟨fun heh ↦ ⟨he, hfnd heh⟩, fun hend ↦ ?_⟩⟩
    rw [val_eq_chain_of_mem he₀h]
    exact mem_chain_of_inc hdeg' hi₀ (he.deleteDangling hend.2)
  -- An edge of `h` above an edge `t` at `v` has exactly one end above `v`, of the same index.
  have hI : ∀ t : E(T), T.Inc t.val v.val → ∀ f : E(G), f.val ∈ h.val → φ.edgeMap f = t →
      ∃ B₀ ∈ Bs, Bs.filter (fun B ↦ G.Inc f.val B.val) = {B₀} ∧
        κ B₀ = φ.edgeIndex f := by
    intro t ht f hfh hft
    have main : ∀ (B : V(G)) (z : α), G.IsLink f.val B.val z → φ.vertexMap B = v →
        ∃ B₀ ∈ Bs, Bs.filter (fun B ↦ G.Inc f.val B.val) = {B₀} ∧
          κ B₀ = φ.edgeIndex f := by
      intro B z hBz hBv
      have hB : B ∈ Bs := by
        simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hBv, f.val, hfh, hBz.inc_left⟩
      refine ⟨B, hB, ?_, ((hkey B hB).2.1 f ⟨hBz.inc_left, hfnd hfh⟩).symm⟩
      ext B'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hB', hi⟩ ↦ ?_, fun h' ↦ h' ▸ ⟨hB, hBz.inc_left⟩⟩
      rcases hi.eq_or_eq_of_isLink hBz with h1 | h1
      · exact Subtype.ext h1
      · exfalso
        have hB'v : φ.vertexMap B' = v := by
          simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and] at hB'
          exact hB'.1
        have hl := φ.map_isLink (e := f) (x := B) (y := ⟨z, hBz.right_mem⟩) hBz
        rw [hft, hBv, show (⟨z, hBz.right_mem⟩ : V(G)) = B' from Subtype.ext h1.symm,
          hB'v] at hl
        exact Loopless.not_isLoopAt _ _ hl
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet f.prop
    have hl := φ.map_isLink (e := f) (x := ⟨x, hxy.left_mem⟩) (y := ⟨y, hxy.right_mem⟩) hxy
    rw [hft] at hl
    rcases ht.eq_or_eq_of_isLink hl with h1 | h1
    · exact main ⟨x, hxy.left_mem⟩ y hxy (Subtype.ext h1.symm)
    · exact main ⟨y, hxy.right_mem⟩ x hxy.symm (Subtype.ext h1.symm)
  -- At a vertex of `h` above `v`, exactly one edge of `h` lies above `t₁`, and one above `t₂`.
  let F : E(T) → Finset E(G) := fun t ↦ {f | f.val ∈ h.val ∧ φ.edgeMap f = t}
  have hII : ∀ t, (t = t₁ ∨ t = t₂) → ∀ B ∈ Bs,
      ((F t).filter (fun f ↦ G.Inc f.val B.val)).card = 1 := by
    intro t ht B hB
    obtain ⟨hnd, hidx, hmem⟩ := hkey B hB
    rw [ndDegree_eq_ncard_ndEdges, Set.ncard_eq_two] at hnd
    obtain ⟨e₁, e₂, hne₁₂, h12⟩ := hnd
    have he₁ : e₁ ∈ G.ndEdges B.val := by rw [h12]; simp
    have he₂ : e₂ ∈ G.ndEdges B.val := by rw [h12]; simp
    have hBv : φ.vertexMap B = v := by
      simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      exact hB.1
    have himg : ∀ e ∈ G.ndEdges B.val, φ.edgeMap e = t₁ ∨ φ.edgeMap e = t₂ := fun e he ↦
      hsub e ((hmem e he.1).mpr he) (hBv ▸ φ.map_inc he.1)
    have hBh : ∃ e ∈ h.val, G.Inc e B.val := by
      simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      exact hB.2
    have hφne : φ.edgeMap e₁ ≠ φ.edgeMap e₂ := hne B hBv hBh e₁ he₁ e₂ he₂ hne₁₂
    have hmemF : ∀ f, f ∈ (F t).filter (fun f ↦ G.Inc f.val B.val) ↔
        (f = e₁ ∨ f = e₂) ∧ φ.edgeMap f = t := by
      intro f
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hfh, hft⟩, hfB⟩
        have := (hmem f hfB).mp hfh
        rw [h12] at this
        exact ⟨this, hft⟩
      · rintro ⟨hf, hft⟩
        have hf' : f ∈ G.ndEdges B.val := by rw [h12]; exact hf
        exact ⟨⟨(hmem f hf'.1).mpr hf', hft⟩, hf'.1⟩
    rw [Finset.card_eq_one]
    by_cases h1 : φ.edgeMap e₁ = t
    · refine ⟨e₁, Finset.eq_singleton_iff_unique_mem.mpr ⟨(hmemF e₁).mpr ⟨.inl rfl, h1⟩, ?_⟩⟩
      intro f hf
      obtain ⟨hf | hf, hft⟩ := (hmemF f).mp hf
      · exact hf
      · exact absurd (h1.trans (hf ▸ hft).symm) hφne
    · have h2 : φ.edgeMap e₂ = t := by
        rcases himg e₁ he₁ with h₁ | h₁ <;> rcases himg e₂ he₂ with h₂ | h₂ <;>
          rcases ht with rfl | rfl <;> first | exact h₂ | exact absurd h₁ h1 |
            exact absurd (h₁.trans h₂.symm) hφne
      refine ⟨e₂, Finset.eq_singleton_iff_unique_mem.mpr ⟨(hmemF e₂).mpr ⟨.inr rfl, h2⟩, ?_⟩⟩
      intro f hf
      obtain ⟨hf | hf, hft⟩ := (hmemF f).mp hf
      · exact absurd (hf ▸ hft) h1
      · exact hf
  -- Both columns equal `∑_{B} 1 / κ B`, the sum over the vertices of `h` above `v`.
  have hcol : ∀ t, (t = t₁ ∨ t = t₂) →
      φ.edgeLengthMatrix h t = ∑ B ∈ Bs, (1 : ℝ) / κ B := by
    intro t ht
    have htv : T.Inc t.val v.val := by rcases ht with rfl | rfl <;> assumption
    simp only [edgeLengthMatrix]
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := F t) (by simp [F])]
    calc ∑ f ∈ F t, (1 : ℝ) / φ.edgeIndex f
        = ∑ f ∈ F t, ∑ B ∈ Bs.filter (fun B ↦ G.Inc f.val B.val), (1 : ℝ) / κ B := by
          refine Finset.sum_congr rfl fun f hf ↦ ?_
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          obtain ⟨B₀, -, hfil, hidx⟩ := hI t htv f hf.1 hf.2
          rw [hfil, Finset.sum_singleton, hidx]
      _ = ∑ B ∈ Bs, ∑ f ∈ (F t).filter (fun f ↦ G.Inc f.val B.val),
            (1 : ℝ) / κ B :=
          Finset.sum_comm' fun f B ↦ by simp only [Finset.mem_filter]; tauto
      _ = _ := Finset.sum_congr rfl fun B hB ↦ by rw [Finset.sum_const, hII t ht B hB, one_smul]
  rw [hcol t₁ (.inl rfl), hcol t₂ (.inr rfl)]

omit [Finite V(T)] [Finite E(T)] in
/-- The common core of DV19, Lemmas 25 and 50. Let `t₁, t₂` be edges at `v`, and `h` an edge of
`H(φ)` that passes over no other edge at `v`. If every vertex `A` of `h` above `v` is divalent in
`G̃` and its non-dangling edges have index `|A|`, then `a_{h t₁} = a_{h t₂}`: both equal
`∑_A 1 / |A|`. -/
theorem edgeLengthMatrix_apply_eq_of_forall_degree_eq_two {v : V(T)} {t₁ t₂ : E(T)}
    (ht₁ : T.Inc t₁.val v.val) (ht₂ : T.Inc t₂.val v.val) {h : E(combinatorialType G)}
    (hsub : ∀ e : E(G), e.val ∈ h.val → T.Inc (φ.edgeMap e).val v.val →
      φ.edgeMap e = t₁ ∨ φ.edgeMap e = t₂)
    (hdeg : ∀ A : V(G), φ.vertexMap A = v → (∃ e ∈ h.val, G.Inc e A.val) →
      G.deleteDangling.degree A.val = 2)
    (hidx : ∀ A : V(G), φ.vertexMap A = v → (∃ e ∈ h.val, G.Inc e A.val) →
      ∀ e ∈ G.ndEdges A.val, φ.edgeIndex e = φ.vertexIndex A) :
    φ.edgeLengthMatrix h t₁ = φ.edgeLengthMatrix h t₂ :=
  φ.edgeLengthMatrix_apply_eq_of_forall_ndEdges ht₁ ht₂ hsub hdeg φ.vertexIndex hidx
    fun A hA hAh e he _ he' hee' h' ↦
      hee' (φ.eq_of_edgeIndex_eq_vertexIndex he.1 he'.1 h' (hidx A hA hAh e he))

omit [Finite V(T)] in
/-- DV19, Lemma 50 (zero change). Let `v` be a vertex of `T` with edges `t₁ ≠ t₂`, and `h` an edge
of `H(φ)` that passes over no other edge at `v`. If (a) every vertex of `h` above `v` has
`r_φ = 0`, (b) no end of `h` lies above `v`, and (c) the dangling edges at those vertices have
index 1, then `a_{h t₁} = a_{h t₂}`.

Every use in the paper has `φ(h) ∩ E(v) ⊆ {t₁, t₂}`. -/
theorem edgeLengthMatrix_apply_eq_of_zero_change {v : V(T)}
    {t₁ t₂ : E(T)} (ht₁ : T.Inc t₁.val v.val) (ht₂ : T.Inc t₂.val v.val)
    {h : E(combinatorialType G)}
    (hsub : ∀ e : E(G), e.val ∈ h.val → T.Inc (φ.edgeMap e).val v.val →
      φ.edgeMap e = t₁ ∨ φ.edgeMap e = t₂)
    (ha : ∀ A : V(G), φ.vertexMap A = v → (∃ e ∈ h.val, G.Inc e A.val) → φ.r A = 0)
    (hb : ∀ A : V(G), φ.vertexMap A = v → A.val ∉ chainEnds G h.val)
    (hc : ∀ A : V(G), φ.vertexMap A = v → (∃ e ∈ h.val, G.Inc e A.val) →
      ∀ e : E(G), G.Inc e.val A.val → G.IsDanglingEdge e.val → φ.edgeIndex e = 1) :
    φ.edgeLengthMatrix h t₁ = φ.edgeLengthMatrix h t₂ := by
  classical
  have := Fintype.ofFinite E(G)
  have := Fintype.ofFinite V(G)
  have hfinh : h.val.Finite := (Set.toFinite E(G)).subset fun f hf ↦ by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (mem_edgeSet_deleteDangling_of_mem hf)
    exact (deleteDangling_isLink.mp hab).1.edge_mem
  have hess : (essentialVertices G).Finite := (Set.toFinite V(G)).subset fun x hx ↦ by
    have := hx.1
    rw [vertexSet_deleteDangling] at this
    exact this.1
  -- A vertex of `h` above `v` is not an end of `h`, so it is divalent in `G̃`.
  have hdeg : ∀ A : V(G), φ.vertexMap A = v → (∃ e ∈ h.val, G.Inc e A.val) →
      G.deleteDangling.degree A.val = 2 := by
    rintro A hAv ⟨e₀, he₀h, he₀A⟩
    have hi₀ : G.deleteDangling.Inc e₀ A.val :=
      he₀A.deleteDangling (not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem he₀h))
    by_contra hne2
    exact hb A hAv (mem_chainEnds_of_inc hfinh hess he₀h ⟨hi₀.vertex_mem, hne2⟩ hi₀)
  refine φ.edgeLengthMatrix_apply_eq_of_forall_degree_eq_two ht₁ ht₂ hsub hdeg
    fun A hAv hA ↦ φ.edgeIndex_eq_vertexIndex_of_r_eq_zero (ha A hAv hA) ?_ (hc A hAv hA)
  rw [ndDegree, ← degree_eq_incidenceCount]
  exact hdeg A hAv hA

omit [Finite V(T)] [Finite E(T)] in
/-- DV19, Lemma 25. Let `v` be a divalent vertex of the target with edges `t ≠ t'`. If `ch v = 0`,
the columns of `A_φ` for `t` and `t'` are equal. Every vertex above `v` is then divalent, with one
edge above `t` and one above `t'`, of the same index and in the same chain.

Stated in Morphism/Cone; proved here, as a case of Lemma 50's core
(`edgeLengthMatrix_apply_eq_of_forall_degree_eq_two`). -/
theorem edgeLengthMatrix_apply_eq_of_change_eq_zero (hG : G.Connected) {v : V(T)} {t t' : E(T)}
    (hv : T.degree v.val = 2) (ht : T.Inc t.val v.val) (ht' : T.Inc t'.val v.val) (htt' : t ≠ t')
    (hch : φ.change v = 0) (h : E(combinatorialType G)) :
    φ.edgeLengthMatrix h t = φ.edgeLengthMatrix h t' := by
  classical
  have := Fintype.ofFinite V(G)
  have := Fintype.ofFinite E(G)
  -- The edges at `v` are `t` and `t'`.
  have hsv : ∀ s : E(T), T.Inc s.val v.val → s = t ∨ s = t' := by
    obtain ⟨t₁, t₂, -, h12⟩ := exists_inc_iff_of_degree_eq_two hv
    intro s hs
    rcases (h12 s).mp hs with h1 | h1 <;> rcases (h12 t).mp ht with h2 | h2 <;>
      rcases (h12 t').mp ht' with h3 | h3 <;> subst h1 <;> simp_all
  -- Every vertex above `v` has `r_φ = 0`, hence valency 2.
  have hdeg2 : ∀ A : V(G), φ.vertexMap A = v → G.degree A.val = 2 := by
    intro A hAv
    have hsum : φ.change v = ∑ B ∈ ({B | φ.vertexMap B = v} : Finset V(G)), φ.r B := by
      rw [change, finsum_cond_eq_sum_of_cond_iff _ (t := {B | φ.vertexMap B = v}) (by simp)]
    rw [hsum] at hch
    have hr := (Finset.sum_eq_zero_iff_of_nonneg fun B _ ↦ φ.r_nonneg B).mp hch A (by simp [hAv])
    rw [r, hAv, hv] at hr
    norm_num at hr
    omega
  -- Its two edges lie one above `t` and one above `t'`, both of index `|A|`.
  have hidx : ∀ A : V(G), φ.vertexMap A = v → ∀ e : E(G), G.Inc e.val A.val →
      φ.edgeIndex e = φ.vertexIndex A := by
    intro A hAv e he
    let s : E(T) → Finset E(G) := fun t₀ ↦ {f | G.Inc f.val A.val ∧ φ.edgeMap f = t₀}
    have hsum : ∀ t₀ : E(T), T.Inc t₀.val v.val →
        ∑ f ∈ s t₀, φ.edgeIndex f = φ.vertexIndex A := fun t₀ h₀ ↦
      φ.sum_edgeIndex_filter A (hAv ▸ h₀)
    have hne : ∀ t₀ : E(T), T.Inc t₀.val v.val → (s t₀).Nonempty := fun t₀ h₀ ↦ by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      have := hsum t₀ h₀
      rw [hc, Finset.sum_empty] at this
      exact (φ.vertexIndex_pos A).ne this
    have hcard : (s t).card + (s t').card ≤ 2 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun f hf hf' ↦ htt' ?_)]
      · have h2 := hdeg2 A hAv
        rw [degree_eq_incidenceCount, incidenceCount_eq_card_filter] at h2
        rw [← h2]
        exact Finset.card_le_card fun f hf ↦ by
          simp only [s, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          rcases hf with hf | hf <;> exact hf.1
      · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hf hf'
        exact hf.2.symm.trans hf'.2
    have hone : ∀ t₀ : E(T), (t₀ = t ∨ t₀ = t') → (s t₀).card = 1 := by
      have h1 := (hne t ht).card_pos
      have h2 := (hne t' ht').card_pos
      rintro t₀ (rfl | rfl) <;> omega
    have het : T.Inc (φ.edgeMap e).val v.val := hAv ▸ φ.map_inc he
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp (hone _ (hsv _ het))
    have hes : e ∈ s (φ.edgeMap e) := by simp [s, he]
    have := hsum _ het
    rw [hf, Finset.sum_singleton] at this
    rw [hf, Finset.mem_singleton] at hes
    rw [hes, this]
  refine φ.edgeLengthMatrix_apply_eq_of_forall_degree_eq_two ht ht'
    (fun e _ he ↦ hsv _ he) ?_ fun A hAv _ e he ↦ hidx A hAv e he.1
  rintro A hAv ⟨e₀, he₀h, he₀A⟩
  exact (deleteDangling_incidenceSet_eq_of_degree_eq_two hG A.prop (not_isDanglingVertex_of_inc
    (mem_edgeSet_deleteDangling_of_mem he₀h) he₀A) (hdeg2 A hAv)).2

omit [Finite V(T)] in
open Finset in
/-- DV19, Remark 51 (change-minimal leaves). Let `v` be a change-minimal leaf of `T` with edge `t`,
and `A` a non-dangling vertex above `v`. Then `r_φ(A) = 2`, `val A = 2` and `|A| = 2`; `A` is the
only non-dangling vertex above `v`; and every edge above `t` has index 1 (`∼_t` is trivial). -/
theorem IsChangeMinimalAt.of_degree_eq_one (hG : G.Connected) {v : V(T)}
    (hv : T.degree v.val = 1) (hcm : φ.IsChangeMinimalAt v) {A : V(G)} (hA : φ.vertexMap A = v)
    (hnd : ¬ G.IsDanglingVertex A.val) :
    φ.r A = 2 ∧ G.degree A.val = 2 ∧ φ.vertexIndex A = 2 ∧
      (∀ B : V(G), φ.vertexMap B = v → ¬ G.IsDanglingVertex B.val → B = A) ∧
      ∀ (e : E(G)) (t : E(T)), T.Inc t.val v.val → φ.edgeMap e = t → φ.edgeIndex e = 1 := by
  classical
  have := Fintype.ofFinite V(G)
  have := Fintype.ofFinite E(G)
  have := Fintype.ofFinite E(T)
  -- `ch v = 2`, as a sum over the fibre `S` of `v`.
  have hch : ∑ B ∈ ({B : V(G) | φ.vertexMap B = v} : Finset V(G)), φ.r B = 2 := by
    have h := hcm
    rw [IsChangeMinimalAt, change, finsum_cond_eq_sum_of_cond_iff _
      (t := {B : V(G) | φ.vertexMap B = v}) (by simp), hv] at h
    push_cast at h
    omega
  -- Above a leaf, `r(B) = val B - 2 + m(B)` and `val B ≤ m(B)`.
  have hrB : ∀ B : V(G), φ.vertexMap B = v →
      φ.r B = (G.degree B.val : ℤ) - 2 + φ.vertexIndex B := fun B hB ↦ by
    rw [r, hB, hv]
    push_cast
    ring
  have hdB : ∀ B : V(G), φ.vertexMap B = v → G.degree B.val ≤ φ.vertexIndex B := fun B hB ↦ by
    have h := φ.degree_le_mul_vertexIndex B
    rwa [hB, hv, one_mul] at h
  -- Two vertices above `v` share the change 2.
  have hpair : ∀ B : V(G), φ.vertexMap B = v → B ≠ A → φ.r A + φ.r B ≤ 2 := by
    intro B hB hne
    rw [← hch, ← Finset.sum_pair (Ne.symm hne)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun C hC ↦ ?_) fun C _ _ ↦ φ.r_nonneg C
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> simp [hA, hB]
  have hleA : φ.r A ≤ 2 :=
    hch ▸ Finset.single_le_sum (fun C _ ↦ φ.r_nonneg C) (by simp [hA])
  have hA2 := two_le_degree_of_not_isDanglingVertex hG A.prop hnd
  have hrA := hrB A hA
  have hdA := hdB A hA
  have hdeg : G.degree A.val = 2 := by omega
  have hm : φ.vertexIndex A = 2 := by omega
  refine ⟨by omega, hdeg, hm, fun B hB hndB ↦ by_contra fun hne ↦ ?_, fun e t ht he ↦ ?_⟩
  · have := two_le_degree_of_not_isDanglingVertex hG B.prop hndB
    have := hpair B hB hne
    have := hrB B hB
    have := hdB B hB
    omega
  · obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet e.prop
    have hT := φ.map_isLink (e := e) (x := ⟨x, hxy.left_mem⟩) (y := ⟨y, hxy.right_mem⟩) hxy
    rw [he] at hT
    obtain ⟨B, hBv, hBe⟩ : ∃ B : V(G), φ.vertexMap B = v ∧ G.Inc e.val B.val := by
      rcases ht.eq_or_eq_of_isLink hT with h | h
      · exact ⟨⟨x, hxy.left_mem⟩, Subtype.ext h.symm, hxy.inc_left⟩
      · exact ⟨⟨y, hxy.right_mem⟩, Subtype.ext h.symm, hxy.inc_right⟩
    have hpos := φ.edgeIndex_pos e
    by_cases hBA : B = A
    · subst hBA
      -- The two edges at `A` lie above `t` and their indices add up to `m(A) = 2`.
      have hsum := φ.sum_edgeIndex_inc B
      have hcard : #{e' : E(T) | T.Inc e'.val (φ.vertexMap B).val} = 1 := by
        rw [← incidenceCount_eq_card_filter, ← degree_eq_incidenceCount, hBv, hv]
      have hcardG : #{f : E(G) | G.Inc f.val B.val} = 2 := by
        rw [← incidenceCount_eq_card_filter, ← degree_eq_incidenceCount, hdeg]
      have hmem : e ∈ ({f : E(G) | G.Inc f.val B.val} : Finset E(G)) := by simp [hBe]
      rw [hcard, hm, one_mul, ← Finset.add_sum_erase _ _ hmem] at hsum
      have hrest : 1 ≤ ∑ f ∈ ({f : E(G) | G.Inc f.val B.val} : Finset E(G)).erase e,
          φ.edgeIndex f := by
        have h := Finset.card_nsmul_le_sum
          (({f : E(G) | G.Inc f.val B.val} : Finset E(G)).erase e) φ.edgeIndex 1
          fun f _ ↦ φ.edgeIndex_pos f
        rw [Finset.card_erase_of_mem hmem, hcardG, smul_eq_mul, mul_one] at h
        exact h
      omega
    · -- A dangling vertex `B` above `v` has `r(B) = 0`, so `val B = m(B) = 1`.
      have := hpair B hBv hBA
      have := hrB B hBv
      have := hdB B hBv
      have hB1 : 1 ≤ G.degree B.val := by
        rw [degree_eq_incidenceCount, incidenceCount_def]
        exact (Set.ncard_pos ((Set.toFinite E(G)).subset fun _ hf ↦ Inc.edge_mem hf)).mpr
          ⟨e.val, hBe⟩
      have := φ.edgeIndex_le_vertexIndex hBe
      omega

omit [Finite V(T)] in
/-- Above a change-minimal leaf, a non-dangling vertex has the same two edges in `G` and in `G̃`;
so it is divalent in `G̃`. -/
theorem deleteDangling_incidenceSet_eq_of_degree_eq_one (hG : G.Connected) {v : V(T)}
    (hv : T.degree v.val = 1) (hcm : φ.IsChangeMinimalAt v) {A : V(G)} (hA : φ.vertexMap A = v)
    (hnd : ¬ G.IsDanglingVertex A.val) :
    G.deleteDangling.incidenceSet A.val = G.incidenceSet A.val ∧
      G.deleteDangling.degree A.val = 2 := by
  obtain ⟨-, hdeg, -⟩ := IsChangeMinimalAt.of_degree_eq_one φ hG hv hcm hA hnd
  exact deleteDangling_incidenceSet_eq_of_degree_eq_two hG A.prop hnd hdeg

omit [Finite V(T)] in
/-- DV19, Remark 51, second part. Under the hypotheses of `IsChangeMinimalAt.of_degree_eq_one`,
the column of `A_φ` for the edge `t` at the leaf `v` has a single non-zero entry, equal to 2, in
the row of the edge of `H(φ)` passing above `v`. -/
theorem edgeLengthMatrix_col_of_degree_eq_one (hG : G.Connected) {v : V(T)}
    {t : E(T)} (hv : T.degree v.val = 1) (ht : T.Inc t.val v.val) (hcm : φ.IsChangeMinimalAt v)
    {h : E(combinatorialType G)} (hh : φ.PassesAbove h v) (h' : E(combinatorialType G)) :
    φ.edgeLengthMatrix h' t = if h' = h then 2 else 0 := by
  classical
  have := Fintype.ofFinite E(G)
  obtain ⟨e₀, he₀h, A, hAv, hAe₀⟩ := hh
  have he₀G : e₀.val ∈ E(G.deleteDangling) := mem_edgeSet_deleteDangling_of_mem he₀h
  have hAnd := not_isDanglingVertex_of_inc he₀G hAe₀
  obtain ⟨-, hdeg, -, huniq, hidx⟩ := IsChangeMinimalAt.of_degree_eq_one φ hG hv hcm hAv hAnd
  -- Both edges at `A` are edges of `G̃`, so `A` is divalent in `G̃`.
  obtain ⟨hEq, hdegH⟩ := deleteDangling_incidenceSet_eq_of_degree_eq_one φ hG hv hcm hAv hAnd
  -- Every edge at `A` lies in `h`.
  have hinA : ∀ {e : β}, G.Inc e A.val → e ∈ h.val := by
    intro e he
    rw [val_eq_chain_of_mem he₀h]
    exact mem_chain_of_inc hdegH (hEq.symm ▸ hAe₀ : e₀.val ∈ G.deleteDangling.incidenceSet A.val)
      (hEq.symm ▸ he : e ∈ G.deleteDangling.incidenceSet A.val)
  -- An edge of a chain above `t` meets `A`: its end above `v` is not dangling.
  have hK : ∀ (e : E(G)) (h'' : E(combinatorialType G)), e.val ∈ h''.val →
      φ.edgeMap e = t → G.Inc e.val A.val := by
    intro e h'' heh het
    have heG := mem_edgeSet_deleteDangling_of_mem heh
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet e.prop
    have hT' := φ.map_isLink (e := e) (x := ⟨x, hxy.left_mem⟩) (y := ⟨y, hxy.right_mem⟩) hxy
    rw [het] at hT'
    rcases ht.eq_or_eq_of_isLink hT' with h1 | h1
    · rw [← huniq ⟨x, hxy.left_mem⟩ (Subtype.ext h1.symm)
        (not_isDanglingVertex_of_inc heG hxy.inc_left)]
      exact hxy.inc_left
    · rw [← huniq ⟨y, hxy.right_mem⟩ (Subtype.ext h1.symm)
        (not_isDanglingVertex_of_inc heG hxy.inc_right)]
      exact hxy.inc_right
  -- The edges at `A` lie above `t`, the only edge at the leaf `v`.
  have hAt : ∀ e : E(G), G.Inc e.val A.val → φ.edgeMap e = t := by
    intro e he
    have hi := φ.map_inc he
    rw [hAv] at hi
    have h1 : (T.incidenceSet v.val).ncard ≤ 1 := by
      rw [← incidenceCount_def, ← degree_eq_incidenceCount, hv]
    rw [Set.ncard_le_one ((Set.toFinite E(T)).subset fun _ he ↦ Inc.edge_mem he)] at h1
    exact Subtype.ext (h1 _ hi _ ht)
  simp only [edgeLengthMatrix]
  split_ifs with hh'
  · subst hh'
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := ({e : E(G) | G.Inc e.val A.val} : Finset E(G)))
      fun {e} _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨heh, het⟩ ↦ hK e _ heh het, fun he ↦ ⟨hinA he, hAt e he⟩⟩]
    have hs : ∀ e ∈ ({e : E(G) | G.Inc e.val A.val} : Finset E(G)),
        (1 : ℝ) / φ.edgeIndex e = 1 := fun e he ↦ by
      rw [hidx e t ht (hAt e (by simpa using he))]
      simp
    rw [Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← incidenceCount_eq_card_filter, ← degree_eq_incidenceCount, hdeg]
    norm_cast
  · refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
    have hnot : ¬ (e.val ∈ h'.val ∧ φ.edgeMap e = t) := fun hc ↦ hh' (Subtype.ext
      ((val_eq_chain_of_mem hc.1).trans (val_eq_chain_of_mem (hinA (hK e h' hc.1 hc.2))).symm))
    have := isEmpty_Prop.mpr hnot
    exact finsum_of_isEmpty _

omit [Finite V(T)] in
/-- DV19, Remark 51, last sentence, local form: with full rank, an edge of `H(φ)` passes above at
most one change-minimal leaf of `T`. -/
theorem passesAbove_leaf_unique_of_isChangeMinimalAt (hG : G.Connected) [Fintype E(T)]
    {v w : V(T)} (hcmv : φ.IsChangeMinimalAt v) (hcmw : φ.IsChangeMinimalAt w)
    (hfr : φ.HasFullRank) {h : E(combinatorialType G)}
    (hv : T.degree v.val = 1) (hw : T.degree w.val = 1) (hhv : φ.PassesAbove h v)
    (hhw : φ.PassesAbove h w) : v = w := by
  classical
  by_contra hvw
  obtain ⟨tv, htv⟩ := exists_inc_iff_of_degree_eq_one hv
  obtain ⟨tw, htw⟩ := exists_inc_iff_of_degree_eq_one hw
  have hcv := φ.edgeLengthMatrix_col_of_degree_eq_one hG hv ((htv tv).mpr rfl) hcmv hhv
  have hcw := φ.edgeLengthMatrix_col_of_degree_eq_one hG hw ((htw tw).mpr rfl) hcmw hhw
  by_cases htt : tv = tw
  swap
  · -- Two leaf edges with the same column of `A_φ`: impossible at full rank.
    exact htt (hfr.linearIndependent.injective (funext fun h' ↦ by
      simp only [Matrix.col_apply]; rw [hcv, hcw]))
  -- Otherwise `T` is the single edge `tv` from `v` to `w`, and the chain `h` has no ends.
  subst htt
  obtain ⟨z, hl⟩ := (htv tv).mpr rfl
  have hz : w.val = z := ((htw tv).mpr rfl |>.eq_or_eq_of_isLink hl).resolve_left
    fun h ↦ hvw (Subtype.ext h).symm
  -- `S`: the non-dangling vertices above `v` or `w`.
  let S : α → Prop := fun y ↦ ∃ hy : y ∈ V(G),
    (φ.vertexMap ⟨y, hy⟩ = v ∨ φ.vertexMap ⟨y, hy⟩ = w) ∧ ¬ G.IsDanglingVertex y
  have hGinc : ∀ {f : β} {y : α}, G.deleteDangling.Inc f y → G.Inc f y :=
    fun hi ↦ G.incidenceSet_deleteDangling_subset _ hi
  -- An edge of `G` at a vertex above `v` or `w` lies above `tv`.
  have habove : ∀ (f : E(G)) {y : α} (hy : y ∈ V(G)), G.Inc f.val y →
      (φ.vertexMap ⟨y, hy⟩ = v ∨ φ.vertexMap ⟨y, hy⟩ = w) → φ.edgeMap f = tv := by
    intro f y hy hi hvy
    have hT' := φ.map_inc (x := ⟨y, hy⟩) hi
    rcases hvy with h1 | h1 <;> rw [h1] at hT'
    · exact (htv _).mp hT'
    · exact (htw _).mp hT'
  -- An edge of `G̃` at a vertex of `S` has all its ends in `S`.
  have hstep : ∀ {f : β} {x : α}, S x → G.deleteDangling.Inc f x →
      ∀ y, G.deleteDangling.Inc f y → S y := by
    rintro f x ⟨hx, hvx, -⟩ hfx y hfy
    have hfE : f ∈ E(G) := (hGinc hfx).edge_mem
    have hft := habove ⟨f, hfE⟩ hx (hGinc hfx) hvx
    have hy : y ∈ V(G) := (hGinc hfy).vertex_mem
    refine ⟨hy, ?_, not_isDanglingVertex_of_inc hfx.edge_mem (hGinc hfy)⟩
    have hT' := φ.map_inc (e := ⟨f, hfE⟩) (x := ⟨y, hy⟩) (hGinc hfy)
    rw [hft] at hT'
    rcases hT'.eq_or_eq_of_isLink hl with h1 | h1
    · exact .inl (Subtype.ext h1)
    · exact .inr (Subtype.ext (h1.trans hz.symm))
  -- Vertices of `S` are divalent in `G̃`.
  have hdeg2 : ∀ {y : α}, S y → G.deleteDangling.degree y = 2 := by
    rintro y ⟨hy, (hvy | hvy), hnd⟩
    · exact (deleteDangling_incidenceSet_eq_of_degree_eq_one φ hG hv hcmv hvy hnd).2
    · exact (deleteDangling_incidenceSet_eq_of_degree_eq_one φ hG hw hcmw hvy hnd).2
  -- Every edge of the chain `h` has its ends in `S`.
  obtain ⟨e₀, he₀h, A, hAv, hAe₀⟩ := hhv
  have he₀G : e₀.val ∈ E(G.deleteDangling) := mem_edgeSet_deleteDangling_of_mem he₀h
  have hSA : S A.val := ⟨A.prop, .inl hAv, not_isDanglingVertex_of_inc he₀G hAe₀⟩
  have hAe₀' : G.deleteDangling.Inc e₀.val A.val := by
    have := (deleteDangling_incidenceSet_eq_of_degree_eq_one φ hG hv hcmv hAv hSA.2.2).1
    exact (this.symm ▸ hAe₀ : e₀.val ∈ G.deleteDangling.incidenceSet A.val)
  let P : β → Prop := fun f ↦ ∀ y, G.deleteDangling.Inc f y → S y
  have hP : ∀ f ∈ h.val, P f := by
    intro f hf
    rw [val_eq_chain_of_mem he₀h] at hf
    have key : ∀ a b, Relation.EqvGen (ChainStep G) a b → (P a ↔ P b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨x, -, hax, hbx⟩ := hab
        exact ⟨fun ha ↦ hstep (ha x hax) hbx, fun hb ↦ hstep (hb x hbx) hax⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (key _ _ hf.2).mp (hstep hSA hAe₀')
  -- So the chain `h` has no ends, but it has two.
  have h0 : chainEnds G h.val = 0 := by
    refine finsum_mem_eq_zero_of_forall_eq_zero fun f hf ↦
      finsum_mem_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hni : ¬ G.deleteDangling.Inc f x := fun hi ↦ hx.2 (hdeg2 (hP f hf x hi))
    simp [incMult, hni]
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet h.prop
  have hends := hab.2.2.2
  rw [h0] at hends
  simp at hends

omit [Finite V(T)] in
/-- DV19, Remark 51, last sentence. If `φ` is change-minimal and has full rank, each edge of
`H(φ)` passes above at most one leaf of `T`. -/
theorem passesAbove_leaf_unique (hG : G.Connected) [Fintype E(T)]
    (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank) {h : E(combinatorialType G)} {v w : V(T)}
    (hv : T.degree v.val = 1) (hw : T.degree w.val = 1) (hhv : φ.PassesAbove h v)
    (hhw : φ.PassesAbove h w) : v = w :=
  φ.passesAbove_leaf_unique_of_isChangeMinimalAt hG (hcm v) (hcm w) hfr hv hw hhv hhw
omit [Finite V(T)] in
/-- DV19, Lemma 52, local form. If `φ` has full rank and is change-minimal at `φ(A)`, a dangling
vertex `A` of `G` has `r_φ(A) = 0`. -/
theorem r_eq_zero_of_isDanglingVertex_of_isChangeMinimalAt (hG : G.Connected) [Fintype E(T)]
    {A : V(G)} (hcm : φ.IsChangeMinimalAt (φ.vertexMap A)) (hfr : φ.HasFullRank)
    (hA : G.IsDanglingVertex A.val) : φ.r A = 0 := by
  classical
  have := Fintype.ofFinite V(G)
  have := Fintype.ofFinite E(G)
  have hli := hfr.linearIndependent
  have hch := hcm
  rw [IsChangeMinimalAt] at hch
  -- `r_φ(A)` is one of the non-negative terms of `ch φ(A)`.
  let Fv : Finset V(G) := {B | φ.vertexMap B = φ.vertexMap A}
  have hchsum : φ.change (φ.vertexMap A) = ∑ B ∈ Fv, φ.r B := by
    rw [change, finsum_cond_eq_sum_of_cond_iff _ (t := Fv) (by simp [Fv])]
  have hAF : A ∈ Fv := by simp [Fv]
  have hle1 : φ.r A ≤ φ.change (φ.vertexMap A) :=
    hchsum ▸ Finset.single_le_sum (fun B _ ↦ φ.r_nonneg B) hAF
  have hle2 : ∀ B : V(G), φ.vertexMap B = φ.vertexMap A → B ≠ A →
      φ.r A + φ.r B ≤ φ.change (φ.vertexMap A) := fun B hB hne ↦
    hchsum ▸ Finset.add_le_sum (fun B _ ↦ φ.r_nonneg B) hAF (by simp [Fv, hB]) hne.symm
  have hneA : ∀ B : V(G), ¬ G.IsDanglingVertex B.val → B ≠ A := fun B hB h ↦ hB (h ▸ hA)
  have hr0 := φ.r_nonneg A
  rcases (show T.degree (φ.vertexMap A).val = 0 ∨ T.degree (φ.vertexMap A).val = 1 ∨
      T.degree (φ.vertexMap A).val = 2 ∨ 3 ≤ T.degree (φ.vertexMap A).val by omega)
    with h0 | h1 | h2 | h3
  · -- `val φ(A) = 0`: the vertices above `φ(A)` are isolated, so `ch φ(A)` is even, not 3.
    exfalso
    have hTinc : T.incidenceSet (φ.vertexMap A).val = ∅ := by
      rw [degree_eq_incidenceCount, incidenceCount_def,
        Set.ncard_eq_zero ((Set.toFinite E(T)).subset fun _ he ↦ Inc.edge_mem he)] at h0
      exact h0
    have hrB : ∀ B ∈ Fv, φ.r B = 2 * ((φ.vertexIndex B : ℤ) - 1) := by
      intro B hB
      have hB' : φ.vertexMap B = φ.vertexMap A := by simpa [Fv] using hB
      have hGinc : G.incidenceSet B.val = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
        have := φ.map_inc (e := ⟨e, Inc.edge_mem he⟩) (x := B) he
        rw [hB'] at this
        exact (Set.eq_empty_iff_forall_notMem.mp hTinc) _ this
      have hdeg : G.degree B.val = 0 := by
        rw [degree_eq_incidenceCount, incidenceCount_def, hGinc, Set.ncard_empty]
      rw [r, hdeg, hB', h0]
      push_cast
      ring
    rw [Finset.sum_congr rfl hrB, ← Finset.mul_sum] at hchsum
    rw [h0] at hch
    push_cast at hch
    omega
  · -- `val φ(A) = 1`: some non-dangling `B` above the leaf has `r_φ(B) = 2` (Remark 51).
    obtain ⟨t, ht⟩ := exists_inc_iff_of_degree_eq_one h1
    obtain ⟨h, hh⟩ : ∃ h, φ.edgeLengthMatrix h t ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hli.ne_zero t (funext fun h ↦ by simpa using hc h)
    obtain ⟨e, heh, het⟩ : ∃ e : E(G), e.val ∈ h.val ∧ φ.edgeMap e = t := by
      by_contra hc
      push Not at hc
      refine hh ?_
      simp only [edgeLengthMatrix]
      refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
      have := isEmpty_Prop.mpr fun hc' : e.val ∈ h.val ∧ φ.edgeMap e = t ↦ hc e hc'.1 hc'.2
      exact finsum_of_isEmpty _
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet e.prop
    have hl := φ.map_isLink (e := e) (x := ⟨x, hxy.left_mem⟩) (y := ⟨y, hxy.right_mem⟩) hxy
    rw [het] at hl
    obtain ⟨B, hBv, hBe⟩ : ∃ B : V(G), φ.vertexMap B = φ.vertexMap A ∧ G.Inc e.val B.val := by
      rcases ((ht t).mpr rfl).eq_or_eq_of_isLink hl with h' | h'
      · exact ⟨⟨x, hxy.left_mem⟩, Subtype.ext h'.symm, hxy.inc_left⟩
      · exact ⟨⟨y, hxy.right_mem⟩, Subtype.ext h'.symm, hxy.inc_right⟩
    have hBnd := not_isDanglingVertex_of_inc (mem_edgeSet_deleteDangling_of_mem heh) hBe
    have hrB := (IsChangeMinimalAt.of_degree_eq_one φ hG h1 hcm hBv hBnd).1
    have := hle2 B hBv (hneA B hBnd)
    rw [h1] at hch
    push_cast at hch
    omega
  · -- `val φ(A) = 2` and `r_φ(A) = 1`: Lemma 50 gives two equal columns of `A_φ`.
    by_contra hne0
    rw [h2] at hch
    push_cast at hch
    have hrB : ∀ B : V(G), φ.vertexMap B = φ.vertexMap A → B ≠ A → φ.r B = 0 :=
      fun B hB hne ↦ by
        have := hle2 B hB hne
        have := φ.r_nonneg B
        omega
    obtain ⟨t₁, t₂, hne12, h12⟩ := exists_inc_iff_of_degree_eq_two h2
    have hdiv : ∀ B : V(G), φ.vertexMap B = φ.vertexMap A → ¬ G.IsDanglingVertex B.val →
        G.deleteDangling.incidenceSet B.val = G.incidenceSet B.val ∧
          G.deleteDangling.degree B.val = 2 := by
      intro B hB hnd
      have hr := hrB B hB (hneA B hnd)
      rw [r, hB, h2] at hr
      norm_num at hr
      have hdeg : G.degree B.val = 2 := by omega
      exact deleteDangling_incidenceSet_eq_of_degree_eq_two hG B.prop hnd hdeg
    have hcols : ∀ h, φ.edgeLengthMatrix h t₁ = φ.edgeLengthMatrix h t₂ := by
      intro h
      refine φ.edgeLengthMatrix_apply_eq_of_zero_change ((h12 t₁).mpr (.inl rfl))
        ((h12 t₂).mpr (.inr rfl)) (fun e _ he ↦ (h12 _).mp he) ?_ ?_ ?_
      · rintro B hB ⟨e, heh, heB⟩
        exact hrB B hB (hneA B
          (not_isDanglingVertex_of_inc (mem_edgeSet_deleteDangling_of_mem heh) heB))
      · intro B hB hmem
        have hess := mem_essentialVertices_of_mem_chainEnds hmem
        have hBV := hess.1
        rw [vertexSet_deleteDangling] at hBV
        exact hess.2 (hdiv B hB hBV.2).2
      · rintro B hB ⟨e₀, he₀h, he₀B⟩ e heB hed
        have hBnd := not_isDanglingVertex_of_inc (mem_edgeSet_deleteDangling_of_mem he₀h) he₀B
        have hi := ((hdiv B hB hBnd).1.symm ▸ heB : e.val ∈ G.deleteDangling.incidenceSet B.val)
        exact absurd hed (not_isDanglingEdge_of_mem (Inc.edge_mem hi))
    exact hne12 (hli.injective (funext fun h ↦ by simp only [Matrix.col_apply]; exact hcols h))
  · -- `val φ(A) ≥ 3`: `r_φ(A) ≤ ch φ(A) = 3 - val φ(A) ≤ 0`.
    omega

omit [Finite V(T)] in
/-- DV19, Lemma 52. If `φ` is change-minimal and has full rank, every dangling vertex `A` of `G`
has `r_φ(A) = 0`. -/
theorem r_eq_zero_of_isDanglingVertex (hG : G.Connected) [Fintype E(T)]
    (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank) {A : V(G)}
    (hA : G.IsDanglingVertex A.val) : φ.r A = 0 :=
  φ.r_eq_zero_of_isDanglingVertex_of_isChangeMinimalAt hG (hcm _) hfr hA

omit [Finite V(G)] [Finite V(T)] in
/-- DV19, proof of Lemma 53, Observation I. If `r_φ(A) = 0` and every edge at `A` other than `e`
has index 1, then `|A| = 1`, and `|e| = 1` if `e` is at `A`: by `r_φ(A) = 2(|A| - 1) - (|e| - 1)`
and `|e| ≤ |A|`. -/
theorem vertexIndex_eq_one_of_r_eq_zero {A : V(G)} (hr : φ.r A = 0) (e : E(G))
    (hf : ∀ f : E(G), G.Inc f.val A.val → f ≠ e → φ.edgeIndex f = 1) :
    φ.vertexIndex A = 1 ∧ (G.Inc e.val A.val → φ.edgeIndex e = 1) := by
  classical
  have := Fintype.ofFinite E(G)
  have hA := φ.vertexIndex_pos A
  rw [φ.r_eq A, finsum_cond_eq_sum_of_cond_iff _ (t := {f : E(G) | G.Inc f.val A.val})
    (by simp)] at hr
  by_cases hi : G.Inc e.val A.val
  · rw [Finset.sum_eq_single_of_mem e (by simpa using hi) fun f hf' hne ↦ by
      rw [hf f (by simpa using hf') hne]; simp] at hr
    have := φ.edgeIndex_le_vertexIndex hi
    have := φ.edgeIndex_pos e
    exact ⟨by omega, fun _ ↦ by omega⟩
  · rw [Finset.sum_eq_zero fun f hf' ↦ by
      rw [hf f (by simpa using hf') fun hfe ↦ hi (hfe ▸ (by simpa using hf'))]; simp] at hr
    exact ⟨by omega, fun h ↦ absurd h hi⟩

omit [Finite V(T)] in
/-- The heart of DV19, Lemma 53: if `e = cz` is dangling and the component `K` of `G - e` at `c`
is a tree, then `|e| = 1`. The paper follows a chain of edges of index `> 1` until it closes a
cycle; we argue by induction on the size of `K` instead. Every other edge `f = cy` at `c` has a
tree side inside `K - c`, so `|f| = 1`; and `r_φ(c) = 0` by Lemma 52, since `c` is dangling.
Observation I at `c` then gives `|e| = 1`. -/
theorem edgeIndex_eq_one_of_isTree (hG : G.Connected)
    (hr0 : ∀ A : V(G), G.IsDanglingVertex A.val → φ.r A = 0) (n : ℕ) : ∀ {e : E(G)} {c z : α}
    {K : (G.deleteEdges {e.val}).ConnectedComponent}, V(K.val).ncard ≤ n →
    G.IsDanglingEdge e.val → G.IsLink e.val c z → K.val.IsTree → c ∈ V(K.val) →
    φ.edgeIndex e = 1 := by
  induction n with
  | zero =>
    intro e c z K hn _ _ _ hc
    have hfin : V(K.val).Finite := (Set.toFinite V(G)).subset
      (IsSubgraph.vertexSet_mono (K.prop.le.trans deleteEdges_le))
    have := (Set.ncard_pos hfin).mpr ⟨c, hc⟩
    omega
  | succ n ih =>
    intro e c z K hn he h hK hc
    have hcd := isDanglingVertex_of_mem_vertexSet_isTree hG he h hK hc
    have hr := hr0 ⟨c, h.left_mem⟩ hcd
    refine (φ.vertexIndex_eq_one_of_r_eq_zero hr e fun f hf hfe ↦ ?_).2 ⟨z, h⟩
    obtain ⟨y, hy⟩ := hf
    obtain ⟨hfd, D, hD, hyD, hDK⟩ := exists_isTree_of_isLink_of_isTree hG (he.isBridge hG) h hK
      hc hy fun h' ↦ hfe (Subtype.ext h')
    have hfin : V(K.val).Finite := (Set.toFinite V(G)).subset
      (IsSubgraph.vertexSet_mono (K.prop.le.trans deleteEdges_le))
    have hle := Set.ncard_le_ncard hDK hfin.sdiff
    rw [Set.ncard_sdiff_singleton_of_mem hc] at hle
    have := (Set.ncard_pos hfin).mpr ⟨c, hc⟩
    exact ih (by omega) hfd hy.symm hD hyD

omit [Finite V(T)] in
/-- DV19, Lemma 53, from its input: if every dangling vertex `A` of `G` has `r_φ(A) = 0`
(Lemma 52, which needs change-minimality only at `φ(A)`), `φ` satisfies dangling-no-glue. -/
theorem danglingNoGlue_of_r_eq_zero (hG : G.Connected)
    (hr0 : ∀ A : V(G), G.IsDanglingVertex A.val → φ.r A = 0) : φ.DanglingNoGlue := by
  classical
  have hedge : ∀ e : E(G), G.IsDanglingEdge e.val → φ.edgeIndex e = 1 := fun e he ↦ by
    obtain ⟨c, z, K, h, hK, hc, -⟩ := he.exists_isTree hG
    exact φ.edgeIndex_eq_one_of_isTree hG hr0 _ le_rfl he h hK hc
  refine ⟨fun A hA ↦ ?_, hedge⟩
  -- A dangling vertex: all its edges are dangling, so they have index 1; Observation I.
  have := Fintype.ofFinite E(G)
  have hA1 := φ.vertexIndex_pos A
  have hr := hr0 A hA
  rw [φ.r_eq A, finsum_cond_eq_sum_of_cond_iff _ (t := {f : E(G) | G.Inc f.val A.val})
    (by simp), Finset.sum_eq_zero fun f hf ↦ by
      rw [hedge f (hA.2 f.val (by simpa using hf))]; simp] at hr
  omega

omit [Finite V(T)] in
/-- DV19, Lemma 53. A change-minimal DT-morphism of full rank satisfies dangling-no-glue.

The paper's hypothesis that `T` is a tree is not needed. -/
theorem IsChangeMinimal.danglingNoGlue (hG : G.Connected) [Fintype E(T)]
    (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank) : φ.DanglingNoGlue :=
  φ.danglingNoGlue_of_r_eq_zero hG fun _ hA ↦ φ.r_eq_zero_of_isDanglingVertex hG hcm hfr hA

omit [Finite V(G)] [Finite V(T)] in
/-- DV19, Lemma 54 (nd. `r_φ` formula). Under dangling-no-glue,
`r_φ(A) = nd(A) - 2 + 2|A| - (|e₁| + … + |e_r|)`, the sum over the non-dangling edges at `A`. -/
theorem DanglingNoGlue.r_eq (hdng : φ.DanglingNoGlue) (A : V(G)) :
    φ.r A = (G.ndDegree A.val : ℤ) - 2 + 2 * φ.vertexIndex A -
      ∑ᶠ (e : E(G)) (_ : e ∈ G.ndEdges A.val), (φ.edgeIndex e : ℤ) :=
  φ.r_eq_of_forall_inc_isDanglingEdge A fun e _ he ↦ hdng.2 e he

omit [Finite E(G)] [Finite V(T)] [Finite E(T)] in
/-- `r_φ(A)` is one of the non-negative terms of `ch φ(A)`. -/
theorem r_le_change (A : V(G)) : φ.r A ≤ φ.change (φ.vertexMap A) := by
  classical
  have := Fintype.ofFinite V(G)
  rw [change, finsum_cond_eq_sum_of_cond_iff _
    (t := {B | φ.vertexMap B = φ.vertexMap A}) (by simp)]
  exact Finset.single_le_sum (fun B _ ↦ φ.r_nonneg B) (by simp)

omit [Finite V(T)] in
/-- DV19, Lemma 55 (r1 implies no-return). Under dangling-no-glue, a non-dangling vertex `A` with
`val φ(A) ≥ 2` and `r_φ(A) ≤ 1` satisfies no-return.

The hypotheses `val φ(A) ≥ 2` and that `T` is a tree are not needed: if all non-dangling edges at
`A` lay above one edge of `T`, then `nd(A) ≤ ∑ |e| ≤ |A|` and `r_φ(A) ≥ nd(A) - 2 + |A| ≥ 2`. -/
theorem DanglingNoGlue.noReturnAt (hG : G.Connected) (hdng : φ.DanglingNoGlue)
    {A : V(G)} (hnd : ¬ G.IsDanglingVertex A.val) (hr : φ.r A ≤ 1) : φ.NoReturnAt A := by
  classical
  have := Fintype.ofFinite E(G)
  have h2 := two_le_ndDegree_of_not_isDanglingVertex hG A.prop hnd
  have hreq := DanglingNoGlue.r_eq φ hdng A
  set N : Finset E(G) := {e | e ∈ G.ndEdges A.val}
  have hN : G.ndEdges A.val = (N : Set E(G)) := by ext; simp [N]
  have hcard : G.ndDegree A.val = N.card := by
    rw [ndDegree_eq_ncard_ndEdges, hN, Set.ncard_coe_finset]
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := N) (by simp [N]), hcard] at hreq
  rw [hcard] at h2
  by_contra hlt
  have hle1 : (φ.edgeMap '' (N : Set E(G))).ncard ≤ 1 := by
    rw [← hN]; unfold NoReturnAt at hlt; omega
  obtain ⟨e₀, he₀⟩ : N.Nonempty := Finset.card_pos.mp (by omega)
  have hsame : ∀ e ∈ N, φ.edgeMap e = φ.edgeMap e₀ := fun e he ↦
    (Set.ncard_le_one (Set.toFinite _)).mp hle1 _ ⟨e, he, rfl⟩ _ ⟨e₀, he₀, rfl⟩
  have hi₀ : G.Inc e₀.val A.val := (Finset.mem_filter.mp he₀).2.1
  -- All the non-dangling edges at `A` lie above one edge of `T`: `∑ |e| ≤ |A|`.
  have hle : ∑ e ∈ N, φ.edgeIndex e ≤ φ.vertexIndex A := by
    rw [← φ.sum_edgeIndex_filter A (φ.map_inc hi₀)]
    exact Finset.sum_le_sum_of_subset fun e he ↦ by
      simpa using ⟨(Finset.mem_filter.mp he).2.1, hsame e he⟩
  have hge : N.card ≤ ∑ e ∈ N, φ.edgeIndex e := by
    simpa using Finset.card_nsmul_le_sum N φ.edgeIndex 1 fun e _ ↦ φ.edgeIndex_pos e
  have hcast : ∑ e ∈ N, (φ.edgeIndex e : ℤ) = ((∑ e ∈ N, φ.edgeIndex e : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hcast] at hreq
  omega

omit [Finite V(T)] in
/-- DV19, Corollary 56, local form: under dangling-no-glue, a non-dangling vertex `A` with `φ(A)`
not a leaf and change-minimal satisfies no-return.

The paper's hypothesis that `T` is a tree is not needed. -/
theorem noReturnAt_of_isChangeMinimalAt (hG : G.Connected) (hdng : φ.DanglingNoGlue) {A : V(G)}
    (hcm : φ.IsChangeMinimalAt (φ.vertexMap A)) (hnd : ¬ G.IsDanglingVertex A.val)
    (hv1 : T.degree (φ.vertexMap A).val ≠ 1) : φ.NoReturnAt A := by
  by_cases hr : φ.r A ≤ 1
  · exact DanglingNoGlue.noReturnAt φ hG hdng hnd hr
  -- `r_φ(A) ≥ 2` forces `val φ(A) ≤ 1` (Rem. 51), so `val φ(A) = 0`; then `A` has no edges and
  -- is dangling.
  exfalso
  have hle := φ.r_le_change A
  have hch := hcm
  rw [IsChangeMinimalAt] at hch
  have h0 : T.degree (φ.vertexMap A).val = 0 := by omega
  have hTinc : T.incidenceSet (φ.vertexMap A).val = ∅ := by
    rw [degree_eq_incidenceCount, incidenceCount_def,
      Set.ncard_eq_zero ((Set.toFinite E(T)).subset fun _ he ↦ Inc.edge_mem he)] at h0
    exact h0
  refine hnd ⟨A.prop, fun e he ↦ ?_⟩
  exact absurd (φ.map_inc (e := ⟨e, Inc.edge_mem he⟩) (x := A) he)
    (Set.eq_empty_iff_forall_notMem.mp hTinc _)


omit [Finite V(T)] in
/-- DV19, Corollary 56. A change-minimal DT-morphism with dangling-no-glue satisfies
no-return.

The paper's hypothesis that `T` is a tree is not needed. -/
theorem IsChangeMinimal.noReturn (hG : G.Connected) (hcm : φ.IsChangeMinimal)
    (hdng : φ.DanglingNoGlue) : φ.NoReturn := fun _ hnd hv1 ↦
  φ.noReturnAt_of_isChangeMinimalAt hG hdng (hcm _) hnd hv1

omit [Finite V(G)] [Finite V(T)] [Finite E(T)] in
/-- Edges at `A` above one edge `t` of `T` have indices adding up to at most `|A|`. -/
theorem sum_edgeIndex_le_vertexIndex {A : V(G)} {t : E(T)}
    (ht : T.Inc t.val (φ.vertexMap A).val) (s : Finset E(G))
    (hs : ∀ e ∈ s, G.Inc e.val A.val ∧ φ.edgeMap e = t) :
    ∑ e ∈ s, φ.edgeIndex e ≤ φ.vertexIndex A := by
  classical
  have := Fintype.ofFinite E(G)
  rw [← φ.sum_edgeIndex_filter A ht]
  exact Finset.sum_le_sum_of_subset fun e he ↦ by simpa using hs e he

omit [Finite V(G)] [Finite V(T)] [Finite E(T)] in
/-- Two edges at `A` above the same edge of `T` have indices adding up to at most `|A|`. -/
theorem edgeIndex_add_le_vertexIndex {A : V(G)} {e f : E(G)} (he : G.Inc e.val A.val)
    (hf : G.Inc f.val A.val) (hne : e ≠ f) (hef : φ.edgeMap e = φ.edgeMap f) :
    φ.edgeIndex e + φ.edgeIndex f ≤ φ.vertexIndex A := by
  classical
  have h := φ.sum_edgeIndex_le_vertexIndex (φ.map_inc he) {e, f} (by simp [he, hf, hef])
  rwa [Finset.sum_pair hne] at h

omit [Finite V(G)] [Finite E(G)] [Finite V(T)] in
/-- If `A` has an edge, `val φ(A) ≥ 1`. -/
theorem one_le_degree_of_inc {A : V(G)} {e : E(G)} (he : G.Inc e.val A.val) :
    1 ≤ T.degree (φ.vertexMap A).val := by
  classical
  simpa using card_le_degree (x := (φ.vertexMap A).val) {φ.edgeMap e} (by simpa using φ.map_inc he)

omit [Finite E(G)] [Finite V(T)] [Finite E(T)] in
/-- At a change-minimal target vertex, `val φ(A) ≤ 3 - r_φ(A)`. -/
theorem degree_le_of_isChangeMinimalAt {A : V(G)} (hcm : φ.IsChangeMinimalAt (φ.vertexMap A)) :
    (T.degree (φ.vertexMap A).val : ℤ) ≤ 3 - φ.r A := by
  have := hcm
  have := φ.r_le_change A
  rw [IsChangeMinimalAt] at *
  omega

omit [Finite E(G)] [Finite V(T)] [Finite E(T)] in
/-- At a change-minimal target vertex, `val φ(A) ≤ 3 - r_φ(A)`. -/
theorem degree_le_of_isChangeMinimal (hcm : φ.IsChangeMinimal) (A : V(G)) :
    (T.degree (φ.vertexMap A).val : ℤ) ≤ 3 - φ.r A :=
  φ.degree_le_of_isChangeMinimalAt (hcm _)

omit [Finite V(G)] [Finite V(T)] in
/-- Lemma 54 when `E_nd(A) = {x, y}`: `r_φ(A) = 2|A| - |x| - |y|`. -/
theorem r_eq_of_ndEdges_eq_pair (hdng : φ.DanglingNoGlue) {A : V(G)} {x y : E(G)} (hxy : x ≠ y)
    (h : G.ndEdges A.val = {x, y}) :
    φ.r A = 2 * (φ.vertexIndex A : ℤ) - φ.edgeIndex x - φ.edgeIndex y := by
  rw [DanglingNoGlue.r_eq φ hdng A, ndDegree_eq_ncard_ndEdges, h, Set.ncard_pair hxy,
    finsum_mem_pair hxy]
  push_cast; ring

omit [Finite V(G)] [Finite V(T)] in
/-- Lemma 54 when `E_nd(A) = {x, y, z}`: `r_φ(A) = 1 + 2|A| - |x| - |y| - |z|`. -/
theorem r_eq_of_ndEdges_eq_triple (hdng : φ.DanglingNoGlue) {A : V(G)} {x y z : E(G)}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h : G.ndEdges A.val = {x, y, z}) :
    φ.r A = 1 + 2 * (φ.vertexIndex A : ℤ) - φ.edgeIndex x - φ.edgeIndex y - φ.edgeIndex z := by
  have hx : x ∉ ({y, z} : Set E(G)) := by simp [hxy, hxz]
  rw [DanglingNoGlue.r_eq φ hdng A, ndDegree_eq_ncard_ndEdges, h,
    Set.ncard_insert_of_notMem hx, Set.ncard_pair hyz,
    finsum_mem_insert _ hx (Set.toFinite _), finsum_mem_pair hyz]
  push_cast; ring

/-! ### Proposition 57 (local properties)

Let `φ` be change-minimal with dangling-no-glue, `A` a vertex of `G` with `nd(A) ∈ {2, 3}`, and
`v = φ(A)`. Exactly one of the five cases happens: `(r, nd) ∈ {(0,3), (0,2), (1,3), (1,2), (2,2)}`
(`local_cases`), with the consequences stated in the five lemmas below. -/

section LocalPropertiesAt

variable {φ} {A : V(G)} (hcm : φ.IsChangeMinimalAt (φ.vertexMap A)) (hdng : φ.DanglingNoGlue)

-- Prop. 57 needs change-minimality only at `φ(A)`, neither `G.Connected` nor that `T` is a tree.
include hcm hdng

omit [Finite V(T)] in
/-- DV19, Prop. 57, case (r2-nd2): `r_φ(A) = 2` forces `nd(A) = 2`, `φ(e₁) = φ(e₂)`, `val v = 1`,
`|e₁| = |e₂| = 1` and `|A| = 2`.

`r_φ(A) ≤ ch v = 3 - val v` and `A` has an edge, so `val v = 1` and every edge at `A` lies above
the edge `t` at `v`; then `nd(A) - 2 + |A| ≤ r_φ(A) = 2` with `∑ |eᵢ| ≤ |A|` decides. -/
theorem local_r2_of_isChangeMinimalAt (hnd : G.ndDegree A.val = 2 ∨ G.ndDegree A.val = 3)
    (hr : φ.r A = 2) :
    G.ndDegree A.val = 2 ∧ T.degree (φ.vertexMap A).val = 1 ∧ φ.vertexIndex A = 2 ∧
      ∃ e₁ e₂ : E(G), G.ndEdges A.val = {e₁, e₂} ∧ e₁ ≠ e₂ ∧ φ.edgeMap e₁ = φ.edgeMap e₂ ∧
        φ.edgeIndex e₁ = 1 ∧ φ.edgeIndex e₂ = 1 := by
  classical
  have hdeg := φ.degree_le_of_isChangeMinimalAt hcm
  obtain ⟨e₀, he₀⟩ : (G.ndEdges A.val).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [← ndDegree_eq_ncard_ndEdges]; omega)
  have h1 := φ.one_le_degree_of_inc he₀.1
  have hv1 : T.degree (φ.vertexMap A).val = 1 := by omega
  obtain ⟨t, ht⟩ := exists_inc_iff_of_degree_eq_one hv1
  have hsame : ∀ e : E(G), G.Inc e.val A.val → φ.edgeMap e = t :=
    fun e he ↦ (ht _).mp (φ.map_inc he)
  have hA := φ.vertexIndex_pos A
  rcases hnd with hnd | hnd
  · -- Case {r2-nd2}
    have hnd' := hnd
    rw [ndDegree_eq_ncard_ndEdges, Set.ncard_eq_two] at hnd'
    obtain ⟨x, y, hxy, h⟩ := hnd'
    have hx : G.Inc x.val A.val := (show x ∈ G.ndEdges A.val by rw [h]; simp).1
    have hy : G.Inc y.val A.val := (show y ∈ G.ndEdges A.val by rw [h]; simp).1
    have hreq := φ.r_eq_of_ndEdges_eq_pair hdng hxy h
    have hφ : φ.edgeMap x = φ.edgeMap y := by rw [hsame x hx, hsame y hy]
    have := φ.edgeIndex_add_le_vertexIndex hx hy hxy hφ
    have := φ.edgeIndex_pos x
    have := φ.edgeIndex_pos y
    exact ⟨hnd, hv1, by omega, x, y, h, hxy, hφ, by omega, by omega⟩
  · -- Case {r2-nd3}: impossible, `∑ |eᵢ| = 2|A| - 1 ≤ |A|` gives `|A| = 1 < 3 ≤ ∑ |eᵢ|`.
    exfalso
    rw [ndDegree_eq_ncard_ndEdges, Set.ncard_eq_three] at hnd
    obtain ⟨x, y, z, hxy, hxz, hyz, h⟩ := hnd
    have hreq := φ.r_eq_of_ndEdges_eq_triple hdng hxy hxz hyz h
    have hinc : ∀ e ∈ ({x, y, z} : Finset E(G)), G.Inc e.val A.val := fun e he ↦
      (show e ∈ G.ndEdges A.val by rw [h]; simpa using he).1
    have hsum := φ.sum_edgeIndex_le_vertexIndex ((ht t).mpr rfl) {x, y, z}
      fun e he ↦ ⟨hinc e he, hsame e (hinc e he)⟩
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hsum
    have := φ.edgeIndex_pos x
    have := φ.edgeIndex_pos y
    have := φ.edgeIndex_pos z
    omega

omit [Finite V(T)] in
/-- DV19, Prop. 57: the five cases are all the possibilities. `0 ≤ r_φ(A) ≤ 3 - val v ≤ 2`, since
`A` has an edge; and `r_φ(A) = 2` forces `nd(A) = 2` (`local_r2_of_isChangeMinimalAt`). -/
theorem local_cases_of_isChangeMinimalAt (hnd : G.ndDegree A.val = 2 ∨ G.ndDegree A.val = 3) :
    (φ.r A = 0 ∧ G.ndDegree A.val = 3) ∨ (φ.r A = 0 ∧ G.ndDegree A.val = 2) ∨
      (φ.r A = 1 ∧ G.ndDegree A.val = 3) ∨ (φ.r A = 1 ∧ G.ndDegree A.val = 2) ∨
      (φ.r A = 2 ∧ G.ndDegree A.val = 2) := by
  have hdeg := φ.degree_le_of_isChangeMinimalAt hcm
  obtain ⟨e₀, he₀⟩ : (G.ndEdges A.val).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [← ndDegree_eq_ncard_ndEdges]; omega)
  have h1 := φ.one_le_degree_of_inc he₀.1
  have := φ.r_nonneg A
  by_cases hr : φ.r A = 2
  · have := (local_r2_of_isChangeMinimalAt hcm hdng hnd hr).1
    omega
  · omega

omit [Finite V(T)] in
/-- DV19, Prop. 57, case (r0-nd3): `φ` is injective on `E_nd(A)`, `val v = 3`, and
`|e₁| + |e₂| + |e₃| = 2|A| + 1`.

Two edges above one edge of `T` would have `|eᵢ| + |eⱼ| ≤ |A|`, leaving `|e_k| ≥ |A| + 1`; so the
three images are distinct, and `3 ≤ val v ≤ 3 - r_φ(A) = 3`. -/
theorem local_r0_nd3_of_isChangeMinimalAt (hr : φ.r A = 0) (hnd : G.ndDegree A.val = 3) :
    Set.InjOn φ.edgeMap (G.ndEdges A.val) ∧ T.degree (φ.vertexMap A).val = 3 ∧
      ∑ᶠ (e : E(G)) (_ : e ∈ G.ndEdges A.val), φ.edgeIndex e = 2 * φ.vertexIndex A + 1 := by
  classical
  rw [ndDegree_eq_ncard_ndEdges, Set.ncard_eq_three] at hnd
  obtain ⟨x, y, z, hxy, hxz, hyz, h⟩ := hnd
  have hinc : ∀ e ∈ G.ndEdges A.val, G.Inc e.val A.val := fun e he ↦ he.1
  have hx := hinc x (by rw [h]; simp)
  have hy := hinc y (by rw [h]; simp)
  have hz := hinc z (by rw [h]; simp)
  have hreq := φ.r_eq_of_ndEdges_eq_triple hdng hxy hxz hyz h
  have := φ.edgeIndex_le_vertexIndex hx
  have := φ.edgeIndex_le_vertexIndex hy
  have := φ.edgeIndex_le_vertexIndex hz
  have hne : ∀ a ∈ G.ndEdges A.val, ∀ b ∈ G.ndEdges A.val, a ≠ b →
      φ.edgeMap a ≠ φ.edgeMap b := by
    intro a ha b hb hab hφ
    have := φ.edgeIndex_add_le_vertexIndex (hinc a ha) (hinc b hb) hab hφ
    rw [h] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact hab rfl | omega
  have hmem : ∀ e ∈ ({x, y, z} : Set E(G)), e ∈ G.ndEdges A.val := fun e he ↦ h ▸ he
  have hdeg := φ.degree_le_of_isChangeMinimalAt hcm
  have hdeg3 := card_le_degree (x := (φ.vertexMap A).val)
    {φ.edgeMap x, φ.edgeMap y, φ.edgeMap z} (by
    simp [φ.map_inc hx, φ.map_inc hy, φ.map_inc hz])
  rw [Finset.card_eq_three.mpr ⟨_, _, _, hne x (hmem x (by simp)) y (hmem y (by simp)) hxy,
    hne x (hmem x (by simp)) z (hmem z (by simp)) hxz,
    hne y (hmem y (by simp)) z (hmem z (by simp)) hyz, rfl⟩] at hdeg3
  have hx' : x ∉ ({y, z} : Set E(G)) := by simp [hxy, hxz]
  refine ⟨fun a ha b hb hab ↦ by_contra fun h' ↦ hne a ha b hb h' hab, by omega, ?_⟩
  rw [h, finsum_mem_insert _ hx' (Set.toFinite _), finsum_mem_pair hyz]
  omega

omit [Finite V(T)] in
/-- DV19, Prop. 57, case (r0-nd2): `φ` is injective on `E_nd(A)`, `val v ∈ {2, 3}`, and
`|e₁| = |A| = |e₂|`: `|e₁| + |e₂| = 2|A|` with `|eᵢ| ≤ |A|`. -/
theorem local_r0_nd2_of_isChangeMinimalAt (hr : φ.r A = 0) (hnd : G.ndDegree A.val = 2) :
    Set.InjOn φ.edgeMap (G.ndEdges A.val) ∧
      (T.degree (φ.vertexMap A).val = 2 ∨ T.degree (φ.vertexMap A).val = 3) ∧
      ∀ e ∈ G.ndEdges A.val, φ.edgeIndex e = φ.vertexIndex A := by
  classical
  rw [ndDegree_eq_ncard_ndEdges, Set.ncard_eq_two] at hnd
  obtain ⟨x, y, hxy, h⟩ := hnd
  have hx : G.Inc x.val A.val := (show x ∈ G.ndEdges A.val by rw [h]; simp).1
  have hy : G.Inc y.val A.val := (show y ∈ G.ndEdges A.val by rw [h]; simp).1
  have hreq := φ.r_eq_of_ndEdges_eq_pair hdng hxy h
  have := φ.edgeIndex_le_vertexIndex hx
  have := φ.edgeIndex_le_vertexIndex hy
  have := φ.vertexIndex_pos A
  have hφ : φ.edgeMap x ≠ φ.edgeMap y := fun hφ ↦ by
    have := φ.edgeIndex_add_le_vertexIndex hx hy hxy hφ
    omega
  have hdeg := φ.degree_le_of_isChangeMinimalAt hcm
  have hdeg2 := card_le_degree (x := (φ.vertexMap A).val) {φ.edgeMap x, φ.edgeMap y} (by
    simp [φ.map_inc hx, φ.map_inc hy])
  rw [Finset.card_pair hφ] at hdeg2
  refine ⟨?_, by omega, ?_⟩
  · rw [h]
    rintro a (rfl | rfl) b (rfl | rfl) hab
    all_goals first | rfl | exact absurd hab hφ | exact absurd hab.symm hφ
  · rw [h]
    rintro e (rfl | rfl) <;> omega

omit [Finite V(T)] in
/-- DV19, Prop. 57, case (r1-nd3): with a labelling `e₁, e₂, e₃` of `E_nd(A)`,
`φ(e₁) = φ(e₂) ≠ φ(e₃)`, `val v = 2`, and `|e₁| + |e₂| = |A| = |e₃|`.

`val v ≤ 3 - r_φ(A) = 2`, so two of the three edges lie above one edge of `T`; their indices add
up to at most `|A|`, and `|e₁| + |e₂| + |e₃| = 2|A|` gives the rest. -/
theorem local_r1_nd3_of_isChangeMinimalAt (hr : φ.r A = 1) (hnd : G.ndDegree A.val = 3) :
    ∃ e₁ e₂ e₃ : E(G), G.ndEdges A.val = {e₁, e₂, e₃} ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      φ.edgeMap e₁ = φ.edgeMap e₂ ∧ φ.edgeMap e₁ ≠ φ.edgeMap e₃ ∧
      T.degree (φ.vertexMap A).val = 2 ∧
      φ.edgeIndex e₁ + φ.edgeIndex e₂ = φ.vertexIndex A ∧ φ.edgeIndex e₃ = φ.vertexIndex A := by
  classical
  have hdeg := φ.degree_le_of_isChangeMinimalAt hcm
  rw [ndDegree_eq_ncard_ndEdges, Set.ncard_eq_three] at hnd
  obtain ⟨x, y, z, hxy, hxz, hyz, h⟩ := hnd
  have key : ∀ p q s : E(G), G.ndEdges A.val = {p, q, s} → p ≠ q → p ≠ s → q ≠ s →
      φ.edgeMap p = φ.edgeMap q →
      ∃ e₁ e₂ e₃ : E(G), G.ndEdges A.val = {e₁, e₂, e₃} ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
        φ.edgeMap e₁ = φ.edgeMap e₂ ∧ φ.edgeMap e₁ ≠ φ.edgeMap e₃ ∧
        T.degree (φ.vertexMap A).val = 2 ∧
        φ.edgeIndex e₁ + φ.edgeIndex e₂ = φ.vertexIndex A ∧
        φ.edgeIndex e₃ = φ.vertexIndex A := by
    intro p q s hs hpq hps hqs hφ
    have hp : G.Inc p.val A.val := (show p ∈ G.ndEdges A.val by rw [hs]; simp).1
    have hq : G.Inc q.val A.val := (show q ∈ G.ndEdges A.val by rw [hs]; simp).1
    have hs' : G.Inc s.val A.val := (show s ∈ G.ndEdges A.val by rw [hs]; simp).1
    have hreq := φ.r_eq_of_ndEdges_eq_triple hdng hpq hps hqs hs
    have := φ.edgeIndex_le_vertexIndex hs'
    have := φ.edgeIndex_pos p
    have hpq' := φ.edgeIndex_add_le_vertexIndex hp hq hpq hφ
    have hps' : φ.edgeMap p ≠ φ.edgeMap s := fun h' ↦ by
      have := φ.edgeIndex_add_le_vertexIndex hp hs' hps h'
      omega
    have hdeg2 := card_le_degree (x := (φ.vertexMap A).val) {φ.edgeMap p, φ.edgeMap s} (by
      simp [φ.map_inc hp, φ.map_inc hs'])
    rw [Finset.card_pair hps'] at hdeg2
    exact ⟨p, q, s, hs, hpq, hps, hqs, hφ, hps', by omega, by omega, by omega⟩
  have hperm1 : ({x, y, z} : Set E(G)) = {x, z, y} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hperm2 : ({x, y, z} : Set E(G)) = {y, z, x} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  by_cases h1 : φ.edgeMap x = φ.edgeMap y
  · exact key x y z h hxy hxz hyz h1
  by_cases h2 : φ.edgeMap x = φ.edgeMap z
  · exact key x z y (h.trans hperm1) hxz hxy hyz.symm h2
  by_cases h3 : φ.edgeMap y = φ.edgeMap z
  · exact key y z x (h.trans hperm2) hyz hxy.symm hxz.symm h3
  -- Three distinct images would give `val v ≥ 3`.
  exfalso
  have hx : G.Inc x.val A.val := (show x ∈ G.ndEdges A.val by rw [h]; simp).1
  have hy : G.Inc y.val A.val := (show y ∈ G.ndEdges A.val by rw [h]; simp).1
  have hz : G.Inc z.val A.val := (show z ∈ G.ndEdges A.val by rw [h]; simp).1
  have hdeg3 := card_le_degree (x := (φ.vertexMap A).val)
    {φ.edgeMap x, φ.edgeMap y, φ.edgeMap z} (by
    simp [φ.map_inc hx, φ.map_inc hy, φ.map_inc hz])
  rw [Finset.card_eq_three.mpr ⟨_, _, _, h1, h2, h3, rfl⟩] at hdeg3
  omega

omit [Finite V(T)] in
/-- DV19, Prop. 57, case (r1-nd2): `φ` is injective on `E_nd(A)`, `val v = 2`, and with a
labelling `|e₁| = |A|` and `|e₂| = |A| - 1`: `|e₁| + |e₂| = 2|A| - 1` with `|eᵢ| ≤ |A|`. -/
theorem local_r1_nd2_of_isChangeMinimalAt (hr : φ.r A = 1) (hnd : G.ndDegree A.val = 2) :
    Set.InjOn φ.edgeMap (G.ndEdges A.val) ∧ T.degree (φ.vertexMap A).val = 2 ∧
      ∃ e₁ e₂ : E(G), G.ndEdges A.val = {e₁, e₂} ∧ e₁ ≠ e₂ ∧
        φ.edgeIndex e₁ = φ.vertexIndex A ∧ φ.edgeIndex e₂ + 1 = φ.vertexIndex A := by
  classical
  rw [ndDegree_eq_ncard_ndEdges, Set.ncard_eq_two] at hnd
  obtain ⟨x, y, hxy, h⟩ := hnd
  have hx : G.Inc x.val A.val := (show x ∈ G.ndEdges A.val by rw [h]; simp).1
  have hy : G.Inc y.val A.val := (show y ∈ G.ndEdges A.val by rw [h]; simp).1
  have hreq := φ.r_eq_of_ndEdges_eq_pair hdng hxy h
  have := φ.edgeIndex_le_vertexIndex hx
  have := φ.edgeIndex_le_vertexIndex hy
  have := φ.edgeIndex_pos x
  have := φ.edgeIndex_pos y
  have hφ : φ.edgeMap x ≠ φ.edgeMap y := fun hφ ↦ by
    have := φ.edgeIndex_add_le_vertexIndex hx hy hxy hφ
    omega
  have hdeg := φ.degree_le_of_isChangeMinimalAt hcm
  have hdeg2 := card_le_degree (x := (φ.vertexMap A).val) {φ.edgeMap x, φ.edgeMap y} (by
    simp [φ.map_inc hx, φ.map_inc hy])
  rw [Finset.card_pair hφ] at hdeg2
  refine ⟨?_, by omega, ?_⟩
  · rw [h]
    rintro a (rfl | rfl) b (rfl | rfl) hab
    all_goals first | rfl | exact absurd hab hφ | exact absurd hab.symm hφ
  · by_cases hxm : φ.edgeIndex x = φ.vertexIndex A
    · exact ⟨x, y, h, hxy, hxm, by omega⟩
    · exact ⟨y, x, by rw [h, Set.pair_comm], hxy.symm, by omega, by omega⟩

omit [Finite V(T)] in
/-- DV19, Prop. 57, read off for one edge `s` of `T`: at most two non-dangling edges at `A` lie
above `s`, and two only in the cases (r1-nd3) and (r2-nd2). This is what Lemma 86 uses. -/
theorem ncard_ndEdges_edgeMap_le_of_isChangeMinimalAt
    (hnd : G.ndDegree A.val = 2 ∨ G.ndDegree A.val = 3)
    (s : E(T)) :
    {e ∈ G.ndEdges A.val | φ.edgeMap e = s}.ncard ≤ 2 ∧
      (2 ≤ {e ∈ G.ndEdges A.val | φ.edgeMap e = s}.ncard →
        (φ.r A = 1 ∧ G.ndDegree A.val = 3) ∨ (φ.r A = 2 ∧ G.ndDegree A.val = 2)) := by
  -- Where `φ` is injective on `E_nd(A)`, at most one edge lies above `s`.
  have hinj : Set.InjOn φ.edgeMap (G.ndEdges A.val) →
      {e ∈ G.ndEdges A.val | φ.edgeMap e = s}.ncard ≤ 1 := fun hi ↦
    Set.ncard_le_one (Set.toFinite _) |>.mpr fun a ha b hb ↦ hi ha.1 hb.1 (ha.2.trans hb.2.symm)
  rcases local_cases_of_isChangeMinimalAt hcm hdng hnd with
    ⟨hr, h3⟩ | ⟨hr, h2⟩ | ⟨hr, h3⟩ | ⟨hr, h2⟩ | ⟨hr, h2⟩
  · have := hinj (local_r0_nd3_of_isChangeMinimalAt hcm hdng hr h3).1; omega
  · have := hinj (local_r0_nd2_of_isChangeMinimalAt hcm hdng hr h2).1; omega
  · obtain ⟨e₁, e₂, e₃, hE, h12, -, -, hφ12, hφ13, -⟩ :=
      local_r1_nd3_of_isChangeMinimalAt hcm hdng hr h3
    refine ⟨?_, fun _ ↦ .inl ⟨hr, h3⟩⟩
    by_cases h3s : φ.edgeMap e₃ = s
    · have hsub : {e ∈ G.ndEdges A.val | φ.edgeMap e = s} ⊆ {e₃} := by
        rintro e ⟨he, hes⟩
        rw [hE] at he
        rcases he with rfl | rfl | rfl
        · exact absurd (hes.trans h3s.symm) hφ13
        · exact absurd ((hφ12.trans hes).trans h3s.symm) hφ13
        · rfl
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_singleton] at this
      omega
    · have hsub : {e ∈ G.ndEdges A.val | φ.edgeMap e = s} ⊆ {e₁, e₂} := by
        rintro e ⟨he, hes⟩
        rw [hE] at he
        rcases he with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd hes h3s
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_pair h12).le
  · have := hinj (local_r1_nd2_of_isChangeMinimalAt hcm hdng hr h2).1; omega
  · obtain ⟨-, -, -, e₁, e₂, hE, h12, -⟩ := local_r2_of_isChangeMinimalAt hcm hdng (.inl h2) hr
    refine ⟨?_, fun _ ↦ .inr ⟨hr, h2⟩⟩
    have hsub : {e ∈ G.ndEdges A.val | φ.edgeMap e = s} ⊆ {e₁, e₂} := fun e he ↦ hE ▸ he.1
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_pair h12).le

end LocalPropertiesAt

section LocalProperties

variable {φ} (hG : G.Connected) (hT : T.IsTree) (hcm : φ.IsChangeMinimal)
  (hdng : φ.DanglingNoGlue) {A : V(G)}

-- Prop. 57 needs neither `G.Connected` nor that `T` is a tree; Cor. 58 needs both.
include hcm hdng

omit [Finite V(T)] in
/-- DV19, Prop. 57, case (r2-nd2): `r_φ(A) = 2` forces `nd(A) = 2`, `φ(e₁) = φ(e₂)`, `val v = 1`,
`|e₁| = |e₂| = 1` and `|A| = 2`.

`r_φ(A) ≤ ch v = 3 - val v` and `A` has an edge, so `val v = 1` and every edge at `A` lies above
the edge `t` at `v`; then `nd(A) - 2 + |A| ≤ r_φ(A) = 2` with `∑ |eᵢ| ≤ |A|` decides. -/
theorem local_r2 (hnd : G.ndDegree A.val = 2 ∨ G.ndDegree A.val = 3) (hr : φ.r A = 2) :
    G.ndDegree A.val = 2 ∧ T.degree (φ.vertexMap A).val = 1 ∧ φ.vertexIndex A = 2 ∧
      ∃ e₁ e₂ : E(G), G.ndEdges A.val = {e₁, e₂} ∧ e₁ ≠ e₂ ∧ φ.edgeMap e₁ = φ.edgeMap e₂ ∧
        φ.edgeIndex e₁ = 1 ∧ φ.edgeIndex e₂ = 1 :=
  local_r2_of_isChangeMinimalAt (hcm _) hdng hnd hr

omit [Finite V(T)] in
/-- DV19, Prop. 57: the five cases are all the possibilities. `0 ≤ r_φ(A) ≤ 3 - val v ≤ 2`, since
`A` has an edge; and `r_φ(A) = 2` forces `nd(A) = 2` (`local_r2`). -/
theorem local_cases (hnd : G.ndDegree A.val = 2 ∨ G.ndDegree A.val = 3) :
    (φ.r A = 0 ∧ G.ndDegree A.val = 3) ∨ (φ.r A = 0 ∧ G.ndDegree A.val = 2) ∨
      (φ.r A = 1 ∧ G.ndDegree A.val = 3) ∨ (φ.r A = 1 ∧ G.ndDegree A.val = 2) ∨
      (φ.r A = 2 ∧ G.ndDegree A.val = 2) :=
  local_cases_of_isChangeMinimalAt (hcm _) hdng hnd

omit [Finite V(T)] in
/-- DV19, Prop. 57, case (r0-nd3): `φ` is injective on `E_nd(A)`, `val v = 3`, and
`|e₁| + |e₂| + |e₃| = 2|A| + 1`.

Two edges above one edge of `T` would have `|eᵢ| + |eⱼ| ≤ |A|`, leaving `|e_k| ≥ |A| + 1`; so the
three images are distinct, and `3 ≤ val v ≤ 3 - r_φ(A) = 3`. -/
theorem local_r0_nd3 (hr : φ.r A = 0) (hnd : G.ndDegree A.val = 3) :
    Set.InjOn φ.edgeMap (G.ndEdges A.val) ∧ T.degree (φ.vertexMap A).val = 3 ∧
      ∑ᶠ (e : E(G)) (_ : e ∈ G.ndEdges A.val), φ.edgeIndex e = 2 * φ.vertexIndex A + 1 :=
  local_r0_nd3_of_isChangeMinimalAt (hcm _) hdng hr hnd

omit [Finite V(T)] in
/-- DV19, Prop. 57, case (r0-nd2): `φ` is injective on `E_nd(A)`, `val v ∈ {2, 3}`, and
`|e₁| = |A| = |e₂|`: `|e₁| + |e₂| = 2|A|` with `|eᵢ| ≤ |A|`. -/
theorem local_r0_nd2 (hr : φ.r A = 0) (hnd : G.ndDegree A.val = 2) :
    Set.InjOn φ.edgeMap (G.ndEdges A.val) ∧
      (T.degree (φ.vertexMap A).val = 2 ∨ T.degree (φ.vertexMap A).val = 3) ∧
      ∀ e ∈ G.ndEdges A.val, φ.edgeIndex e = φ.vertexIndex A :=
  local_r0_nd2_of_isChangeMinimalAt (hcm _) hdng hr hnd

omit [Finite V(T)] in
/-- DV19, Prop. 57, case (r1-nd3): with a labelling `e₁, e₂, e₃` of `E_nd(A)`,
`φ(e₁) = φ(e₂) ≠ φ(e₃)`, `val v = 2`, and `|e₁| + |e₂| = |A| = |e₃|`.

`val v ≤ 3 - r_φ(A) = 2`, so two of the three edges lie above one edge of `T`; their indices add
up to at most `|A|`, and `|e₁| + |e₂| + |e₃| = 2|A|` gives the rest. -/
theorem local_r1_nd3 (hr : φ.r A = 1) (hnd : G.ndDegree A.val = 3) :
    ∃ e₁ e₂ e₃ : E(G), G.ndEdges A.val = {e₁, e₂, e₃} ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      φ.edgeMap e₁ = φ.edgeMap e₂ ∧ φ.edgeMap e₁ ≠ φ.edgeMap e₃ ∧
      T.degree (φ.vertexMap A).val = 2 ∧
      φ.edgeIndex e₁ + φ.edgeIndex e₂ = φ.vertexIndex A ∧ φ.edgeIndex e₃ = φ.vertexIndex A :=
  local_r1_nd3_of_isChangeMinimalAt (hcm _) hdng hr hnd

omit [Finite V(T)] in
/-- DV19, Prop. 57, case (r1-nd2): `φ` is injective on `E_nd(A)`, `val v = 2`, and with a
labelling `|e₁| = |A|` and `|e₂| = |A| - 1`: `|e₁| + |e₂| = 2|A| - 1` with `|eᵢ| ≤ |A|`. -/
theorem local_r1_nd2 (hr : φ.r A = 1) (hnd : G.ndDegree A.val = 2) :
    Set.InjOn φ.edgeMap (G.ndEdges A.val) ∧ T.degree (φ.vertexMap A).val = 2 ∧
      ∃ e₁ e₂ : E(G), G.ndEdges A.val = {e₁, e₂} ∧ e₁ ≠ e₂ ∧
        φ.edgeIndex e₁ = φ.vertexIndex A ∧ φ.edgeIndex e₂ + 1 = φ.vertexIndex A :=
  local_r1_nd2_of_isChangeMinimalAt (hcm _) hdng hr hnd

omit [Finite V(T)] in
/-- DV19, Prop. 57, read off for one edge `s` of `T`: at most two non-dangling edges at `A` lie
above `s`, and two only in the cases (r1-nd3) and (r2-nd2). This is what Lemma 86 uses. -/
theorem ncard_ndEdges_edgeMap_le (hnd : G.ndDegree A.val = 2 ∨ G.ndDegree A.val = 3)
    (s : E(T)) :
    {e ∈ G.ndEdges A.val | φ.edgeMap e = s}.ncard ≤ 2 ∧
      (2 ≤ {e ∈ G.ndEdges A.val | φ.edgeMap e = s}.ncard →
        (φ.r A = 1 ∧ G.ndDegree A.val = 3) ∨ (φ.r A = 2 ∧ G.ndDegree A.val = 2)) :=
  ncard_ndEdges_edgeMap_le_of_isChangeMinimalAt (hcm _) hdng hnd s

omit hcm hdng [Finite V(T)] in
include hG hT hcm hdng in
/-- DV19, Corollary 58 (image of a path), in the form in which it is used. A path of `G` through
non-dangling vertices whose images are not monovalent, and whose interior vertices have `nd = 2`,
maps to a path of `T`, edge by edge.

Lemma 60 applies the corollary to sub-paths of an edge of `H`, whose interior vertices have `nd =
2`. -/
theorem exists_isPath_map {x y : V(G)} (p : G.Walk x.val y.val) (hp : p.IsPath)
    (hv : ∀ z ∈ p.support, ∀ hz : z ∈ V(G), ¬ G.IsDanglingVertex z ∧
      2 ≤ T.degree (φ.vertexMap ⟨z, hz⟩).val)
    (hnd : ∀ z ∈ p.support, z ≠ x.val → z ≠ y.val → G.ndDegree z = 2) :
    ∃ q : T.Walk (φ.vertexMap x).val (φ.vertexMap y).val, q.IsPath ∧
      q.edgesAttach = p.edgesAttach.map φ.edgeMap := by
  classical
  -- An edge between two non-dangling vertices is non-dangling: a dangling edge has a dangling
  -- end, the end in its tree side.
  have hndE : ∀ {e : β} {a b : α}, G.IsLink e a b → ¬ G.IsDanglingVertex a →
      ¬ G.IsDanglingVertex b → ¬ G.IsDanglingEdge e := by
    intro e a b hab ha hb hd
    obtain ⟨c, z, K, hcz, hK, hc, -⟩ := hd.exists_isTree hG
    have hcd := isDanglingVertex_of_mem_vertexSet_isTree hG hd hcz hK hc
    rcases hcz.inc_left.eq_or_eq_of_isLink hab with rfl | rfl
    · exact ha hcd
    · exact hb hcd
  -- At a vertex with `nd = 2` and `val φ(B) ≥ 2`, the two non-dangling edges have distinct
  -- images: cases (r0-nd2) and (r1-nd2) of Prop. 57, while (r2-nd2) has `val φ(B) = 1`.
  have hstep : ∀ (B : V(G)) (e f : E(G)), G.Inc e.val B.val → G.Inc f.val B.val → e ≠ f →
      ¬ G.IsDanglingEdge e.val → ¬ G.IsDanglingEdge f.val → G.ndDegree B.val = 2 →
      2 ≤ T.degree (φ.vertexMap B).val → φ.edgeMap e ≠ φ.edgeMap f := by
    intro B e f he hf hef hde hdf hnd2 hv2
    have heN : e ∈ G.ndEdges B.val := by exact ⟨he, hde⟩
    have hfN : f ∈ G.ndEdges B.val := by exact ⟨hf, hdf⟩
    have hinj : Set.InjOn φ.edgeMap (G.ndEdges B.val) := by
      rcases local_cases hcm hdng (A := B) (Or.inl hnd2) with h | h | h | h | h
      · omega
      · exact (local_r0_nd2 hcm hdng h.1 hnd2).1
      · omega
      · exact (local_r1_nd2 hcm hdng h.1 hnd2).1
      · have := (local_r2 hcm hdng (Or.inl hnd2) h.1).2.1
        omega
    exact fun h ↦ hef (hinj heN hfN h)
  -- Map the path edge by edge; the image does not backtrack, so it is a path of the tree `T`.
  suffices H : ∀ (a b : α) (p : G.Walk a b) (ha : a ∈ V(G)) (hb : b ∈ V(G)), p.IsPath →
      (∀ z ∈ p.support, ∀ hz : z ∈ V(G), ¬ G.IsDanglingVertex z ∧
        2 ≤ T.degree (φ.vertexMap ⟨z, hz⟩).val) →
      (∀ z ∈ p.support, z ≠ a → z ≠ b → G.ndDegree z = 2) →
      ∃ q : T.Walk (φ.vertexMap ⟨a, ha⟩).val (φ.vertexMap ⟨b, hb⟩).val, q.IsPath ∧
        q.edgesAttach = p.edgesAttach.map φ.edgeMap from
    H x.val y.val p x.prop y.prop hp hv hnd
  intro a b p
  induction p with
  | nil => exact fun ha _ _ _ _ ↦ ⟨.nil, by simp, by simp⟩
  | @cons a c b e h p ih =>
    intro ha hb hp hv hnd
    have hc : c ∈ V(G) := h.right_mem
    have hp0 := hp
    rw [Walk.isPath_cons] at hp
    obtain ⟨q, hq, hqe⟩ := ih hc hb hp.1 (fun z hz ↦ hv z (by simp [hz]))
      fun z hz hzc hzb ↦ hnd z (by simp [hz]) (fun hza ↦ hp.2 (hza ▸ hz)) hzb
    have hl : T.IsLink (φ.edgeMap ⟨e, h.edge_mem⟩).val (φ.vertexMap ⟨a, ha⟩).val
        (φ.vertexMap ⟨c, hc⟩).val := φ.map_isLink (e := ⟨e, h.edge_mem⟩) (x := ⟨a, ha⟩)
          (y := ⟨c, hc⟩) h
    have hhead : q.edges.head? ≠ some (φ.edgeMap ⟨e, h.edge_mem⟩).val := by
      rw [← Walk.edgesAttach_unattach q, hqe]
      cases p with
      | nil => simp
      | @cons c d b f h' p' =>
        simp only [Walk.edgesAttach_cons, List.map_cons, List.unattach_cons, List.head?_cons,
          ne_eq, Option.some.injEq]
        intro hφ
        have hd : d ∈ V(G) := h'.right_mem
        have hef : e ≠ f := by
          have := ((Walk.isTrail_cons _ _ _).mp hp0.isTrail).2
          simp only [Walk.edges_cons, List.mem_cons, not_or] at this
          exact this.1
        have hcb : c ≠ b := fun hcb ↦ ((Walk.isPath_cons _ _ _).mp hp.1).2
          (hcb ▸ p'.end_mem_support)
        have hcs : c ∈ (Walk.cons f h' p').support := by simp
        refine hstep ⟨c, hc⟩ ⟨f, h'.edge_mem⟩ ⟨e, h.edge_mem⟩ h'.inc_left h.inc_right
          (fun h'' ↦ hef (congrArg Subtype.val h'').symm)
          (hndE h' (hv c (by simp) hc).1 (hv d (by simp) hd).1)
          (hndE h (hv a (by simp) ha).1 (hv c (by simp) hc).1)
          (hnd c (by simp) (fun hca ↦ hp.2 (hca ▸ hcs)) hcb) (hv c (by simp) hc).2
          (Subtype.ext hφ)
    refine ⟨.cons _ hl q, (Walk.isPath_cons _ _ _).mpr
      ⟨hq, hT.2.notMem_support_of_isLink hl hq hhead⟩, ?_⟩
    rw [Walk.edgesAttach_cons, Walk.edgesAttach_cons, List.map_cons, hqe]

end LocalProperties

omit [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)] in
/-- Under full rank no column of `A_φ` is zero, so some edge of `H(φ)` passes over each edge of
`T`. -/
theorem HasFullRank.exists_passesOver [Fintype E(T)] (hfr : φ.HasFullRank) (t : E(T)) :
    ∃ h, φ.PassesOver h t := by
  by_contra hno
  push Not at hno
  apply hfr.linearIndependent.ne_zero t
  funext h
  simp only [Matrix.col_apply, Pi.zero_apply, edgeLengthMatrix]
  refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
  have : ¬ (e.val ∈ h.val ∧ φ.edgeMap e = t) := fun he ↦ hno h ⟨e, he.1, he.2⟩
  have := isEmpty_Prop.mpr this
  exact finsum_of_isEmpty _

omit [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)] in
/-- If the columns of two edges `t ≠ t'` of `T` vanish outside one row `h`, then `φ` does not have
full rank. -/
theorem not_hasFullRank_of_forall_ne [Fintype E(T)] {t t' : E(T)} (htt' : t ≠ t')
    (h : E(combinatorialType G))
    (hzero : ∀ h', h' ≠ h → φ.edgeLengthMatrix h' t = 0 ∧ φ.edgeLengthMatrix h' t' = 0) :
    ¬ φ.HasFullRank := by
  classical
  intro hfr
  have hli := hfr.linearIndependent
  have key := linearIndependent_iff'.mp hli {t, t'}
    (fun i ↦ if i = t then φ.edgeLengthMatrix h t' else -φ.edgeLengthMatrix h t) (by
      rw [Finset.sum_pair htt']
      funext h''
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply,
        htt'.symm, ite_true, ite_false]
      by_cases hh : h'' = h
      · rw [hh]; ring
      · rw [(hzero h'' hh).1, (hzero h'' hh).2]; ring)
  have h2 := key t' (by simp)
  simp only [htt'.symm, ite_false, neg_eq_zero] at h2
  apply hli.ne_zero t
  funext h''
  simp only [Matrix.col_apply, Pi.zero_apply]
  by_cases hh : h'' = h
  · rw [hh]; exact h2
  · exact (hzero h'' hh).1

omit [Finite V(T)] in
/-- The proof of Lemma 59, with one more conclusion: an edge of `H(φ)` passing over `t` lies
entirely above `t` (it is the chain `{e₁, e₂}`). -/
private theorem passesOver_of_leaf_aux (hG : G.Connected) (hT : T.IsTree) [Fintype E(T)]
    (hdng : φ.DanglingNoGlue) (hnr : φ.NoReturn) (hfr : φ.HasFullRank) {u v : V(T)}
    (hcmu : φ.IsChangeMinimalAt u) (hcmv : φ.IsChangeMinimalAt v) {t t' : E(T)} (htt' : t ≠ t')
    (hu : T.degree u.val = 2) (hv : T.degree v.val = 1) (htu : T.Inc t.val u.val)
    (ht'u : T.Inc t'.val u.val) (htv : T.Inc t.val v.val) :
    (∃! h, φ.PassesOver h t) ∧ (∃! h, φ.PassesOver h t') ∧
      (∀ h, φ.PassesOver h t → ∃ x, (combinatorialType G).IsLoopAt h.val x) ∧
      (∀ h, φ.PassesOver h t' → h.val ∈ (combinatorialType G).bridgeSet) ∧
      ∀ h, φ.PassesOver h t → ∀ e : E(G), e.val ∈ h.val → φ.edgeMap e = t := by
  -- The paper's proof. Above `v` there is one non-dangling vertex `A`, with two edges
  -- `e₁ = AB₁`, `e₂ = AB₂` of index 1 (Rem. 51); they are the non-dangling edges above `t`, and
  -- by no-return `B₁, B₂` are the non-dangling vertices above `u`, each with `nd ∈ {2, 3}`. If
  -- both have `nd = 2`, the edge of `H` through `e₁` carries every non-dangling edge above `t`
  -- and `t'`, against full rank. So one has `nd = 3`, and by case (r1-nd3) of Prop. 57
  -- `B₁ = B₂ = B` with `E_nd(B) = {e₁, e₂, e₃}`, `φ(e₃) = t'`: the chain `{e₁, e₂}` is a loop at
  -- `B`, and in `H` minus the chain of `e₃` the vertex `B` keeps only that loop.
  classical
  have := Fintype.ofFinite E(G)
  have hT' : T.IsForest := hT.2
  have := hT'.loopless
  have huv : u ≠ v := fun h ↦ by rw [h] at hu; omega
  -- `t` joins `u` and `v`, and `t, t'` are the two edges at `u`.
  have htuv : T.IsLink t.val u.val v.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet t.prop
    rcases htu.eq_or_eq_of_isLink hab with h1 | h1 <;>
      rcases htv.eq_or_eq_of_isLink hab with h2 | h2
    · exact absurd (Subtype.ext (h1.trans h2.symm)) huv
    · rw [h1, h2]; exact hab
    · rw [h1, h2]; exact hab.symm
    · exact absurd (Subtype.ext (h1.trans h2.symm)) huv
  obtain ⟨s₁, s₂, -, hus⟩ := exists_inc_iff_of_degree_eq_two hu
  have hu2 : ∀ s : E(T), T.Inc s.val u.val → s = t ∨ s = t' := by
    intro s hs
    rcases (hus t).mp htu with h1 | h1 <;> rcases (hus t').mp ht'u with h2 | h2 <;>
      rcases (hus s).mp hs with h3 | h3 <;>
      first | exact Or.inl (h3.trans h1.symm) | exact Or.inr (h3.trans h2.symm) |
        exact absurd (h1.trans h2.symm) htt'
  obtain ⟨t₀, ht₀⟩ := exists_inc_iff_of_degree_eq_one hv
  have hvt : ∀ s : E(T), T.Inc s.val v.val → s = t := fun s hs ↦
    ((ht₀ s).mp hs).trans ((ht₀ t).mp htv).symm
  -- A non-dangling vertex `A` above the leaf `v` (Rem. 51): `ch v = 2` comes from it.
  obtain ⟨A, hAv, hAnd⟩ : ∃ A : V(G), φ.vertexMap A = v ∧ ¬ G.IsDanglingVertex A.val := by
    by_contra hno
    push Not at hno
    have hch := hcmv
    rw [IsChangeMinimalAt, hv] at hch
    have : φ.change v = 0 := by
      have := Fintype.ofFinite V(G)
      rw [change, finsum_cond_eq_sum_of_cond_iff _ (t := {B | φ.vertexMap B = v}) (by simp)]
      exact Finset.sum_eq_zero fun B hB ↦
        φ.r_eq_zero_of_isDanglingVertex_of_isChangeMinimalAt hG
          (by rw [show φ.vertexMap B = v by simpa using hB]; exact hcmv) hfr
          (hno B (by simpa using hB))
    omega
  obtain ⟨-, hdegA, -, hAuniq, hidx1⟩ :=
    IsChangeMinimalAt.of_degree_eq_one φ hG hv hcmv hAv hAnd
  obtain ⟨hincA, hdegA'⟩ :=
    deleteDangling_incidenceSet_eq_of_degree_eq_one φ hG hv hcmv hAv hAnd
  obtain ⟨e₁, e₂, he12, hAe⟩ := exists_inc_iff_of_degree_eq_two hdegA
  have he₁A : G.Inc e₁.val A.val := (hAe e₁).mpr (Or.inl rfl)
  have he₂A : G.Inc e₂.val A.val := (hAe e₂).mpr (Or.inr rfl)
  have hφA : ∀ e : E(G), G.Inc e.val A.val → φ.edgeMap e = t := fun e he ↦ by
    have := φ.map_inc he
    rw [hAv] at this
    exact hvt _ this
  have hndA : ∀ e : E(G), G.Inc e.val A.val → G.deleteDangling.Inc e.val A.val := fun e he ↦
    (show e.val ∈ G.deleteDangling.incidenceSet A.val by rw [hincA]; exact he)
  have hmemE : ∀ f : E(G), ¬ G.IsDanglingEdge f.val → ∀ x, G.Inc f.val x →
      G.deleteDangling.Inc f.val x := fun f hf x hx ↦ hx.deleteDangling hf
  -- The non-dangling edges above `t` are `e₁` and `e₂`.
  have hover_t : ∀ f : E(G), f.val ∈ E(G.deleteDangling) → φ.edgeMap f = t →
      f = e₁ ∨ f = e₂ := by
    intro f hf hft
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet f.prop
    have hl := φ.map_isLink (e := f) (x := ⟨a, hab.left_mem⟩) (y := ⟨b, hab.right_mem⟩) hab
    rw [hft] at hl
    rcases htv.eq_or_eq_of_isLink hl with h | h
    · have := hAuniq ⟨a, hab.left_mem⟩ (Subtype.ext h.symm)
        (not_isDanglingVertex_of_inc hf hab.inc_left)
      exact (hAe f).mp (by rw [← this]; exact hab.inc_left)
    · have := hAuniq ⟨b, hab.right_mem⟩ (Subtype.ext h.symm)
        (not_isDanglingVertex_of_inc hf hab.inc_right)
      exact (hAe f).mp (by rw [← this]; exact hab.inc_right)
  -- The other ends `B₁`, `B₂` of `e₁`, `e₂` lie above `u` and are non-dangling.
  obtain ⟨b₁, hb₁⟩ := he₁A
  obtain ⟨b₂, hb₂⟩ := he₂A
  have he₁A : G.Inc e₁.val A.val := hb₁.inc_left
  have he₂A : G.Inc e₂.val A.val := hb₂.inc_left
  have hend : ∀ (e : E(G)) (b : α) (hb : G.IsLink e.val A.val b), G.Inc e.val A.val →
      φ.vertexMap ⟨b, hb.right_mem⟩ = u := fun e b hb _ ↦ by
    have hl := φ.map_isLink (e := e) (x := A) (y := ⟨b, hb.right_mem⟩) hb
    rw [hφA e hb.inc_left, hAv] at hl
    exact Subtype.ext (htuv.symm.right_unique hl).symm
  set B₁ : V(G) := ⟨b₁, hb₁.right_mem⟩
  set B₂ : V(G) := ⟨b₂, hb₂.right_mem⟩
  have hB₁u : φ.vertexMap B₁ = u := hend e₁ b₁ hb₁ he₁A
  have hB₂u : φ.vertexMap B₂ = u := hend e₂ b₂ hb₂ he₂A
  have he₁E := (hndA e₁ he₁A).edge_mem
  have he₂E := (hndA e₂ he₂A).edge_mem
  have hB₁nd : ¬ G.IsDanglingVertex B₁.val := not_isDanglingVertex_of_inc he₁E hb₁.inc_right
  have hB₂nd : ¬ G.IsDanglingVertex B₂.val := not_isDanglingVertex_of_inc he₂E hb₂.inc_right
  -- A vertex `C` above `u` met by `e₁` (or `e₂`) is `B₁` (or `B₂`).
  have hA_ne : ∀ C : V(G), φ.vertexMap C = u → C ≠ A := fun C hC hCA ↦
    huv (hC.symm.trans (hCA ▸ hAv))
  have hend₁ : ∀ C : V(G), φ.vertexMap C = u → G.Inc e₁.val C.val → C = B₁ := fun C hC hi ↦ by
    rcases hi.eq_or_eq_of_isLink hb₁ with h | h
    · exact absurd (Subtype.ext h) (hA_ne C hC)
    · exact Subtype.ext h
  have hend₂ : ∀ C : V(G), φ.vertexMap C = u → G.Inc e₂.val C.val → C = B₂ := fun C hC hi ↦ by
    rcases hi.eq_or_eq_of_isLink hb₂ with h | h
    · exact absurd (Subtype.ext h) (hA_ne C hC)
    · exact Subtype.ext h
  -- By no-return, the non-dangling vertices above `u` are `B₁` and `B₂`.
  have hBu : ∀ C : V(G), φ.vertexMap C = u → ¬ G.IsDanglingVertex C.val → C = B₁ ∨ C = B₂ := by
    intro C hCu hCnd
    have hnr' := hnr C hCnd (by rw [hCu, hu]; omega)
    obtain ⟨f, hfC, hft⟩ : ∃ f ∈ G.ndEdges C.val, φ.edgeMap f = t := by
      by_contra hno
      push Not at hno
      have hsub : φ.edgeMap '' G.ndEdges C.val ⊆ {t'} := by
        rintro _ ⟨f, hf, rfl⟩
        have := φ.map_inc hf.1
        rw [hCu] at this
        rcases hu2 _ this with h | h
        · exact absurd h (hno f hf)
        · exact h
      have := Set.ncard_le_ncard hsub (Set.finite_singleton t')
      rw [Set.ncard_singleton] at this
      unfold NoReturnAt at hnr'
      omega
    rcases hover_t f (hmemE f hfC.2 _ hfC.1).edge_mem hft with rfl | rfl
    · exact Or.inl (hend₁ C hCu hfC.1)
    · exact Or.inr (hend₂ C hCu hfC.1)
  -- Above `u`, a non-dangling vertex has `nd ∈ {2, 3}`: `r ≤ 3 - val u = 1` and `∑ |e| ≤ 2|C|`.
  have hnd23 : ∀ C : V(G), φ.vertexMap C = u → ¬ G.IsDanglingVertex C.val →
      G.ndDegree C.val = 2 ∨ G.ndDegree C.val = 3 := by
    intro C hCu hCnd
    have h2 := two_le_ndDegree_of_not_isDanglingVertex hG C.prop hCnd
    have hdeg := φ.degree_le_of_isChangeMinimalAt (A := C) (by rw [hCu]; exact hcmu)
    rw [hCu, hu] at hdeg
    have hreq := DanglingNoGlue.r_eq φ hdng C
    set N : Finset E(G) := {e | e ∈ G.ndEdges C.val}
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := N) (by simp [N])] at hreq
    have htC : T.Inc t.val (φ.vertexMap C).val := by rw [hCu]; exact htu
    have ht'C : T.Inc t'.val (φ.vertexMap C).val := by rw [hCu]; exact ht'u
    have hs1 := φ.sum_edgeIndex_le_vertexIndex htC (N.filter fun e ↦ φ.edgeMap e = t)
      fun e he ↦ by
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact ⟨he.1.1, he.2⟩
    have hs2 := φ.sum_edgeIndex_le_vertexIndex ht'C (N.filter fun e ↦ ¬ φ.edgeMap e = t)
      fun e he ↦ by
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at he
        refine ⟨he.1.1, ?_⟩
        have := φ.map_inc he.1.1
        rw [hCu] at this
        exact (hu2 _ this).resolve_left he.2
    have hsplit := Finset.sum_filter_add_sum_filter_not N (fun e ↦ φ.edgeMap e = t) φ.edgeIndex
    have hcast : ∑ e ∈ N, (φ.edgeIndex e : ℤ) = ((∑ e ∈ N, φ.edgeIndex e : ℕ) : ℤ) := by
      push_cast; rfl
    have := φ.r_nonneg C
    omega
  -- Prop. 57 at a vertex above `u` with `nd = 2`: its two non-dangling edges have distinct
  -- images (cases r0-nd2, r1-nd2; r2 would need `val u = 1`).
  -- Case {nd = 3}: the vertex is `B₁ = B₂`, with `E_nd = {e₁, e₂, e₃}` and `φ(e₃) = t'`.
  have key3 : ∀ C : V(G), φ.vertexMap C = u → ¬ G.IsDanglingVertex C.val →
      G.ndDegree C.val = 3 → ∃ e₃ : E(G), G.ndEdges C.val = {e₁, e₂, e₃} ∧
        φ.edgeMap e₃ = t' := by
    intro C hCu hCnd h3
    have hcmC : φ.IsChangeMinimalAt (φ.vertexMap C) := by rw [hCu]; exact hcmu
    rcases local_cases_of_isChangeMinimalAt hcmC hdng (Or.inr h3) with h | h | h | h | h
    · have := (local_r0_nd3_of_isChangeMinimalAt hcmC hdng h.1 h3).2.1
      rw [hCu, hu] at this
      omega
    · omega
    · obtain ⟨p, q, s, hN, hpq, hps, hqs, hφpq, hφps, -, hidx, hsidx⟩ :=
        local_r1_nd3_of_isChangeMinimalAt hcmC hdng h.1 h3
      have hmem : ∀ e, e ∈ G.ndEdges C.val → φ.edgeMap e = t ∨ φ.edgeMap e = t' := by
        intro e he
        have := φ.map_inc he.1
        rw [hCu] at this
        exact hu2 _ this
      have hpN : p ∈ G.ndEdges C.val := by rw [hN]; simp
      have hqN : q ∈ G.ndEdges C.val := by rw [hN]; simp
      have hsN : s ∈ G.ndEdges C.val := by rw [hN]; simp
      have hE : ∀ e, e ∈ G.ndEdges C.val → e.val ∈ E(G.deleteDangling) := fun e he ↦
        (hmemE e he.2 _ he.1).edge_mem
      rcases hmem p hpN with hpt | hpt'
      · -- `p, q` lie above `t`, so they are `e₁, e₂`; `s` lies above `t'`.
        have hst' : φ.edgeMap s = t' := (hmem s hsN).resolve_left fun h' ↦ hφps (hpt.trans h'.symm)
        rcases hover_t p (hE p hpN) hpt with rfl | rfl <;>
          rcases hover_t q (hE q hqN) (hφpq ▸ hpt) with rfl | rfl
        · exact absurd rfl hpq
        · exact ⟨s, hN, hst'⟩
        · exact ⟨s, by rw [hN]; ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
            hst'⟩
        · exact absurd rfl hpq
      · -- `p, q` lie above `t'`, `s` above `t`: then `|s| = 1 = |C|`, but `|p| + |q| = |C|`.
        exfalso
        have hst : φ.edgeMap s = t := (hmem s hsN).resolve_right fun h' ↦ hφps (hpt'.trans h'.symm)
        have h1 := hidx1 s t htv hst
        have := φ.edgeIndex_pos p
        have := φ.edgeIndex_pos q
        omega
    · omega
    · omega
  obtain ⟨B, e₃, hNB, he₃t', hB₁, hB₂⟩ : ∃ (B : V(G)) (e₃ : E(G)),
      G.ndEdges B.val = {e₁, e₂, e₃} ∧ φ.edgeMap e₃ = t' ∧ B₁ = B ∧ B₂ = B := by
    by_cases h3 : G.ndDegree B₁.val = 3 ∨ G.ndDegree B₂.val = 3
    · -- Case {nd 3}
      have hfin : ∀ C : V(G), φ.vertexMap C = u → (∃ e₃ : E(G), G.ndEdges C.val = {e₁, e₂, e₃} ∧
          φ.edgeMap e₃ = t') → ∃ (B : V(G)) (e₃ : E(G)),
          G.ndEdges B.val = {e₁, e₂, e₃} ∧ φ.edgeMap e₃ = t' ∧ B₁ = B ∧ B₂ = B := by
        rintro C hCu ⟨e₃, hN, he₃⟩
        have h1 : e₁ ∈ G.ndEdges C.val := by rw [hN]; simp
        have h2 : e₂ ∈ G.ndEdges C.val := by rw [hN]; simp
        exact ⟨C, e₃, hN, he₃, (hend₁ C hCu h1.1).symm, (hend₂ C hCu h2.1).symm⟩
      rcases h3 with h3 | h3
      · exact hfin B₁ hB₁u (key3 B₁ hB₁u hB₁nd h3)
      · exact hfin B₂ hB₂u (key3 B₂ hB₂u hB₂nd h3)
    · -- Case {nd 2, nd 2}: the edge `h` of `H` through `e₁` carries all the non-dangling edges
      -- above `t` and `t'`, so the columns `t, t'` of `A_φ` vanish outside the row `h`.
      exfalso
      push Not at h3
      have hd1 : G.ndDegree B₁.val = 2 := (hnd23 B₁ hB₁u hB₁nd).resolve_right h3.1
      have hd2 : G.ndDegree B₂.val = 2 := (hnd23 B₂ hB₂u hB₂nd).resolve_right h3.2
      have hdeg2 : ∀ C : V(G), G.ndDegree C.val = 2 → G.deleteDangling.degree C.val = 2 :=
        fun C hC ↦ by rw [degree_eq_incidenceCount]; exact hC
      have he₂c : e₂.val ∈ chain G e₁.val :=
        mem_chain_of_inc hdegA' (hndA e₁ he₁A) (hndA e₂ he₂A)
      have hall : ∀ g : E(G), g.val ∈ E(G.deleteDangling) →
          (φ.edgeMap g = t ∨ φ.edgeMap g = t') → g.val ∈ chain G e₁.val := by
        rintro g hg (hgt | hgt')
        · rcases hover_t g hg hgt with rfl | rfl
          · exact mem_chain_self he₁E
          · exact he₂c
        · obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet g.prop
          have hl := φ.map_isLink (e := g) (x := ⟨a, hab.left_mem⟩) (y := ⟨b, hab.right_mem⟩) hab
          rw [hgt'] at hl
          have hgnd := not_isDanglingEdge_of_mem hg
          obtain ⟨c, hci, hcu⟩ : ∃ c : V(G), G.Inc g.val c.val ∧ φ.vertexMap c = u := by
            rcases ht'u.eq_or_eq_of_isLink hl with h' | h'
            · exact ⟨_, hab.inc_left, Subtype.ext h'.symm⟩
            · exact ⟨_, hab.inc_right, Subtype.ext h'.symm⟩
          rcases hBu c hcu (not_isDanglingVertex_of_inc hg hci) with rfl | rfl
          · exact mem_chain_of_inc (hdeg2 _ hd1) (hb₁.inc_right.deleteDangling
              (not_isDanglingEdge_of_mem he₁E)) (hci.deleteDangling hgnd)
          · rw [← chain_eq_of_mem he₂c]
            exact mem_chain_of_inc (hdeg2 _ hd2) (hb₂.inc_right.deleteDangling
              (not_isDanglingEdge_of_mem he₂E)) (hci.deleteDangling hgnd)
      obtain ⟨h₀, g₀, hg₀, hg₀t⟩ := HasFullRank.exists_passesOver φ hfr t
      have hh₀ : h₀.val = chain G e₁.val := by
        rw [val_eq_chain_of_mem hg₀]
        exact chain_eq_of_mem (hall g₀ (mem_edgeSet_deleteDangling_of_mem hg₀) (Or.inl hg₀t))
      refine not_hasFullRank_of_forall_ne φ htt' h₀ (fun h' hne ↦ ?_) hfr
      have hzero : ∀ s, (s = t ∨ s = t') → φ.edgeLengthMatrix h' s = 0 := by
        intro s hs
        refine finsum_eq_zero_of_forall_eq_zero fun g ↦ ?_
        have : ¬ (g.val ∈ h'.val ∧ φ.edgeMap g = s) := by
          rintro ⟨hg, rfl⟩
          have hc := hall g (mem_edgeSet_deleteDangling_of_mem hg) hs
          apply hne
          apply Subtype.ext
          rw [val_eq_chain_of_mem hg, hh₀]
          exact chain_eq_of_mem hc
        have := isEmpty_Prop.mpr this
        exact finsum_of_isEmpty _
      exact ⟨hzero t (Or.inl rfl), hzero t' (Or.inr rfl)⟩
  -- Now `e₁, e₂` join `A` to `B`, and `E_nd(B) = {e₁, e₂, e₃}` with `φ(e₃) = t'`.
  have hb₁B : b₁ = B.val := congrArg Subtype.val hB₁
  have hb₂B : b₂ = B.val := congrArg Subtype.val hB₂
  have he₃e₁ : e₃ ≠ e₁ := fun h ↦ htt' (by rw [← hφA e₁ he₁A, ← h, he₃t'])
  have he₃e₂ : e₃ ≠ e₂ := fun h ↦ htt' (by rw [← hφA e₂ he₂A, ← h, he₃t'])
  have he₃N : e₃ ∈ G.ndEdges B.val := by rw [hNB]; simp
  have he₃B : G.deleteDangling.Inc e₃.val B.val := hmemE e₃ he₃N.2 _ he₃N.1
  have hBdeg : G.deleteDangling.degree B.val = 3 := by
    rw [degree_eq_incidenceCount]
    change G.ndDegree B.val = 3
    rw [ndDegree_eq_ncard_ndEdges, hNB]
    exact Set.ncard_eq_three.mpr ⟨_, _, _, he12, he₃e₁.symm, he₃e₂.symm, rfl⟩
  have hBess : B.val ∈ essentialVertices G := ⟨he₃B.vertex_mem, by omega⟩
  have hGinc : ∀ {g : β} {z : α}, G.deleteDangling.Inc g z → G.Inc g z := fun ⟨w, hw⟩ ↦
    ⟨w, (deleteDangling_isLink.1 hw).1⟩
  -- The chain of `e₁` is `{e₁, e₂}`: its only inner vertex is `A`.
  have hc₁ : chain G e₁.val ⊆ {e₁.val, e₂.val} := by
    refine chain_subset_of_forall_chainStep (fun e f ⟨x, hx2, hex, hfx⟩ he ↦ ?_) (by simp)
    have hxA : x = A.val := by
      have hxe := hGinc hex
      rcases he with rfl | rfl
      · rcases hxe.eq_or_eq_of_isLink hb₁ with h | h
        · exact h
        · rw [h, hb₁B] at hx2; omega
      · rcases hxe.eq_or_eq_of_isLink hb₂ with h | h
        · exact h
        · rw [h, hb₂B] at hx2; omega
    have hf := hGinc hfx
    rw [hxA] at hf
    rcases (hAe ⟨f, hf.edge_mem⟩).mp hf with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  have he₂c : e₂.val ∈ chain G e₁.val := mem_chain_of_inc hdegA' (hndA e₁ he₁A) (hndA e₂ he₂A)
  have hc₃ : e₁.val ∉ chain G e₃.val ∧ e₂.val ∉ chain G e₃.val := by
    have he₃c : e₃.val ∉ chain G e₁.val := fun h ↦ by
      rcases hc₁ h with h | h
      · exact he₃e₁ (Subtype.ext h)
      · exact he₃e₂ (Subtype.ext h)
    refine ⟨fun h ↦ he₃c ?_, fun h ↦ he₃c ?_⟩
    · rw [chain_eq_of_mem h]; exact mem_chain_self he₃B.edge_mem
    · rw [← chain_eq_of_mem he₂c, chain_eq_of_mem h]; exact mem_chain_self he₃B.edge_mem
  -- An edge of `G̃` at `B` is `e₁`, `e₂` or `e₃`.
  have hatB : ∀ {g : β}, G.deleteDangling.Inc g B.val →
      g = e₁.val ∨ g = e₂.val ∨ g = e₃.val := by
    intro g hg
    have hgE : g ∈ E(G) := (hGinc hg).edge_mem
    have hgN : (⟨g, hgE⟩ : E(G)) ∈ G.ndEdges B.val :=
      ⟨hGinc hg, not_isDanglingEdge_of_mem hg.edge_mem⟩
    rw [hNB] at hgN
    rcases hgN with h | h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (congrArg Subtype.val h))
  -- The non-dangling edges above `t` lie in the chain of `e₁`, those above `t'` are `e₃`.
  have hval_t : ∀ h, φ.PassesOver h t → h.val = chain G e₁.val := by
    rintro h ⟨g, hg, hgt⟩
    rw [val_eq_chain_of_mem hg]
    rcases hover_t g (mem_edgeSet_deleteDangling_of_mem hg) hgt with rfl | rfl
    · rfl
    · exact chain_eq_of_mem he₂c
  have hval_t' : ∀ h, φ.PassesOver h t' → h.val = chain G e₃.val := by
    rintro h ⟨g, hg, hgt'⟩
    rw [val_eq_chain_of_mem hg]
    have hgE := mem_edgeSet_deleteDangling_of_mem hg
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet g.prop
    have hl := φ.map_isLink (e := g) (x := ⟨a, hab.left_mem⟩) (y := ⟨b, hab.right_mem⟩) hab
    rw [hgt'] at hl
    obtain ⟨c, hci, hcu⟩ : ∃ c : V(G), G.Inc g.val c.val ∧ φ.vertexMap c = u := by
      rcases ht'u.eq_or_eq_of_isLink hl with h' | h'
      · exact ⟨_, hab.inc_left, Subtype.ext h'.symm⟩
      · exact ⟨_, hab.inc_right, Subtype.ext h'.symm⟩
    have hcB : c = B := by
      rcases hBu c hcu (not_isDanglingVertex_of_inc hgE hci) with h | h
      · exact h.trans hB₁
      · exact h.trans hB₂
    rw [hcB] at hci
    rcases hatB (hci.deleteDangling (not_isDanglingEdge_of_mem hgE)) with h | h | h
    · exact absurd (hgt'.symm.trans ((congrArg φ.edgeMap (Subtype.ext h)).trans
        (hφA e₁ he₁A))) htt'.symm
    · exact absurd (hgt'.symm.trans ((congrArg φ.edgeMap (Subtype.ext h)).trans
        (hφA e₂ he₂A))) htt'.symm
    · rw [h]
  -- The ends of the chain of `e₁` are `B`.
  have hends : ∀ z, z ∈ chainEnds G (chain G e₁.val) → z = B.val := by
    intro z hz
    obtain ⟨g, hg, hgz⟩ := exists_inc_of_mem_chainEnds hz
    have hzess := mem_essentialVertices_of_mem_chainEnds hz
    have hgz' := hGinc hgz
    have hzA : z ≠ A.val := fun h ↦ hzess.2 (h ▸ hdegA')
    rcases hc₁ hg with rfl | rfl
    · rcases hgz'.eq_or_eq_of_isLink hb₁ with h | h
      · exact absurd h hzA
      · exact h.trans hb₁B
    · rcases hgz'.eq_or_eq_of_isLink hb₂ with h | h
      · exact absurd h hzA
      · exact h.trans hb₂B
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · -- Every edge of the chain `{e₁, e₂}` over `t` lies above `t`.
    intro h hh e he
    rw [hval_t h hh] at he
    rcases hc₁ he with h' | h'
    · rw [show e = e₁ from Subtype.ext h']; exact hφA e₁ he₁A
    · rw [show e = e₂ from Subtype.ext h']; exact hφA e₂ he₂A
  · -- Exactly one edge of `H` passes over `t`.
    obtain ⟨h₀, hh₀⟩ := HasFullRank.exists_passesOver φ hfr t
    exact ⟨h₀, hh₀, fun h hh ↦ Subtype.ext ((hval_t h hh).trans (hval_t h₀ hh₀).symm)⟩
  · -- Exactly one edge of `H` passes over `t'`.
    obtain ⟨h₀, hh₀⟩ := HasFullRank.exists_passesOver φ hfr t'
    exact ⟨h₀, hh₀, fun h hh ↦ Subtype.ext ((hval_t' h hh).trans (hval_t' h₀ hh₀).symm)⟩
  · -- The edge over `t` is a loop at `B`.
    intro h hh
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet h.prop
    have hce := (combinatorialType_isLink.mp hxy).2.2.2
    rw [hval_t h hh] at hce
    have hx := hends x (by rw [hce]; simp)
    have hy := hends y (by rw [hce]; simp)
    subst hx hy
    exact ⟨_, hxy⟩
  · -- The edge over `t'` is a bridge: in `H - h` the vertex `B` only has the loop over `t`.
    intro h hh
    have hhv := hval_t' h hh
    have hfin : h.val.Finite := (Set.toFinite E(G)).subset (hhv ▸ chain_subset_edgeSet _)
    have hess : (essentialVertices G).Finite := (Set.toFinite V(G)).subset fun x hx ↦ by
      have := hx.1
      rw [vertexSet_deleteDangling] at this
      exact this.1
    have he₃h : e₃.val ∈ h.val := hhv ▸ mem_chain_self he₃B.edge_mem
    have hBh := mem_chainEnds_of_inc hfin hess he₃h hBess he₃B
    -- `B` is a simple end of `h`.
    have hcount : (chainEnds G h.val).count B.val = 1 := by
      rw [count_chainEnds hfin hess hBess, Finset.sum_eq_single_of_mem e₃.val
        (hfin.mem_toFinset.mpr he₃h) fun g hg hne ↦ ?_]
      · simp [Graph.incMult, he₃B]
      · have hgh := hfin.mem_toFinset.mp hg
        have hni : ¬ G.deleteDangling.Inc g B.val := fun hi ↦ by
          rw [hhv] at hgh
          rcases hatB hi with rfl | rfl | rfl
          · exact hc₃.1 hgh
          · exact hc₃.2 hgh
          · exact hne rfl
        simp [Graph.incMult, hni]
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet h.prop
    obtain ⟨y', hBy'⟩ : ∃ y', (combinatorialType G).IsLink h.val B.val y' := by
      have hce := (combinatorialType_isLink.mp hxy).2.2.2
      rw [hce] at hBh
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hBh
      rcases hBh with h' | h'
      · exact ⟨y, h' ▸ hxy⟩
      · exact ⟨x, h' ▸ hxy.symm⟩
    have hy'B : y' ≠ B.val := by
      rintro rfl
      have hce := (combinatorialType_isLink.mp hBy').2.2.2
      rw [hce] at hcount
      simp at hcount
    -- Every edge of `H - h` at `B` is a loop at `B`.
    have hloop : ∀ h'' z, ((combinatorialType G).deleteEdges {h.val}).IsLink h'' B.val z →
        z = B.val := by
      intro h'' z hl
      rw [deleteEdges_isLink, Set.mem_singleton_iff] at hl
      obtain ⟨hl, hne⟩ := hl
      have hce := (combinatorialType_isLink.mp hl).2.2.2
      obtain ⟨g, hg, hgB⟩ := exists_inc_of_mem_chainEnds (show B.val ∈ chainEnds G h'' by
        rw [hce]; simp)
      obtain ⟨e', -, rfl⟩ := exists_eq_chain_of_mem_edgeSet hl.edge_mem
      rw [← chain_eq_of_mem hg] at hce hne
      rcases hatB hgB with rfl | rfl | rfl
      · exact hends z (by rw [hce]; simp)
      · rw [chain_eq_of_mem he₂c] at hce
        exact hends z (by rw [hce]; simp)
      · exact absurd hhv.symm hne
    have hwalk : ∀ a b (p : ((combinatorialType G).deleteEdges {h.val}).Walk a b), a = B.val →
        b = B.val := by
      intro a b p
      induction p with
      | nil => exact id
      | cons e hl p ih =>
        rintro rfl
        exact ih (hloop _ _ hl)
    refine mem_bridgeSet.mpr ((IsLink.isBridge_iff_not_reachable_deleteEdges hBy').mpr fun hr ↦ ?_)
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
    exact hy'B (hwalk _ _ p rfl)

omit [Finite V(T)] in
/-- DV19, Lemma 59, local form: dangling-no-glue, no-return and full rank, with change-minimality
only at the leaf `v` and at its divalent neighbour `u`. -/
theorem existsUnique_passesOver_of_leaf_of_isChangeMinimalAt (hG : G.Connected) (hT : T.IsTree)
    [Fintype E(T)] (hdng : φ.DanglingNoGlue) (hnr : φ.NoReturn) (hfr : φ.HasFullRank)
    {u v : V(T)} (hcmu : φ.IsChangeMinimalAt u) (hcmv : φ.IsChangeMinimalAt v) {t t' : E(T)}
    (htt' : t ≠ t') (hu : T.degree u.val = 2) (hv : T.degree v.val = 1)
    (htu : T.Inc t.val u.val) (ht'u : T.Inc t'.val u.val) (htv : T.Inc t.val v.val) :
    (∃! h, φ.PassesOver h t) ∧ (∃! h, φ.PassesOver h t') ∧
      (∀ h, φ.PassesOver h t → ∃ x, (combinatorialType G).IsLoopAt h.val x) ∧
      ∀ h, φ.PassesOver h t' → h.val ∈ (combinatorialType G).bridgeSet :=
  let H := passesOver_of_leaf_aux φ hG hT hdng hnr hfr hcmu hcmv htt' hu hv htu ht'u htv
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1⟩

omit [Finite V(T)] in
/-- DV19, Lemma 59. Let `φ` be change-minimal of full rank, `u` a divalent vertex of `T` with
edges `t'` and `t`, and `v` the leaf at the other end of `t`. Then exactly one edge of `H(φ)`
passes over `t` and exactly one over `t'`; the first is a loop and the second a bridge. -/
theorem existsUnique_passesOver_of_leaf (hG : G.Connected) (hT : T.IsTree) [Fintype E(T)]
    (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank) {u v : V(T)} {t t' : E(T)} (htt' : t ≠ t')
    (hu : T.degree u.val = 2) (hv : T.degree v.val = 1) (htu : T.Inc t.val u.val)
    (ht'u : T.Inc t'.val u.val) (htv : T.Inc t.val v.val) :
    (∃! h, φ.PassesOver h t) ∧ (∃! h, φ.PassesOver h t') ∧
      (∀ h, φ.PassesOver h t → ∃ x, (combinatorialType G).IsLoopAt h.val x) ∧
      ∀ h, φ.PassesOver h t' → h.val ∈ (combinatorialType G).bridgeSet :=
  φ.existsUnique_passesOver_of_leaf_of_isChangeMinimalAt hG hT
    (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)
    (IsChangeMinimal.noReturn φ hG hcm (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)) hfr
    (hcm u) (hcm v) htt' hu hv htu ht'u htv

omit [Finite V(T)] in
/-- DV19, proof of Lemma 59. In the setting of Lemma 59, the edge of `H(φ)` passing
over `t` (the loop `{e₁, e₂}` at `B`) lies entirely above `t`. -/
theorem edgeMap_eq_of_passesOver_of_leaf (hG : G.Connected) (hT : T.IsTree) [Fintype E(T)]
    (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank) {u v : V(T)} {t t' : E(T)} (htt' : t ≠ t')
    (hu : T.degree u.val = 2) (hv : T.degree v.val = 1) (htu : T.Inc t.val u.val)
    (ht'u : T.Inc t'.val u.val) (htv : T.Inc t.val v.val) {h : E(combinatorialType G)}
    (hh : φ.PassesOver h t) {e : E(G)} (he : e.val ∈ h.val) : φ.edgeMap e = t :=
  (passesOver_of_leaf_aux φ hG hT (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)
    (IsChangeMinimal.noReturn φ hG hcm (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)) hfr
    (hcm u) (hcm v) htt' hu hv htu ht'u htv).2.2.2.2 h hh e he

/-! ### Walking along a chain (for Lemma 60)

An edge of `H(φ)` is a chain of `G̃`. We walk along it with oriented edges `(g, z)`: the edge `g` of
`G̃` entering its end `z`. At a divalent vertex `z` whose image is not a leaf, the walk continues
along the other edge at `z`; no-return makes the images of consecutive edges distinct, so in a tree
the images form a path. -/

/-- Auxiliary, for DV19, Lemma 60: one step along a chain of `G̃`. The oriented edge `p = (g, z)`
(the edge `g` of `G̃` at its end `z`) is followed by `q = (g', z')` when `z` is divalent in `G̃` and
`φ(z)` is not a leaf, `g'` is the other edge of `G̃` at `z`, and `z'` is its other end. -/
private def ChainNext (p q : E(G) × V(G)) : Prop :=
  G.deleteDangling.Inc p.1.val p.2.val ∧ G.deleteDangling.degree p.2.val = 2 ∧
    T.degree (φ.vertexMap p.2).val ≠ 1 ∧ q.1 ≠ p.1 ∧
    G.deleteDangling.IsLink q.1.val p.2.val q.2.val

omit [G.Loopless] [Finite V(G)] [Finite V(T)] [Finite E(T)] in
/-- At a divalent vertex of `G̃` with edges `g₁ ≠ g₂`, every edge is `g₁` or `g₂`. -/
private theorem eq_or_eq_of_degree_deleteDangling_eq_two {x : α}
    (hx : G.deleteDangling.degree x = 2) {g₁ g₂ g : β} (h12 : g₁ ≠ g₂)
    (h1 : G.deleteDangling.Inc g₁ x) (h2 : G.deleteDangling.Inc g₂ x)
    (h : G.deleteDangling.Inc g x) : g = g₁ ∨ g = g₂ := by
  rcases exists_of_degree_eq_two hx with ⟨a, -, ha⟩ | ⟨a, b, -, -, hab⟩
  · exact absurd (((ha g₁).mp h1).trans ((ha g₂).mp h2).symm) h12
  · rcases (hab g₁).mp h1 with rfl | rfl <;> rcases (hab g₂).mp h2 with rfl | rfl <;>
      rcases (hab g).mp h with rfl | rfl <;> simp_all

omit [Finite V(G)] [Finite V(T)] [Finite E(T)] in
private theorem chainNext_rightUnique : Relator.RightUnique φ.ChainNext := by
  intro p q q' hq hq'
  have h1 : q'.1 = q.1 := Subtype.ext <|
    (eq_or_eq_of_degree_deleteDangling_eq_two hq.2.1 (fun h ↦ hq.2.2.2.1 (Subtype.ext h).symm)
      hq.1 hq.2.2.2.2.inc_left hq'.2.2.2.2.inc_left).resolve_left
      fun h ↦ hq'.2.2.2.1 (Subtype.ext h)
  have h2 : q'.2.val = q.2.val := by
    have hl := hq'.2.2.2.2
    rw [h1] at hl
    exact hl.right_unique hq.2.2.2.2
  exact (Prod.ext h1 (Subtype.ext h2)).symm

omit [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)] in
/-- An oriented edge reached by chain steps from an oriented edge of `G̃` is one. -/
private theorem exists_isLink_of_chainNext {s r : E(G) × V(G)}
    (hs : ∃ y : V(G), G.deleteDangling.IsLink s.1.val y.val s.2.val)
    (h : Relation.ReflTransGen φ.ChainNext s r) :
    ∃ y : V(G), G.deleteDangling.IsLink r.1.val y.val r.2.val := by
  induction h with
  | refl => exact hs
  | @tail p q _ hpq _ => exact ⟨p.2, hpq.2.2.2.2⟩

omit [Finite V(G)] [Finite E(G)] [Finite V(T)] [Finite E(T)] in
/-- Chain steps stay in a chain. -/
private theorem mem_chain_of_chainNext {e₀ : β} {s r : E(G) × V(G)} (hs : s.1.val ∈ chain G e₀)
    (h : Relation.ReflTransGen φ.ChainNext s r) : r.1.val ∈ chain G e₀ := by
  induction h with
  | refl => exact hs
  | @tail p q _ hpq ih => exact mem_chain_of_inc_of_mem hpq.2.1 ih hpq.1 hpq.2.2.2.2.inc_left

omit [Finite V(G)] [Finite V(T)] [Finite E(T)] in
/-- No-return: a chain step changes the image edge. -/
private theorem edgeMap_ne_of_chainNext (hnr : φ.NoReturn) {p q : E(G) × V(G)}
    (h : φ.ChainNext p q) : φ.edgeMap q.1 ≠ φ.edgeMap p.1 := by
  obtain ⟨hpi, hdeg, hleaf, hne, hl⟩ := h
  intro heq
  have hnd : ¬ G.IsDanglingVertex p.2.val :=
    not_isDanglingVertex_of_inc hpi.edge_mem (incidenceSet_deleteDangling_subset _ hpi)
  have h2 : 2 ≤ (φ.edgeMap '' G.ndEdges p.2.val).ncard := hnr p.2 hnd hleaf
  have hsub : φ.edgeMap '' G.ndEdges p.2.val ⊆ {φ.edgeMap p.1} := by
    rintro _ ⟨g, ⟨hg, hgd⟩, rfl⟩
    rcases eq_or_eq_of_degree_deleteDangling_eq_two hdeg (fun h ↦ hne (Subtype.ext h).symm) hpi
      hl.inc_left (hg.deleteDangling hgd) with h | h
    · rw [Set.mem_singleton_iff, Subtype.ext h]
    · rw [Set.mem_singleton_iff, Subtype.ext h, heq]
  have := Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [Set.ncard_singleton] at this
  omega

omit [Finite V(G)] [Finite V(T)] [Finite E(T)] in
/-- The images of the edges met by chain steps form a path of `T`, from the image of the tail of
the first edge to the image of the head of the last; it has at least two edges after a step. -/
private theorem exists_isPath_of_chainNext (hT : T.IsForest) (hnr : φ.NoReturn)
    {s₀ s : E(G) × V(G)} {y₀ : V(G)} (h₀ : G.deleteDangling.IsLink s₀.1.val y₀.val s₀.2.val)
    (h : Relation.ReflTransGen φ.ChainNext s₀ s) :
    ∃ q : T.Walk (φ.vertexMap y₀).val (φ.vertexMap s.2).val, q.IsPath ∧
      q.edges.head? = some (φ.edgeMap s₀.1).val ∧ q.edges.getLast? = some (φ.edgeMap s.1).val ∧
      (s = s₀ ∨ 2 ≤ q.length) := by
  induction h with
  | refl =>
    have hl := φ.map_isLink (e := s₀.1) (x := y₀) (y := s₀.2) (deleteDangling_isLink.mp h₀).1
    exact ⟨hl.toWalk, by simpa using hl.ne, by simp, by simp, .inl rfl⟩
  | @tail p r _ hpr ih =>
    obtain ⟨q, hq, hhead, hlast, -⟩ := ih
    have hl := φ.map_isLink (e := r.1) (x := p.2) (y := r.2)
      (deleteDangling_isLink.mp hpr.2.2.2.2).1
    have hne := φ.edgeMap_ne_of_chainNext hnr hpr
    have hlen : 1 ≤ q.length := by
      rw [← Walk.length_edges]
      exact List.length_pos_iff.mpr fun h ↦ by simp [h] at hhead
    refine ⟨q.append hl.toWalk, hT.isPath_append hq (by simpa using hl.ne) ?_, ?_, ?_, .inr ?_⟩
    · intro x hx
      rw [hlast, Option.mem_def, Option.some.injEq] at hx
      subst hx
      simpa using fun h ↦ hne (Subtype.ext h)
    · simp [Walk.edges_append, List.head?_append, hhead]
    · simp [Walk.edges_append]
    · rw [Walk.length_append, IsLink.length_toWalk]
      omega

/-- A list without repetitions whose first and last entries agree has at most one entry. -/
private theorem length_le_one_of_nodup_of_head?_eq_getLast? {γ : Type*} {l : List γ}
    (hl : l.Nodup) {a : γ} (hh : l.head? = some a) (ht : l.getLast? = some a) :
    l.length ≤ 1 := by
  match l, hl, hh, ht with
  | [], _, _, _ => simp
  | [_], _, _, _ => simp
  | b :: c :: l, hl, hh, ht =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.getLast?_cons_cons] at ht
    exact ((List.nodup_cons.mp hl).1 (List.mem_of_getLast? ht)).elim

omit [Finite V(G)] [Finite V(T)] [Finite E(T)] in
/-- Along a chain, an oriented edge reached after a step has image different from the first. -/
private theorem edgeMap_ne_of_reflTransGen (hT : T.IsForest) (hnr : φ.NoReturn)
    {s₀ s : E(G) × V(G)} (h₀ : ∃ y : V(G), G.deleteDangling.IsLink s₀.1.val y.val s₀.2.val)
    (h : Relation.ReflTransGen φ.ChainNext s₀ s) (hne : s ≠ s₀) :
    φ.edgeMap s.1 ≠ φ.edgeMap s₀.1 := by
  obtain ⟨y₀, h₀⟩ := h₀
  obtain ⟨q, hq, hhead, hlast, hs⟩ := φ.exists_isPath_of_chainNext hT hnr h₀ h
  intro heq
  rw [heq] at hlast
  have := length_le_one_of_nodup_of_head?_eq_getLast? ((Walk.isTrail_def _).mp hq.isTrail) hhead
    hlast
  rw [Walk.length_edges] at this
  rcases hs with rfl | hlen
  · exact hne rfl
  omega

omit [Finite V(G)] [Finite V(T)] [Finite E(T)] in
/-- Coverage: if chain steps from a set `Sg` of oriented edges also cover the steps backwards from
their tails, every edge of the chain is reached. -/
private theorem exists_reflTransGen_of_mem_chain {Sg : Set (E(G) × V(G))}
    (hSg : ∀ s ∈ Sg, ∃ y : V(G), G.deleteDangling.IsLink s.1.val y.val s.2.val ∧
      ∀ g : E(G), g ≠ s.1 → G.deleteDangling.degree y.val = 2 →
        G.deleteDangling.Inc g.val y.val →
          ∃ s' ∈ Sg, ∃ r, Relation.ReflTransGen φ.ChainNext s' r ∧ r.1 = g)
    (hleaf : ∀ s ∈ Sg, ∀ r, Relation.ReflTransGen φ.ChainNext s r →
      G.deleteDangling.degree r.2.val = 2 → T.degree (φ.vertexMap r.2).val ≠ 1)
    {s₀ : E(G) × V(G)} (hs₀ : s₀ ∈ Sg) :
    ∀ g ∈ chain G s₀.1.val, ∃ s ∈ Sg, ∃ r, Relation.ReflTransGen φ.ChainNext s r ∧
      r.1.val = g := by
  refine fun g hg ↦ chain_subset_of_forall_chainStep
    (S := {g | ∃ s ∈ Sg, ∃ r, Relation.ReflTransGen φ.ChainNext s r ∧ r.1.val = g}) ?_
    ⟨s₀, hs₀, s₀, .refl, rfl⟩ hg
  rintro _ g' ⟨w, hw, hgw, hg'w⟩ ⟨s, hs, r, hsr, rfl⟩
  set g'' : E(G) := ⟨g', edgeSet_deleteDangling_subset hg'w.edge_mem⟩
  by_cases hgg : g'' = r.1
  · exact ⟨s, hs, r, hsr, by rw [← hgg]⟩
  obtain ⟨y, hy, hstep⟩ := hSg s hs
  obtain ⟨y', hy'⟩ := φ.exists_isLink_of_chainNext ⟨y, hy⟩ hsr
  by_cases hwz : w = r.2.val
  · obtain ⟨z', hz'⟩ := hg'w
    have hz'V : z' ∈ V(G) := (deleteDangling_isLink.mp hz').1.right_mem
    subst hwz
    exact ⟨s, hs, (g'', ⟨z', hz'V⟩), hsr.tail ⟨hy'.inc_right, hw,
      hleaf s hs r hsr hw, hgg, hz'⟩, rfl⟩
  rcases hsr.cases_tail with rfl | ⟨p, hsp, hpr⟩
  · have hwy : w = y.val := (hgw.eq_or_eq_of_isLink hy).resolve_right hwz
    subst hwy
    obtain ⟨s', hs', r', hr', hr'g⟩ := hstep g'' hgg hw hg'w
    exact ⟨s', hs', r', hr', by rw [hr'g]⟩
  · have hwp : w = p.2.val :=
      (hgw.eq_or_eq_of_isLink hpr.2.2.2.2).resolve_right hwz
    subst hwp
    have := (eq_or_eq_of_degree_deleteDangling_eq_two hpr.2.1
      (fun h ↦ hpr.2.2.2.1 (Subtype.ext h).symm) hpr.1 hpr.2.2.2.2.inc_left hg'w).resolve_right
      fun h ↦ hgg (Subtype.ext h)
    exact ⟨s, hs, p, hsp, this.symm⟩

omit [Finite V(T)] in
/-- DV19, Lemma 60, local form: under dangling-no-glue, no-return and full rank, an edge `h` of
`H(φ)` satisfies pass-once if `φ` is change-minimal at every leaf above which `h` passes and at
its neighbours. -/
theorem passOnceAt_of_isChangeMinimalAt (hG : G.Connected) (hT : T.IsTree) [Fintype E(T)]
    (hdng : φ.DanglingNoGlue) (hnr : φ.NoReturn) (hfr : φ.HasFullRank)
    (h : E(combinatorialType G))
    (hcm : ∀ v : V(T), T.degree v.val = 1 → φ.PassesAbove h v →
      φ.IsChangeMinimalAt v ∧ ∀ (s : E(T)) (w : V(T)), T.IsLink s.val v.val w.val →
        φ.IsChangeMinimalAt w) :
    φ.PassOnceAt h := by
  -- The paper's proof. Walk along `h` with `ChainNext`; no-return makes the images of
  -- consecutive edges distinct, so in the tree `T` they form a path, as long as the walk does not
  -- turn at a vertex above a leaf (Cor. 58).
  classical
  have := Fintype.ofFinite E(G)
  have hTF : T.IsForest := hT.2
  rintro e ⟨he, hel⟩ f ⟨hf, -⟩ hef
  by_contra hne
  by_cases hleaf : ∃ v : V(T), T.degree v.val = 1 ∧ φ.PassesAbove h v
  swap
  · -- Case {no leaf}: walk from `e` in both directions; `f` is reached, so `φ(f) ≠ φ(e)`.
    push Not at hleaf
    have hnl : ∀ (g : E(G)) (z : V(G)), g.val ∈ h.val → G.Inc g.val z.val →
        T.degree (φ.vertexMap z).val ≠ 1 := fun g z hg hz h1 ↦ hleaf _ h1 ⟨g, hg, z, rfl, hz⟩
    have heD := mem_edgeSet_deleteDangling_of_mem he
    obtain ⟨X, Y, hxy⟩ : ∃ X Y : V(G), G.deleteDangling.IsLink e.val X.val Y.val := by
      obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet heD
      have := (deleteDangling_isLink.mp hxy).1
      exact ⟨⟨x, this.left_mem⟩, ⟨y, this.right_mem⟩, hxy⟩
    have hxyG := (deleteDangling_isLink.mp hxy).1
    have hone : ∀ W : V(G), W = X ∨ W = Y → ∀ g : E(G), g ≠ e →
        G.deleteDangling.degree W.val = 2 → G.deleteDangling.Inc g.val W.val →
        ∃ r, Relation.ReflTransGen φ.ChainNext (e, W) r ∧ r.1 = g := by
      intro W hW g hge hW2 hgW
      obtain ⟨z', hz'⟩ := hgW
      refine ⟨(g, ⟨z', (deleteDangling_isLink.mp hz').1.right_mem⟩), .single ⟨?_, hW2,
        hnl e W he ?_, hge, hz'⟩, rfl⟩
      · rcases hW with rfl | rfl
        exacts [hxy.inc_left, hxy.inc_right]
      · rcases hW with rfl | rfl
        exacts [hxyG.inc_left, hxyG.inc_right]
    have hsl : ∀ s ∈ ({(e, Y), (e, X)} : Set (E(G) × V(G))),
        ∃ y : V(G), G.deleteDangling.IsLink s.1.val y.val s.2.val := by
      rintro s (rfl | rfl)
      exacts [⟨X, hxy⟩, ⟨Y, hxy.symm⟩]
    obtain ⟨s, hs, r, hsr, hrf⟩ := φ.exists_reflTransGen_of_mem_chain
      (Sg := {(e, Y), (e, X)}) (s₀ := (e, Y))
      (by
        rintro s (rfl | rfl)
        · exact ⟨X, hxy, fun g hg h2 hi ↦ ⟨(e, X), by simp, hone X (.inl rfl) g hg h2 hi⟩⟩
        · exact ⟨Y, hxy.symm, fun g hg h2 hi ↦ ⟨(e, Y), by simp, hone Y (.inr rfl) g hg h2 hi⟩⟩)
      (by
        intro s hs r hsr _
        have hs1 : s.1 = e := by rcases hs with rfl | rfl <;> rfl
        obtain ⟨y', hy'⟩ := φ.exists_isLink_of_chainNext (hsl s hs) hsr
        have hr : r.1.val ∈ h.val := by
          rw [val_eq_chain_of_mem he]
          exact φ.mem_chain_of_chainNext (by rw [hs1]; exact mem_chain_self heD) hsr
        exact hnl r.1 r.2 hr (deleteDangling_isLink.mp hy').1.inc_right)
      (by simp) f.val (by rw [← val_eq_chain_of_mem he]; exact hf)
    have hs1 : s.1 = e := by rcases hs with rfl | rfl <;> rfl
    have hrf' : r.1 = f := Subtype.ext hrf
    exact φ.edgeMap_ne_of_reflTransGen hTF hnr (hsl s hs) hsr
      (fun h' ↦ hne (by rw [← hs1, ← hrf', h'])) (by rw [hrf', hs1]; exact hef.symm)
  -- Case {leaf}: `h` passes above the leaf `v` at its single vertex `A` there (Rem. 51), whose two
  -- edges `a = AB₁`, `b = AB₂` lie above the edge `t₁` at `v`. Walk from `a` and from `b` away
  -- from `A`.
  obtain ⟨v, hv, e₀, he₀h, A, hAv, hAe₀⟩ := hleaf
  have he₀D := mem_edgeSet_deleteDangling_of_mem he₀h
  have hAnd := not_isDanglingVertex_of_inc he₀D hAe₀
  obtain ⟨hcmv, hcmN⟩ := hcm v hv ⟨e₀, he₀h, A, hAv, hAe₀⟩
  obtain ⟨-, -, -, huniq, hidx⟩ := IsChangeMinimalAt.of_degree_eq_one φ hG hv hcmv hAv hAnd
  obtain ⟨hEq, hdegA⟩ := deleteDangling_incidenceSet_eq_of_degree_eq_one φ hG hv hcmv hAv hAnd
  obtain ⟨t₁, ht₁⟩ := exists_inc_iff_of_degree_eq_one hv
  have ht₁v : T.Inc t₁.val v.val := (ht₁ t₁).mpr rfl
  obtain ⟨a, b, hab, hAinc⟩ : ∃ a b : E(G), a ≠ b ∧
      ∀ g : E(G), G.deleteDangling.Inc g.val A.val ↔ g = a ∨ g = b := by
    rcases exists_of_degree_eq_two hdegA with ⟨a, hl, -⟩ | ⟨a, b, hab, -, hinc⟩
    · exact absurd hl (Loopless.not_isLoopAt _ _)
    · have ha := (hinc a).mpr (.inl rfl)
      have hb := (hinc b).mpr (.inr rfl)
      refine ⟨⟨a, edgeSet_deleteDangling_subset ha.edge_mem⟩,
        ⟨b, edgeSet_deleteDangling_subset hb.edge_mem⟩, fun h' ↦ hab (congrArg Subtype.val h'),
        fun g ↦ ?_⟩
      rw [hinc g.val]
      constructor
      · rintro (h' | h')
        exacts [.inl (Subtype.ext h'), .inr (Subtype.ext h')]
      · rintro (rfl | rfl)
        exacts [.inl rfl, .inr rfl]
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : V(G), G.deleteDangling.IsLink a.val A.val B₁.val := by
    obtain ⟨y, hy⟩ := (hAinc a).mpr (.inl rfl)
    exact ⟨⟨y, (deleteDangling_isLink.mp hy).1.right_mem⟩, hy⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂ : V(G), G.deleteDangling.IsLink b.val A.val B₂.val := by
    obtain ⟨y, hy⟩ := (hAinc b).mpr (.inr rfl)
    exact ⟨⟨y, (deleteDangling_isLink.mp hy).1.right_mem⟩, hy⟩
  have hTa := φ.map_isLink (deleteDangling_isLink.mp hB₁).1
  have hTb := φ.map_isLink (deleteDangling_isLink.mp hB₂).1
  have ha1 : φ.edgeMap a = t₁ := (ht₁ _).mp (by rw [← hAv]; exact hTa.inc_left)
  have hb1 : φ.edgeMap b = t₁ := (ht₁ _).mp (by rw [← hAv]; exact hTb.inc_left)
  obtain ⟨w, hwdef⟩ : ∃ w, φ.vertexMap B₁ = w := ⟨_, rfl⟩
  have hw₂ : φ.vertexMap B₂ = w := by
    rw [← hwdef]
    refine Subtype.ext ?_
    have h1 := hTb
    rw [hb1, ← ha1] at h1
    exact h1.right_unique hTa
  have hTa' : T.IsLink t₁.val v.val w.val := by rw [← ha1, ← hAv, ← hwdef]; exact hTa
  have hchA : h.val = chain G a.val := by
    rw [val_eq_chain_of_mem he₀h]
    exact (chain_eq_of_mem (mem_chain_of_inc hdegA (hAe₀.deleteDangling
      (not_isDanglingEdge_of_mem he₀D)) ((hAinc a).mpr (.inl rfl)))).symm
  have hah : a.val ∈ h.val := hchA ▸ mem_chain_self hB₁.edge_mem
  have hbh : b.val ∈ h.val :=
    hchA ▸ mem_chain_of_inc hdegA ((hAinc a).mpr (.inl rfl)) ((hAinc b).mpr (.inr rfl))
  -- Over a leaf, `h` meets only the vertex `A`.
  have honly : ∀ (g : E(G)) (z : V(G)), g.val ∈ h.val → G.deleteDangling.Inc g.val z.val →
      T.degree (φ.vertexMap z).val = 1 → z = A := by
    intro g z hg hz h1
    have hzv := passesAbove_leaf_unique_of_isChangeMinimalAt φ hG
      (hcm _ h1 ⟨g, hg, z, rfl, incidenceSet_deleteDangling_subset _ hz⟩).1 hcmv hfr h1 hv
      ⟨g, hg, z, rfl, incidenceSet_deleteDangling_subset _ hz⟩ ⟨e₀, he₀h, A, hAv, hAe₀⟩
    exact huniq z hzv
      (not_isDanglingVertex_of_inc hz.edge_mem (incidenceSet_deleteDangling_subset _ hz))
  set Sg : Set (E(G) × V(G)) := {(a, B₁), (b, B₂)} with hSg
  have hsl : ∀ s ∈ Sg, ∃ y : V(G), G.deleteDangling.IsLink s.1.val y.val s.2.val := by
    rintro s (rfl | rfl)
    exacts [⟨A, hB₁⟩, ⟨A, hB₂⟩]
  have hsh : ∀ s ∈ Sg, s.1.val ∈ chain G a.val := by
    rintro s (rfl | rfl)
    exacts [hchA ▸ hah, hchA ▸ hbh]
  have hs1 : ∀ s ∈ Sg, φ.edgeMap s.1 = t₁ := by
    rintro s (rfl | rfl)
    exacts [ha1, hb1]
  -- The walks never turn at `A`: they would come back to `t₁`.
  have hleafSg : ∀ s ∈ Sg, ∀ r, Relation.ReflTransGen φ.ChainNext s r →
      G.deleteDangling.degree r.2.val = 2 → T.degree (φ.vertexMap r.2).val ≠ 1 := by
    intro s hs r hsr _ h1
    obtain ⟨y', hy'⟩ := φ.exists_isLink_of_chainNext (hsl s hs) hsr
    have hrh : r.1.val ∈ h.val := hchA ▸ φ.mem_chain_of_chainNext (hsh s hs) hsr
    have hrA := honly r.1 r.2 hrh hy'.inc_right h1
    have hr1 : φ.edgeMap r.1 = t₁ := by
      have hT' := φ.map_isLink (deleteDangling_isLink.mp hy').1
      rw [hrA, hAv] at hT'
      exact (ht₁ _).mp hT'.inc_right
    refine φ.edgeMap_ne_of_reflTransGen hTF hnr (hsl s hs) hsr ?_ (hr1.trans (hs1 s hs).symm)
    intro hrs
    rw [hrs] at hrA
    rcases hs with h' | h'
    · rw [h'] at hrA
      exact hB₁.ne (congrArg Subtype.val hrA).symm
    · rw [Set.mem_singleton_iff.mp h'] at hrA
      exact hB₂.ne (congrArg Subtype.val hrA).symm
  have hcov := φ.exists_reflTransGen_of_mem_chain (Sg := Sg) (s₀ := (a, B₁))
    (by
      rintro s (rfl | rfl)
      · refine ⟨A, hB₁, fun g hg _ hgA ↦ ⟨(b, B₂), by simp [Sg], (b, B₂), .refl, ?_⟩⟩
        exact (((hAinc g).mp hgA).resolve_left hg).symm
      · refine ⟨A, hB₂, fun g hg _ hgA ↦ ⟨(a, B₁), by simp [Sg], (a, B₁), .refl, ?_⟩⟩
        exact (((hAinc g).mp hgA).resolve_right hg).symm)
    hleafSg (by simp [Sg])
  -- Two edges reached from the same start have distinct images.
  have hsame : ∀ s ∈ Sg, ∀ r r', Relation.ReflTransGen φ.ChainNext s r →
      Relation.ReflTransGen φ.ChainNext s r' → r.1 ≠ r'.1 →
        φ.edgeMap r.1 ≠ φ.edgeMap r'.1 := by
    intro s hs r r' hr hr' hne'
    rcases Relation.ReflTransGen.total_of_right_unique φ.chainNext_rightUnique hr hr' with
      h' | h'
    · exact (φ.edgeMap_ne_of_reflTransGen hTF hnr (φ.exists_isLink_of_chainNext (hsl s hs) hr) h'
        fun h'' ↦ hne' (by rw [h''])).symm
    · exact φ.edgeMap_ne_of_reflTransGen hTF hnr (φ.exists_isLink_of_chainNext (hsl s hs) hr') h'
        fun h'' ↦ hne' (by rw [h''])
  -- Case {two sides}: `e` beyond `B₁` and `f` beyond `B₂` with the same image.
  have hdiff : ∀ r r', Relation.ReflTransGen φ.ChainNext (a, B₁) r →
      Relation.ReflTransGen φ.ChainNext (b, B₂) r' → r ≠ (a, B₁) → r' ≠ (b, B₂) →
        φ.edgeMap r.1 ≠ φ.edgeMap r'.1 := by
    intro r r' hr hr' hrne hr'ne heq
    obtain ⟨ca, hca, hcar⟩ := hr.cases_head.resolve_left (Ne.symm hrne)
    obtain ⟨cb, hcb, hcbr'⟩ := hr'.cases_head.resolve_left (Ne.symm hr'ne)
    obtain ⟨qa, hqa, hqa_h, hqa_l, -⟩ := φ.exists_isPath_of_chainNext hTF hnr hca.2.2.2.2 hcar
    obtain ⟨qb, hqb, hqb_h, hqb_l, -⟩ := φ.exists_isPath_of_chainNext hTF hnr hcb.2.2.2.2 hcbr'
    -- The two image paths leave `w` by the same edge `t₂`, else they would form a path
    -- containing `φ(r) = φ(r')` twice.
    have ht2 : φ.edgeMap ca.1 = φ.edgeMap cb.1 := by
      by_contra hne2
      have hp := hTF.isPath_append (p := qa.reverse)
        (q := qb.copy (congrArg Subtype.val (hw₂.trans hwdef.symm)) rfl)
        ((Walk.isPath_reverse _).mpr hqa) (by rwa [Walk.isPath_copy]) (by
          intro x hx
          rw [Walk.edges_reverse, List.getLast?_reverse, hqa_h, Option.mem_def,
            Option.some.injEq] at hx
          subst hx
          rw [Walk.edges_copy, hqb_h]
          simpa using fun h'' ↦ hne2 (Subtype.ext h'').symm)
      have hnd := (Walk.isTrail_def _).mp hp.isTrail
      rw [Walk.edges_append, Walk.edges_reverse, Walk.edges_copy] at hnd
      exact List.disjoint_of_nodup_append hnd
        (List.mem_reverse.mpr (List.mem_of_getLast? hqa_l))
        (by rw [heq]; exact List.mem_of_getLast? hqb_l)
    obtain ⟨t₂, ht₂def⟩ : ∃ t₂, φ.edgeMap ca.1 = t₂ := ⟨_, rfl⟩
    have hcb2 : φ.edgeMap cb.1 = t₂ := ht2.symm.trans ht₂def
    have ht₂1 : t₂ ≠ t₁ := by
      rw [← ht₂def, ← ha1]
      exact φ.edgeMap_ne_of_chainNext hnr hca
    have hTca := φ.map_isLink (deleteDangling_isLink.mp hca.2.2.2.2).1
    have hTcb := φ.map_isLink (deleteDangling_isLink.mp hcb.2.2.2.2).1
    rw [ht₂def] at hTca
    rw [hcb2] at hTcb
    have hTca' : T.IsLink t₂.val w.val (φ.vertexMap ca.2).val := by
      rw [← hwdef]; exact hTca
    have ht₁w : T.Inc t₁.val w.val := hTa'.inc_right
    have ht₂w : T.Inc t₂.val w.val := hTca'.inc_left
    have hcah : ca.1.val ∈ h.val :=
      hchA ▸ φ.mem_chain_of_chainNext (s := (a, B₁)) (hsh _ (by simp [Sg])) (.single hca)
    have hcbh : cb.1.val ∈ h.val :=
      hchA ▸ φ.mem_chain_of_chainNext (s := (b, B₂)) (hsh _ (by simp [Sg])) (.single hcb)
    -- `val w = 3` (Lemma 59 excludes `val w = 2`), so `ch w = 0`.
    have hdeg2 : 2 ≤ T.degree w.val := by
      have := card_le_degree (x := w.val) {t₁, t₂} (by simp [ht₁w, ht₂w])
      rwa [Finset.card_pair ht₂1.symm] at this
    have hw2 : T.degree w.val ≠ 2 := by
      intro hw2
      obtain ⟨-, -, hloop, hbr⟩ := φ.existsUnique_passesOver_of_leaf_of_isChangeMinimalAt hG hT
        hdng hnr hfr (hcmN t₁ w hTa') hcmv ht₂1.symm hw2 hv ht₁w ht₂w ht₁v
      obtain ⟨x, hx⟩ := hloop h ⟨a, hah, ha1⟩
      exact hx.not_isBridge (mem_bridgeSet.mp (hbr h ⟨ca.1, hcah, ht₂def⟩))
    have hch := hcmN t₁ w hTa'
    unfold IsChangeMinimalAt at hch
    have hrB := φ.r_le_change B₁
    have := φ.r_nonneg B₁
    rw [hwdef] at hrB
    have hw3 : T.degree w.val = 3 := by omega
    have hr0 : ∀ B : V(G), φ.vertexMap B = w → φ.r B = 0 := fun B hB ↦ by
      have := φ.r_le_change B
      rw [hB] at this
      have := φ.r_nonneg B
      omega
    obtain ⟨t₃, ht₃w, ht₃1, ht₃2⟩ : ∃ t₃ : E(T), T.Inc t₃.val w.val ∧ t₃ ≠ t₁ ∧ t₃ ≠ t₂ := by
      by_contra hno
      push Not at hno
      have hsub : T.incidenceSet w.val ⊆ {t₁.val, t₂.val} := fun s hs ↦ by
        by_cases hs1 : s = t₁.val
        · exact .inl hs1
        · exact .inr (congrArg Subtype.val
            (hno ⟨s, Inc.edge_mem hs⟩ hs fun h' ↦ hs1 (by rw [← h'])))
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [← incidenceCount_def, ← degree_eq_incidenceCount, hw3] at this
      have := Set.ncard_insert_le t₁.val {t₂.val}
      rw [Set.ncard_singleton] at this
      omega
    have hat_w : ∀ s : E(T), T.Inc s.val w.val → s = t₁ ∨ s = t₂ ∨ s = t₃ := by
      intro s hs
      by_contra hno
      push Not at hno
      have := card_le_degree (x := w.val) {t₁, t₂, t₃, s} (by simp [ht₁w, ht₂w, ht₃w, hs])
      rw [Finset.card_insert_of_notMem (by simp [ht₂1.symm, ht₃1.symm, hno.1.symm]),
        Finset.card_insert_of_notMem (by simp [ht₃2.symm, hno.2.1.symm]),
        Finset.card_pair hno.2.2.symm, hw3] at this
      omega
    -- The edges of `h` above edges at `w` are `a`, `b` (above `t₁`) and the edges after them,
    -- `ca.1` and `cb.1` (above `t₂`): the image paths do not come back to `w`.
    have hcla : ∀ g : E(G), g.val ∈ h.val → T.Inc (φ.edgeMap g).val w.val →
        g = a ∨ g = b ∨ g = ca.1 ∨ g = cb.1 := by
      intro g hg hgw
      obtain ⟨s, hs, r'', hr'', hr''g⟩ := hcov g.val (hchA ▸ hg)
      have hr''g' : r''.1 = g := Subtype.ext hr''g
      rcases hs with rfl | rfl
      · rcases hr''.cases_head with rfl | ⟨c, hc, hcr⟩
        · exact .inl hr''g'.symm
        · have hcc : c = ca := φ.chainNext_rightUnique hc hca
          subst hcc
          by_cases hrc : r'' = c
          · subst hrc
            exact .inr (.inr (.inl hr''g'.symm))
          · obtain ⟨q, hq, -, hql, hlen⟩ := φ.exists_isPath_of_chainNext hTF hnr hc.2.2.2.2 hcr
            refine absurd ?_ (hq.not_inc_of_getLast? (hlen.resolve_left hrc) hql)
            rw [hr''g', hwdef]
            exact hgw
      · rcases hr''.cases_head with rfl | ⟨c, hc, hcr⟩
        · exact .inr (.inl hr''g'.symm)
        · have hcc : c = cb := φ.chainNext_rightUnique hc hcb
          subst hcc
          by_cases hrc : r'' = c
          · subst hrc
            exact .inr (.inr (.inr hr''g'.symm))
          · obtain ⟨q, hq, -, hql, hlen⟩ := φ.exists_isPath_of_chainNext hTF hnr hc.2.2.2.2 hcr
            refine absurd ?_ (hq.not_inc_of_getLast? (hlen.resolve_left hrc) hql)
            rw [hr''g', hw₂]
            exact hgw
    have hcab : ca.1 ≠ cb.1 := by
      intro hc
      by_cases hB : B₁ = B₂
      · have hbB : G.deleteDangling.Inc b.val (a, B₁).2.val := by
          rw [hB]; exact hB₂.inc_right
        rcases eq_or_eq_of_degree_deleteDangling_eq_two hca.2.1
          (fun h' ↦ hca.2.2.2.1 (Subtype.ext h').symm) hca.1 hca.2.2.2.2.inc_left hbB with
          h' | h'
        · exact hab (Subtype.ext h').symm
        · have := congrArg φ.edgeMap (Subtype.ext h' : b = ca.1)
          rw [hb1, ht₂def] at this
          exact ht₂1 this.symm
      · have hl := hcb.2.2.2.2
        rw [← hc] at hl
        rcases hl.inc_left.eq_or_eq_of_isLink hca.2.2.2.2 with h' | h'
        · exact hB (Subtype.ext h').symm
        · have : φ.vertexMap ca.2 = w := by
            rw [← hw₂]; exact congrArg φ.vertexMap (Subtype.ext h').symm
          exact hTca'.ne (congrArg Subtype.val this).symm
    -- Indices: `|ca.1| = |B₁| = |a| = 1` by case (r0-nd2) at `B₁`, and likewise at `B₂`.
    have hidxB : ∀ (B : V(G)) (g g' : E(G)), φ.vertexMap B = w →
        G.deleteDangling.degree B.val = 2 → G.deleteDangling.Inc g.val B.val →
          G.deleteDangling.Inc g'.val B.val → φ.edgeIndex g = φ.edgeIndex g' := by
      intro B g g' hB h2 hg hg'
      have hnd : G.ndDegree B.val = 2 := by
        rw [ndDegree, ← degree_eq_incidenceCount]; exact h2
      obtain ⟨-, -, hidx'⟩ := local_r0_nd2_of_isChangeMinimalAt
        (by rw [hB]; exact hcmN t₁ w hTa') hdng (hr0 B hB) hnd
      rw [hidx' g ⟨incidenceSet_deleteDangling_subset _ hg, not_isDanglingEdge_of_mem hg.edge_mem⟩,
        hidx' g' ⟨incidenceSet_deleteDangling_subset _ hg',
          not_isDanglingEdge_of_mem hg'.edge_mem⟩]
    have hia : φ.edgeIndex ca.1 = 1 := by
      rw [hidxB B₁ ca.1 a hwdef hca.2.1 hca.2.2.2.2.inc_left hca.1]
      exact hidx a t₁ ht₁v ha1
    have hib : φ.edgeIndex cb.1 = 1 := by
      rw [hidxB B₂ cb.1 b hw₂ hcb.2.1 hcb.2.2.2.2.inc_left hcb.1]
      exact hidx b t₁ ht₁v hb1
    -- Above `w`, every non-dangling vertex is divalent in `G̃`: off `B₁, B₂`, its non-dangling
    -- edges lie above `t₂, t₃`, and `r = 0` forces `nd = 2` (Lemma 54).
    have hdiv_w : ∀ B : V(G), φ.vertexMap B = w → ¬ G.IsDanglingVertex B.val →
        G.deleteDangling.degree B.val = 2 := by
      intro B hB hBnd
      by_cases hB12 : B = B₁ ∨ B = B₂
      · rcases hB12 with rfl | rfl
        exacts [hca.2.1, hcb.2.1]
      push Not at hB12
      have hno1 : ∀ g ∈ G.ndEdges B.val, φ.edgeMap g ≠ t₁ := by
        rintro g ⟨⟨B', hBB'⟩, hgnd⟩ hgt
        have hT' := φ.map_isLink (x := B) (y := ⟨B', hBB'.right_mem⟩) hBB'
        rw [hgt, hB] at hT'
        have hB'v : φ.vertexMap ⟨B', hBB'.right_mem⟩ = v :=
          Subtype.ext (hT'.right_unique hTa'.symm)
        have hgD : G.deleteDangling.Inc g.val B' := hBB'.inc_right.deleteDangling hgnd
        have hB'A := huniq _ hB'v
          (not_isDanglingVertex_of_inc hgD.edge_mem hBB'.inc_right)
        have hgA : G.deleteDangling.Inc g.val A.val := by
          rw [← hB'A]; exact hgD
        rcases (hAinc g).mp hgA with rfl | rfl
        · have hl := (deleteDangling_isLink.mp hB₁).1
          rw [← congrArg Subtype.val hB'A] at hl
          exact hB12.1 (Subtype.ext (hBB'.symm.right_unique hl))
        · have hl := (deleteDangling_isLink.mp hB₂).1
          rw [← congrArg Subtype.val hB'A] at hl
          exact hB12.2 (Subtype.ext (hBB'.symm.right_unique hl))
      have hreq := DanglingNoGlue.r_eq φ hdng B
      set N : Finset E(G) := {e | e ∈ G.ndEdges B.val}
      rw [finsum_cond_eq_sum_of_cond_iff _ (t := N) (by simp [N])] at hreq
      have htB2 : T.Inc t₂.val (φ.vertexMap B).val := by rw [hB]; exact ht₂w
      have htB3 : T.Inc t₃.val (φ.vertexMap B).val := by rw [hB]; exact ht₃w
      have hs1 := φ.sum_edgeIndex_le_vertexIndex htB2 (N.filter fun e ↦ φ.edgeMap e = t₂)
        fun e he ↦ by
          simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact ⟨he.1.1, he.2⟩
      have hs2 := φ.sum_edgeIndex_le_vertexIndex htB3 (N.filter fun e ↦ ¬ φ.edgeMap e = t₂)
        fun e he ↦ by
          simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at he
          refine ⟨he.1.1, ?_⟩
          have := φ.map_inc he.1.1
          rw [hB] at this
          rcases hat_w _ this with h1 | h2 | h3
          · exact absurd h1 (hno1 e he.1)
          · exact absurd h2 he.2
          · exact h3
      have hsplit := Finset.sum_filter_add_sum_filter_not N (fun e ↦ φ.edgeMap e = t₂)
        φ.edgeIndex
      have hcast : ∑ e ∈ N, (φ.edgeIndex e : ℤ) = ((∑ e ∈ N, φ.edgeIndex e : ℕ) : ℤ) := by
        push_cast; rfl
      have h2 := two_le_ndDegree_of_not_isDanglingVertex hG B.prop hBnd
      have := hr0 B hB
      have hnd2 : G.ndDegree B.val = 2 := by omega
      rw [degree_eq_incidenceCount]
      exact hnd2
    -- The columns of `t₁, t₂, t₃` are dependent: `a_{·t₂} = a_{·t₁} + a_{·t₃}`.
    have hentry : ∀ h' t, φ.edgeLengthMatrix h' t = ∑ g ∈ ({g | g.val ∈ h'.val ∧
        φ.edgeMap g = t} : Finset E(G)), (1 : ℝ) / φ.edgeIndex g := fun h' t ↦ by
      rw [edgeLengthMatrix]
      exact finsum_cond_eq_sum_of_cond_iff _ (by simp)
    have hcol1 := fun h' ↦ φ.edgeLengthMatrix_col_of_degree_eq_one hG hv ht₁v hcmv
      ⟨e₀, he₀h, A, hAv, hAe₀⟩ h'
    have himg : ∀ g : E(G), g.val ∈ h.val → T.Inc (φ.edgeMap g).val w.val →
        φ.edgeMap g = t₁ ∨ (φ.edgeMap g = t₂ ∧ (g = ca.1 ∨ g = cb.1)) := by
      intro g hg hgw
      rcases hcla g hg hgw with rfl | rfl | rfl | rfl
      exacts [.inl ha1, .inl hb1, .inr ⟨ht₂def, .inl rfl⟩, .inr ⟨hcb2, .inr rfl⟩]
    have hh3 : φ.edgeLengthMatrix h t₃ = 0 := by
      rw [hentry]
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rcases himg g hg.1 (by rw [hg.2]; exact ht₃w) with h' | h'
      · exact absurd (hg.2.symm.trans h') ht₃1
      · exact absurd (hg.2.symm.trans h'.1) ht₃2
    have hh2 : φ.edgeLengthMatrix h t₂ = 2 := by
      rw [hentry, show ({g | g.val ∈ h.val ∧ φ.edgeMap g = t₂} : Finset E(G)) = {ca.1, cb.1}
        from ?_, Finset.sum_pair hcab, hia, hib]
      · norm_num
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hg, hgt⟩
        rcases himg g hg (by rw [hgt]; exact ht₂w) with h' | h'
        · exact absurd (hgt.symm.trans h') ht₂1
        · exact h'.2
      · rintro (rfl | rfl)
        exacts [⟨hcah, ht₂def⟩, ⟨hcbh, hcb2⟩]
    have hh' : ∀ h', h' ≠ h → φ.edgeLengthMatrix h' t₂ = φ.edgeLengthMatrix h' t₃ := by
      intro h' hh'
      refine φ.edgeLengthMatrix_apply_eq_of_zero_change ht₂w ht₃w (fun g hg hgw ↦ ?_)
        (fun B hB _ ↦ hr0 B hB) (fun B hB hBe ↦ ?_) (fun _ _ _ g _ hd ↦ hdng.2 g hd)
      · rcases hat_w _ hgw with h1 | h2 | h3
        · exfalso
          have h0 := hcol1 h'
          simp only [hh', ↓reduceIte] at h0
          rw [hentry] at h0
          refine (Finset.sum_pos (fun g' _ ↦ ?_) ⟨g, by simp [hg, h1]⟩).ne' h0
          have := φ.edgeIndex_pos g'
          positivity
        · exact .inl h2
        · exact .inr h3
      · have hess := mem_essentialVertices_of_mem_chainEnds hBe
        have hBV := hess.1
        rw [vertexSet_deleteDangling] at hBV
        exact hess.2 (hdiv_w B hB hBV.2)
    have hli := hfr.linearIndependent
    have key := linearIndependent_iff'.mp hli {t₁, t₂, t₃}
      (fun i ↦ if i = t₂ then -1 else 1) (by
        rw [Finset.sum_insert (by simp [ht₂1.symm, ht₃1.symm]), Finset.sum_pair ht₃2.symm]
        funext h''
        simp only [Pi.add_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply,
          ht₂1.symm, ht₃2, ite_true, ite_false]
        by_cases hh : h'' = h
        · rw [hh, hh2, hh3, hcol1]; simp only [↓reduceIte]; ring
        · rw [hh' h'' hh, hcol1]; simp only [hh, ↓reduceIte]; ring)
    have := key t₁ (by simp)
    simp [ht₂1.symm] at this
  -- Combine: `e` and `f` are reached past the starts, since their image is not `t₁`.
  have het₁ : φ.edgeMap e ≠ t₁ := fun h' ↦ hel v (by rw [h']; exact ht₁v) hv
  obtain ⟨s_e, hs_e, r_e, hr_e, hre⟩ := hcov e.val (hchA ▸ he)
  obtain ⟨s_f, hs_f, r_f, hr_f, hrf⟩ := hcov f.val (hchA ▸ hf)
  have hre' : r_e.1 = e := Subtype.ext hre
  have hrf' : r_f.1 = f := Subtype.ext hrf
  have hpast : ∀ s ∈ Sg, ∀ r, φ.edgeMap r.1 ≠ t₁ → r ≠ s := by
    intro s hs r hr hrs
    subst hrs
    exact hr (hs1 r hs)
  have hre1 : φ.edgeMap r_e.1 ≠ t₁ := by rw [hre']; exact het₁
  have hrf1 : φ.edgeMap r_f.1 ≠ t₁ := by rw [hrf', ← hef]; exact het₁
  have hef' : φ.edgeMap r_e.1 = φ.edgeMap r_f.1 := by rw [hre', hrf']; exact hef
  have hne' : r_e.1 ≠ r_f.1 := by rw [hre', hrf']; exact hne
  rcases hs_e with rfl | rfl <;> rcases hs_f with rfl | rfl
  · exact hsame _ (by simp [Sg]) r_e r_f hr_e hr_f hne' hef'
  · exact hdiff r_e r_f hr_e hr_f (hpast _ (by simp [Sg]) r_e hre1)
      (hpast _ (by simp [Sg]) r_f hrf1) hef'
  · exact hdiff r_f r_e hr_f hr_e (hpast _ (by simp [Sg]) r_f hrf1)
      (hpast _ (by simp [Sg]) r_e hre1) hef'.symm
  · exact hsame _ (by simp [Sg]) r_e r_f hr_e hr_f hne' hef'

omit [Finite V(T)] in
/-- DV19, Lemma 60. A change-minimal DT-morphism of full rank satisfies pass-once. -/
theorem IsChangeMinimal.passOnce (hG : G.Connected) (hT : T.IsTree) [Fintype E(T)]
    (hcm : φ.IsChangeMinimal) (hfr : φ.HasFullRank) : φ.PassOnce := fun h ↦
  φ.passOnceAt_of_isChangeMinimalAt hG hT (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)
    (IsChangeMinimal.noReturn φ hG hcm (IsChangeMinimal.danglingNoGlue φ hG hcm hfr)) hfr h
    fun v _ _ ↦ ⟨hcm v, fun _ w _ ↦ hcm w⟩
omit [Finite V(T)] in
/-- DV19, Proposition 61 (the edge-length map is local). If the leaves of `T` are change-minimal,
then `φ` satisfies pass-once if and only if, for all `h` and `t`, the entry `a_{h t}` is
(a) 2 if `h` passes above a leaf `v` and `t` is incident to `v`; (b) `1/|e|` if `h` passes through
an edge `e` above `t`, and `t` is not incident to a leaf; (c) 0 otherwise.

The paper's hypothesis that `T` is a tree is not needed. -/
theorem passOnce_iff (hG : G.Connected)
    (hleaf : ∀ v : V(T), T.degree v.val = 1 → φ.IsChangeMinimalAt v) :
    φ.PassOnce ↔ ∀ (h : E(combinatorialType G)) (t : E(T)),
      (∀ v : V(T), T.degree v.val = 1 → T.Inc t.val v.val → φ.PassesAbove h v →
        φ.edgeLengthMatrix h t = 2) ∧
      ((∀ v : V(T), T.Inc t.val v.val → T.degree v.val ≠ 1) →
        ∀ e : E(G), e.val ∈ h.val → φ.edgeMap e = t →
          φ.edgeLengthMatrix h t = 1 / φ.edgeIndex e) ∧
      (¬ φ.PassesOver h t → φ.edgeLengthMatrix h t = 0) := by
  -- (a) holds by Rem. 51 at the change-minimal leaf and (c) because the sum is empty; (b) says
  -- that `h` has one edge above each `t` not at a leaf, which is pass-once.
  classical
  have := Fintype.ofFinite E(G)
  have hentry : ∀ h t, φ.edgeLengthMatrix h t = ∑ e ∈ ({e | e.val ∈ h.val ∧ φ.edgeMap e = t} :
      Finset E(G)), (1 : ℝ) / φ.edgeIndex e := fun h t ↦ by
    rw [edgeLengthMatrix]
    exact finsum_cond_eq_sum_of_cond_iff _ (by simp)
  have hA : ∀ (h : E(combinatorialType G)) (t : E(T)) (v : V(T)), T.degree v.val = 1 →
      T.Inc t.val v.val → φ.PassesAbove h v → φ.edgeLengthMatrix h t = 2 := fun h t v hv htv hh ↦ by
    rw [edgeLengthMatrix_col_of_degree_eq_one φ hG hv htv (hleaf v hv) hh h]
    simp
  have hC : ∀ h t, ¬ φ.PassesOver h t → φ.edgeLengthMatrix h t = 0 := fun h t hno ↦ by
    rw [hentry]
    exact Finset.sum_eq_zero fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact absurd ⟨e, he.1, he.2⟩ hno
  constructor
  · intro hpo h t
    refine ⟨fun v hv htv hh ↦ hA h t v hv htv hh, fun hnl e he het ↦ ?_, hC h t⟩
    rw [hentry, Finset.sum_eq_single_of_mem e (by simp [he, het]) fun f hf hfe ↦ ?_]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact absurd (hpo h ⟨hf.1, by rw [hf.2]; exact hnl⟩ ⟨he, by rw [het]; exact hnl⟩
      (hf.2.trans het.symm)) hfe
  · intro H h e he f hf hef
    by_contra hne
    have hb := (H h (φ.edgeMap e)).2.1 he.2 e he.1 rfl
    rw [hentry] at hb
    have hle := Finset.add_le_sum (f := fun g : E(G) ↦ (1 : ℝ) / φ.edgeIndex g)
      (fun g _ ↦ by positivity) (s := {g | g.val ∈ h.val ∧ φ.edgeMap g = φ.edgeMap e})
      (by simp [he.1]) (by simp [hf.1, hef]) hne
    have : (0 : ℝ) < 1 / φ.edgeIndex f := by
      have := φ.edgeIndex_pos f
      positivity
    linarith

end DTMorphism

end DV19
