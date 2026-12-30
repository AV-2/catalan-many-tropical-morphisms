/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Gluing.Quotient
public import DV19.Morphism.Tropical
public import DV19.CoolsDraisma.Concrete
public import DV19.ForMathlib.Graph.CactusSplit
public import Mathlib.Algebra.BigOperators.Field

/-!
# The cycle map

A cycle `p` from a mark `z₀`,
with an odd set `R` of marks, the others paired consecutively along the walk before a dominant
edge `e_j` (`2 ℓ(p) < 3 ℓ(e_j)`), maps to a segment with degree `|R| / 2 + 2`, every mark having
index `2` and `r ≥ 1`. Read from `z₀`:
* the **B-strand** runs along the walk from `z₀` to the start of `e_j`, with slope `2` on the arcs
  inside the pairs and `1` elsewhere; the **A-strand** runs backwards from `z₀` to the end of
  `e_j`, with slope `1`;
* the two strands meet again at the **second fold** `Λ = (ℓ(e_j) + posB j + posA (j + 1)) / 2`,
  strictly inside `e_j` by dominance (`posB_j_lt_fold`, `posA_j_lt_fold`), so no case split is
  needed;
* the target is the path on the sorted positions (`Graph.pathEnds`), with lengths the
  consecutive differences;
* it is the DT-morphism of a gluing datum (DV19, Def. 37, Lemma 38) with `k + 2` sheets: the
  A-strand `0`, the B-strand `1`, and a sheet `t + 2` for each pair `t`, glued to the B-strand
  over the arc of the pair (doubling it) and hanging off it elsewhere (`pairDatum`).

Over a path every valency is at most `2`, so the Riemann–Hurwitz condition of a datum holds for any
relations (`pathDatum`); `r ≥ 1` at a mark comes from an edge next to it that splits its class
(`one_le_r_pathDatum`).

The source graph `W/∼` is described explicitly: its vertices are the source cycle `cycV m`
(`m < 2n`: up the B-strand, back down the A-strand) and the pendant arcs `pendV q a` of the pair
sheets (`exists_vert`, `exists_edge`), with links `cycE_isLink`, `pendE_isLink`; the source
lengths along the arc below each edge `e_i` of the cycle add up to `ℓ(e_i)` (`sum_arc`). The
modification (CoolsDraisma/CycleMapMod) is built on this description.

* LeanSearch "path graph on Fin (n+1) multigraph with edges i to i+1": only
  `SimpleGraph.pathGraph`; Loogle `Graph ?a ?b, Fin`: no hits; grep of
  `Mathlib/Combinatorics/Graph`, `TauCeti/Combinatorics/Graph` and `DV19/` for `pathGraph`,
  `pathEnds`, `castSucc` graphs: only Tau Ceti's ear decompositions and `SerreGraph.line`. So
  the path is `Graph.ofEnds (pathEnds n)` (DV19's `ofEnds`, with `ofEnds_inc`, `genus_ofEnds`,
  `ofEnds_loopless`, `degree_ofEnds`).
* LeanSearch "equivalence relation collapsing a set to a single class", "setoid whose classes are
  a given set and singletons": `Setoid.mkClasses`, `Setoid.ker`; `blockSetoid` is a `Setoid.ker`.
* Gluing datums: DV19's `GluingDatum`, `toDTMorphism`, `toDTMorphism_r_mk`,
  `hasDegree_toDTMorphism`, `connected_graph`, `vertexIndex_mk`, reused as they are;
  `DTMorphism.finsum_subtype_univ_cond` (CoolsDraisma/Concrete) for the sums over the edges at a
  vertex. `DV19.GenusOne.fold` is the case `k = 0` written by hand.
* Sorting the positions: Mathlib's `Finset.orderIsoOfFin`; telescoping: `Finset.sum_Ico_succ_top`,
  `Finset.sum_Ico_reflect`, `Finset.sum_Ico_consecutive`.

## Main definitions

* `Graph.pathEnds`: the path with `n` edges.
* `DV19.CoolsDraisma.pathDatum`, `DV19.CoolsDraisma.blockSetoid`, `DV19.CoolsDraisma.pairDatum`.
* `DV19.CoolsDraisma.CycleMapData`: the cycle with its lengths, dominant edge and pairs;
  `.ofWalk` from a cycle walk; `.datum`, `.morphism` (the cycle map), `.vertex` (the vertex below a
  vertex of the cycle), `.cycV`, `.cycE`, `.pendV`, `.pendE` (the source graph).

## Main statements

* `DV19.CoolsDraisma.CycleMapData.vertex_zero_spec`, `vertex_ps_spec`, `vertex_qs_spec`:
  index `2` and `r ≥ 1` at every mark.
* `DV19.CoolsDraisma.CycleMapData.sum_arc`: the source lengths telescope along each edge.
* `DV19.CoolsDraisma.exists_cycleMorphism_marks`: the cycle map without the modification (see
  `DV19.CoolsDraisma.exists_cycleMorphism` in CoolsDraisma/CycleMapMod for the full statement).
-/

@[expose] public section

open Graph Finset

/-! ### The path with `n` edges -/

namespace Graph

/-- The ends of the path with `n` edges on `Fin (n + 1)`: the edge `i` joins `i` and `i + 1`. -/
def pathEnds (n : ℕ) : Fin n → Fin (n + 1) × Fin (n + 1) := fun i ↦ (i.castSucc, i.succ)

variable {n : ℕ}

/-- The edge `t` of the path is at the vertices `t` and `t + 1`. -/
theorem ofEnds_pathEnds_inc {t : Fin n} {v : Fin (n + 1)} :
    (ofEnds (pathEnds n)).Inc t v ↔ v.val = t.val ∨ v.val = t.val + 1 := by
  rw [ofEnds_inc]
  simp [pathEnds, Fin.ext_iff]

/-- Every `v : Fin (n + 1)` is a vertex of the path. -/
theorem mem_vertexSet_pathEnds (v : Fin (n + 1)) : v ∈ V(ofEnds (pathEnds n)) :=
  Set.mem_univ v

/-- Every `t : Fin n` is an edge of the path. -/
theorem mem_edgeSet_pathEnds (t : Fin n) : t ∈ E(ofEnds (pathEnds n)) := by
  simp

/-- The path is loopless. -/
instance : (ofEnds (pathEnds n)).Loopless := ofEnds_loopless fun _ ↦ Fin.castSucc_lt_succ.ne

/-- The path is connected: every vertex reaches `0` along the edges below it. -/
theorem connected_ofEnds_pathEnds (n : ℕ) : (ofEnds (pathEnds n)).Connected := by
  have key : ∀ (m : ℕ) (hm : m < n + 1), (ofEnds (pathEnds n)).Reachable 0 ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => exact fun _ ↦ Reachable.refl (Set.mem_univ _)
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans (IsLink.reachable (e := (⟨m, by omega⟩ : Fin n)) ?_)
      exact Or.inl ⟨rfl, rfl⟩
  exact connected_iff_forall_reachable.mpr ⟨⟨0, Set.mem_univ _⟩,
    fun x y _ _ ↦ (key x.val x.isLt).symm.trans (key y.val y.isLt)⟩

/-- The path is a tree. -/
theorem isTree_ofEnds_pathEnds (n : ℕ) : (ofEnds (pathEnds n)).IsTree := by
  rw [isTree_iff_connected_and_genus_eq_zero, genus_ofEnds]
  exact ⟨connected_ofEnds_pathEnds n, by simp⟩

/-- A sum over the edges `t` with `t = c` is the term at `c`, if there is an edge `c`. -/
theorem sum_filter_val_eq {M : Type*} [AddCommMonoid M] (g : Fin n → M) (c : ℕ) :
    ∑ t ∈ univ.filter (fun t : Fin n ↦ t.val = c), g t = if h : c < n then g ⟨c, h⟩ else 0 := by
  split_ifs with h
  · refine Finset.sum_eq_single_of_mem _ (by simp) fun b hb hne ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hb
    exact absurd (Fin.ext hb) hne
  · refine Finset.sum_eq_zero fun t ht ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at ht
    omega

/-- A sum over the edges of the path at a vertex `v`: the edge `v - 1` (if `0 < v`) and the edge
`v` (if `v < n`). -/
theorem sum_filter_inc_pathEnds {M : Type*} [AddCommMonoid M] (g : Fin n → M)
    (v : Fin (n + 1)) :
    ∑ t ∈ univ.filter (fun t ↦ (ofEnds (pathEnds n)).Inc t v), g t =
      (if h : 0 < v.val then g ⟨v.val - 1, by omega⟩ else 0) +
        if h : v.val < n then g ⟨v.val, h⟩ else 0 := by
  have hf : univ.filter (fun t : Fin n ↦ (ofEnds (pathEnds n)).Inc t v) =
      univ.filter (fun t : Fin n ↦ t.val + 1 = v.val) ∪
        univ.filter (fun t : Fin n ↦ t.val = v.val) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_union, ofEnds_pathEnds_inc]
    omega
  rw [hf, sum_union (disjoint_filter.mpr fun t _ h₁ h₂ ↦ by omega), sum_filter_val_eq]
  congr 1
  by_cases h0 : 0 < v.val
  · have h1 : v.val - 1 < n := by omega
    rw [filter_congr (q := fun t : Fin n ↦ t.val = v.val - 1) (fun t _ ↦ by omega),
      sum_filter_val_eq]
    simp only [h0, h1, ↓reduceDIte]
  · simp only [h0, ↓reduceDIte]
    exact Finset.sum_eq_zero fun t ht ↦ by simp at ht; omega

/-- Valencies in the path: `2` inside, `1` at the two ends (if `n > 0`). -/
theorem degree_ofEnds_pathEnds (v : Fin (n + 1)) :
    (ofEnds (pathEnds n)).degree v = (if 0 < v.val then 1 else 0) + if v.val < n then 1 else 0 := by
  rw [degree_ofEnds]
  have : ∀ t : Fin n, ((if (pathEnds n t).1 = v then 1 else 0) +
      if (pathEnds n t).2 = v then 1 else 0) =
      if (ofEnds (pathEnds n)).Inc t v then 1 else 0 := fun t ↦ by
    simp only [ofEnds_pathEnds_inc, pathEnds, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    by_cases h₁ : t.val = v.val <;> by_cases h₂ : t.val + 1 = v.val <;> simp [h₁, h₂]
    omega
  simp only [this]
  rw [← sum_filter, sum_filter_inc_pathEnds]
  split_ifs <;> rfl

/-- Degenerate: the path with no edge is one vertex of valency `0`. -/
example : (ofEnds (pathEnds 0)).degree 0 = 0 := by
  rw [degree_ofEnds_pathEnds]
  decide

/-- The path with two edges: its middle vertex has valency `2`, its ends valency `1`. -/
example : (ofEnds (pathEnds 2)).degree 1 = 2 ∧ (ofEnds (pathEnds 2)).degree 2 = 1 := by
  rw [degree_ofEnds_pathEnds, degree_ofEnds_pathEnds]
  decide

end Graph

namespace DV19.CoolsDraisma

/-! ### Gluing datums over a path -/

section PathDatum

variable {n d : ℕ}

/-- A gluing datum (DV19, Def. 37) over the path with `n` edges, from relations `vr v` over its
vertices and `er t` over its edges such that `er t` refines the relations at both ends of `t`, and
every sheet is glued somewhere to a sheet `b`. Over a path the Riemann–Hurwitz condition holds
automatically: every valency is at most `2`. -/
def pathDatum (hd : 0 < d) (vr : Fin (n + 1) → Setoid (Fin d)) (er : Fin n → Setoid (Fin d))
    (href : ∀ t, er t ≤ vr t.castSucc ∧ er t ≤ vr t.succ) (b : Fin d)
    (hconn : ∀ i, ∃ v, vr v i b) : GluingDatum (ofEnds (pathEnds n)) d where
  vertexRel v := vr v.val
  edgeRel t := er t.val
  isTree := isTree_ofEnds_pathEnds n
  finite_vertexSet := Set.toFinite _
  finite_edgeSet := Set.toFinite _
  pos := hd
  refinement v t h := by
    rcases ofEnds_inc.mp h with h | h
    · rw [h]
      exact (href t.val).1
    · rw [h]
      exact (href t.val).2
  connectedness := by
    let T := ofEnds (pathEnds n)
    let step := GluingStep T (fun v ↦ vr v.val) (fun t ↦ er t.val)
    let v₀ : V(T) := ⟨0, Set.mem_univ _⟩
    -- along a sheet down to the vertex `0`
    have hdown : ∀ (m : ℕ) (hm : m < n + 1) (i : Fin d),
        Relation.EqvGen step (.inl ⟨⟨m, hm⟩, Set.mem_univ _⟩, i) (.inl v₀, i) := by
      intro m
      induction m with
      | zero => exact fun _ i ↦ .refl _
      | succ m ih =>
        intro hm i
        have h₁ : step (.inl ⟨⟨m + 1, hm⟩, Set.mem_univ _⟩, i)
            (.inr ⟨⟨m, by omega⟩, mem_edgeSet_pathEnds _⟩, i) :=
          ⟨ofEnds_pathEnds_inc.mpr (.inr rfl), rfl⟩
        have h₂ : step (.inr ⟨⟨m, by omega⟩, mem_edgeSet_pathEnds _⟩, i)
            (.inl ⟨⟨m, by omega⟩, Set.mem_univ _⟩, i) :=
          ⟨ofEnds_pathEnds_inc.mpr (.inl rfl), rfl⟩
        exact (Relation.EqvGen.rel _ _ h₁).trans _ _ _
          ((Relation.EqvGen.rel _ _ h₂).trans _ _ _ (ih (by omega) i))
    have hv : ∀ (v : V(T)) (i : Fin d), Relation.EqvGen step (.inl v, i) (.inl v₀, i) :=
      fun v i ↦ hdown v.val.val v.val.isLt i
    have key : ∀ x, Relation.EqvGen step x (.inl v₀, b) := by
      have hsheet : ∀ i, Relation.EqvGen step (.inl v₀, i) (.inl v₀, b) := fun i ↦ by
        obtain ⟨w, hw⟩ := hconn i
        have h₁ : step (.inl ⟨w, Set.mem_univ _⟩, i) (.inl ⟨w, Set.mem_univ _⟩, b) := ⟨rfl, hw⟩
        exact ((hv _ i).symm _ _).trans _ _ _ ((Relation.EqvGen.rel _ _ h₁).trans _ _ _ (hv _ b))
      rintro ⟨v | t, i⟩
      · exact (hv v i).trans _ _ _ (hsheet i)
      · have h₁ : step (.inr t, i) (.inl ⟨t.val.castSucc, Set.mem_univ _⟩, i) :=
          ⟨ofEnds_pathEnds_inc.mpr (.inl rfl), rfl⟩
        exact (Relation.EqvGen.rel _ _ h₁).trans _ _ _ ((hv _ i).trans _ _ _ (hsheet i))
    exact fun p q ↦ (key p).trans _ _ _ ((key q).symm _ _)
  rh v i := by
    set X := {j | vr v.val i j}
    have hX : 1 ≤ X.ncard :=
      Nat.one_le_iff_ne_zero.mpr (Set.ncard_pos (Set.toFinite _) |>.mpr ⟨i, Setoid.refl' _ i⟩).ne'
    have hk : ∀ t, 1 ≤ (Quotient.mk (er t) '' X).ncard := fun t ↦
      Nat.one_le_iff_ne_zero.mpr (Set.ncard_pos (Set.toFinite _) |>.mpr
        ⟨_, Set.mem_image_of_mem _ (Setoid.refl' _ i)⟩).ne'
    have hsum := DTMorphism.finsum_subtype_univ_cond (S := E(ofEnds (pathEnds n)))
      mem_edgeSet_pathEnds (fun t ↦ (ofEnds (pathEnds n)).Inc t v.val)
      (fun t ↦ (Quotient.mk (er t) '' X).ncard)
    change ((∑ᶠ (t : E(ofEnds (pathEnds n))) (_ : (ofEnds (pathEnds n)).Inc t.val v.val),
      (fun t ↦ (Quotient.mk (er t) '' X).ncard) t.val : ℕ) : ℤ) - 2 ≥ _
    rw [hsum, sum_filter_inc_pathEnds, degree_ofEnds_pathEnds]
    by_cases h0 : 0 < v.val.val <;> by_cases hn : v.val.val < n
    · have h₁ := hk ⟨v.val.val - 1, by omega⟩
      have h₂ := hk ⟨v.val.val, hn⟩
      simp only [h0, hn, ↓reduceDIte, ↓reduceIte]
      push_cast
      nlinarith
    · have h₁ := hk ⟨v.val.val - 1, by omega⟩
      simp only [h0, hn, ↓reduceDIte, ↓reduceIte]
      push_cast
      nlinarith
    · have h₂ := hk ⟨v.val.val, hn⟩
      simp only [h0, hn, ↓reduceDIte, ↓reduceIte]
      push_cast
      nlinarith
    · simp only [h0, hn, ↓reduceDIte, ↓reduceIte]
      push_cast
      nlinarith

variable {hd : 0 < d} {vr : Fin (n + 1) → Setoid (Fin d)} {er : Fin n → Setoid (Fin d)}
  {href : ∀ t, er t ≤ vr t.castSucc ∧ er t ≤ vr t.succ} {b : Fin d} {hconn : ∀ i, ∃ v, vr v i b}

/-- The vertex `⟨v, ⟦i⟧⟩` of `W/∼` for a gluing datum over the path: the class of the sheet `i`
over the vertex `v`. -/
abbrev pathVertex (M : GluingDatum (ofEnds (pathEnds n)) d) (v : Fin (n + 1)) (i : Fin d) :
    V(M.graph) :=
  ⟨⟨⟨v, mem_vertexSet_pathEnds v⟩, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩

/-- The edge `⟨t, ⟦i⟧⟩` of `W/∼` for a gluing datum over the path: the class of the sheet `i` over
the edge `t`. -/
abbrev pathEdge (M : GluingDatum (ofEnds (pathEnds n)) d) (t : Fin n) (i : Fin d) :
    E(M.graph) :=
  ⟨⟨⟨t, mem_edgeSet_pathEnds t⟩, Quotient.mk _ i⟩, by rw [M.edgeSet_graph]; exact Set.mem_univ _⟩

/-- The edge `⟨t, ⟦i⟧⟩` joins `⟨t, ⟦i⟧⟩` and `⟨t + 1, ⟦i⟧⟩`. -/
theorem pathEdge_isLink (M : GluingDatum (ofEnds (pathEnds n)) d) (t : Fin n) (i : Fin d) :
    M.graph.IsLink (pathEdge M t i).val (pathVertex M t.castSucc i).val
      (pathVertex M t.succ i).val :=
  M.isLink_mk (v := ⟨t.castSucc, mem_vertexSet_pathEnds _⟩)
    (w := ⟨t.succ, mem_vertexSet_pathEnds _⟩)
    (Or.inl ⟨rfl, rfl⟩) i

/-- The index of `⟨v, ⟦i⟧⟩` over the path datum: the size of the class of `i` under `vr v`. -/
theorem vertexIndex_pathDatum (v : Fin (n + 1)) (i : Fin d) :
    (pathDatum hd vr er href b hconn).vertexIndex (pathVertex _ v i) = {j | vr v i j}.ncard :=
  GluingDatum.vertexIndex_mk _ _ i _

/-- If an edge `t` at `v` splits the class of `i` under `vr v` (two members of the class lie in
different classes of `er t`), then `r(⟨v, ⟦i⟧⟩) ≥ 1`. -/
theorem one_le_r_pathDatum (v : Fin (n + 1)) (i : Fin d) (t : Fin n)
    (ht : v.val = t.val ∨ v.val = t.val + 1) {i₁ i₂ : Fin d} (h₁ : vr v i i₁) (h₂ : vr v i i₂)
    (h₁₂ : ¬ er t i₁ i₂) : 1 ≤ (pathDatum hd vr er href b hconn).toDTMorphism.r
      (pathVertex _ v i) := by
  rw [pathVertex, GluingDatum.toDTMorphism_r_mk]
  set X := {j | vr v i j}
  have hX : 1 ≤ X.ncard :=
    Nat.one_le_iff_ne_zero.mpr (Set.ncard_pos (Set.toFinite _) |>.mpr ⟨i, Setoid.refl' _ i⟩).ne'
  have hk : ∀ t, 1 ≤ (Quotient.mk (er t) '' X).ncard := fun t ↦
    Nat.one_le_iff_ne_zero.mpr (Set.ncard_pos (Set.toFinite _) |>.mpr
      ⟨_, Set.mem_image_of_mem _ (Setoid.refl' _ i)⟩).ne'
  have hk₂ : 2 ≤ (Quotient.mk (er t) '' X).ncard :=
    (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨_, Set.mem_image_of_mem _ h₁, _,
      Set.mem_image_of_mem _ h₂, fun h ↦ h₁₂ (Quotient.exact h)⟩
  have hsum := DTMorphism.finsum_subtype_univ_cond (S := E(ofEnds (pathEnds n)))
    mem_edgeSet_pathEnds (fun t ↦ (ofEnds (pathEnds n)).Inc t v)
    (fun t ↦ (Quotient.mk (er t) '' X).ncard)
  change ((∑ᶠ (t : E(ofEnds (pathEnds n))) (_ : (ofEnds (pathEnds n)).Inc t.val v),
    (fun t ↦ (Quotient.mk (er t) '' X).ncard) t.val : ℕ) : ℤ) - 2 - (X.ncard : ℤ) * _ ≥ 1
  rw [hsum, sum_filter_inc_pathEnds, degree_ofEnds_pathEnds]
  rcases ht with ht | ht
  · have hn : v.val < n := ht ▸ t.isLt
    obtain rfl : t = ⟨v.val, hn⟩ := Fin.ext ht.symm
    by_cases h0 : 0 < v.val
    · have := hk ⟨v.val - 1, by omega⟩
      simp only [h0, hn, ↓reduceDIte, ↓reduceIte]
      push_cast
      nlinarith
    · simp only [h0, hn, ↓reduceDIte, ↓reduceIte]
      push_cast
      nlinarith
  · have h0 : 0 < v.val := by omega
    have h1 : v.val - 1 < n := by omega
    obtain rfl : t = ⟨v.val - 1, h1⟩ := Fin.ext (by simp; omega)
    by_cases hn : v.val < n
    · have := hk ⟨v.val, hn⟩
      simp only [h0, hn, ↓reduceDIte, ↓reduceIte]
      push_cast
      nlinarith
    · simp only [h0, hn, ↓reduceDIte, ↓reduceIte]
      push_cast
      nlinarith

end PathDatum

/-! ### One block and singletons -/

section Block

variable {d : ℕ} {X Y : Finset (Fin d)} {i i' : Fin d}

/-- The gluing relation on `[d]` whose classes are the block `X` and singletons, the kernel of `i ↦
none` on `X`, `i ↦ some i` off it. Mathlib's `Setoid.ker` is used; `Setoid.mkClasses` would need the
partition as a set of sets. -/
def blockSetoid (X : Finset (Fin d)) : Setoid (Fin d) :=
  Setoid.ker fun i ↦ if i ∈ X then (none : Option (Fin d)) else some i

/-- `i ∼ i'` when both are in the block, or `i = i'`. -/
theorem blockSetoid_iff : blockSetoid X i i' ↔ (i ∈ X ∧ i' ∈ X) ∨ i = i' := by
  rw [blockSetoid, Setoid.ker_def]
  by_cases hi : i ∈ X <;> by_cases hi' : i' ∈ X <;> simp only [hi, hi', ↓reduceIte]
  · simp
  · simp only [reduceCtorEq, and_false, false_or, false_iff]
    rintro rfl
    exact hi' hi
  · simp only [reduceCtorEq, and_true, false_or, false_iff]
    rintro rfl
    exact hi hi'
  · simp

/-- A smaller block gives a finer relation. -/
theorem blockSetoid_mono (h : Y ⊆ X) : blockSetoid Y ≤ blockSetoid X := fun _ _ hii' ↦ by
  rw [blockSetoid_iff] at hii' ⊢
  exact hii'.imp_left fun h' ↦ ⟨h h'.1, h h'.2⟩

/-- The class of a member of the block is the block. -/
theorem setOf_blockSetoid_of_mem (hi : i ∈ X) : {j | blockSetoid X i j} = ↑X := by
  ext j
  simp only [Set.mem_ofPred_eq, blockSetoid_iff, mem_coe]
  exact ⟨fun h ↦ h.elim And.right (· ▸ hi), fun h ↦ .inl ⟨hi, h⟩⟩

/-- The class of a non-member of the block is a singleton. -/
theorem setOf_blockSetoid_of_notMem (hi : i ∉ X) : {j | blockSetoid X i j} = {i} := by
  ext j
  simp only [Set.mem_ofPred_eq, blockSetoid_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun h' ↦ absurd h'.1 hi) Eq.symm, fun h ↦ .inr h.symm⟩

/-- Degenerate: with the empty block every class is a singleton. -/
example : ¬ blockSetoid (∅ : Finset (Fin 2)) 0 1 := by
  rw [blockSetoid_iff]
  decide

/-- With the block `{0, 1}` of `[3]`, `0 ∼ 1` but not `0 ∼ 2`. -/
example : blockSetoid ({0, 1} : Finset (Fin 3)) 0 1 ∧
    ¬ blockSetoid ({0, 1} : Finset (Fin 3)) 0 2 := by
  simp only [blockSetoid_iff]
  decide

end Block

/-! ### The pair datum -/

section PairDatum

variable {n k : ℕ} (P Q : Fin k → ℕ)

/-- The block over the vertex `v` of the target path, for `k` pairs and `k + 2` sheets. Sheet `1`
(the B-strand) is glued to sheet `0` (the A-strand) over the two ends `0` and `n` (the two folds),
and to the sheet `t + 2` of the pair `t` over the vertices `P t ≤ v ≤ Q t` (the doubled arc of the
pair). -/
def pairVertexBlock (n v : ℕ) : Finset (Fin (k + 2)) :=
  univ.filter fun i ↦ i.val = 1 ∨ (i.val = 0 ∧ (v = 0 ∨ v = n)) ∨
    ∃ t : Fin k, i.val = t.val + 2 ∧ P t ≤ v ∧ v ≤ Q t

/-- The block over the edge `t` of the target path. Sheet `1` is glued to the sheet `t' + 2` of the
pair `t'` over the edges `P t' ≤ t < Q t'`. -/
def pairEdgeBlock (t : ℕ) : Finset (Fin (k + 2)) :=
  univ.filter fun i ↦ i.val = 1 ∨ ∃ t' : Fin k, i.val = t'.val + 2 ∧ P t' ≤ t ∧ t < Q t'

variable {P Q}

/-- Membership in the block over a vertex. -/
theorem mem_pairVertexBlock {v : ℕ} {i : Fin (k + 2)} : i ∈ pairVertexBlock P Q n v ↔
    i.val = 1 ∨ (i.val = 0 ∧ (v = 0 ∨ v = n)) ∨
      ∃ t : Fin k, i.val = t.val + 2 ∧ P t ≤ v ∧ v ≤ Q t := by
  simp [pairVertexBlock]

/-- Membership in the block over an edge. -/
theorem mem_pairEdgeBlock {t : ℕ} {i : Fin (k + 2)} : i ∈ pairEdgeBlock P Q t ↔
    i.val = 1 ∨ ∃ t' : Fin k, i.val = t'.val + 2 ∧ P t' ≤ t ∧ t < Q t' := by
  simp [pairEdgeBlock]

/-- Refinement at the left end `t` of the edge `t`. -/
theorem pairEdgeBlock_subset_left (t : ℕ) : pairEdgeBlock P Q t ⊆ pairVertexBlock P Q n t :=
  fun i hi ↦ by
    rw [mem_pairEdgeBlock] at hi
    rw [mem_pairVertexBlock]
    rcases hi with h | ⟨t', h, h₁, h₂⟩
    · exact .inl h
    · exact .inr (.inr ⟨t', h, h₁, h₂.le⟩)

/-- Refinement at the right end `t + 1` of the edge `t`. -/
theorem pairEdgeBlock_subset_right (t : ℕ) :
    pairEdgeBlock P Q t ⊆ pairVertexBlock P Q n (t + 1) := fun i hi ↦ by
  rw [mem_pairEdgeBlock] at hi
  rw [mem_pairVertexBlock]
  rcases hi with h | ⟨t', h, h₁, h₂⟩
  · exact .inl h
  · exact .inr (.inr ⟨t', h, by omega, h₂⟩)

/-- The B-strand is in every block over a vertex. -/
theorem one_mem_pairVertexBlock (v : ℕ) : (1 : Fin (k + 2)) ∈ pairVertexBlock P Q n v :=
  mem_pairVertexBlock.mpr (.inl (Fin.val_one k))

/-- The sheet `0` (the A-strand) is glued over no edge. -/
theorem zero_notMem_pairEdgeBlock (t : ℕ) : (0 : Fin (k + 2)) ∉ pairEdgeBlock P Q t := by
  rw [mem_pairEdgeBlock]
  simp

variable (P Q) in
/-- The gluing datum of the cycle map over the path with `n` edges, with `k + 2` sheets (DV19, Def.
37): the A-strand `0`, the B-strand `1`, and the sheet `t + 2` of each pair `t`, glued as in
`pairVertexBlock` and `pairEdgeBlock`. Each sheet `t + 2` meets the B-strand over `P t`. -/
def pairDatum (hPQ : ∀ t, P t ≤ Q t) (hQ : ∀ t, Q t ≤ n) :
    GluingDatum (ofEnds (pathEnds n)) (k + 2) :=
  pathDatum (by omega) (fun v ↦ blockSetoid (pairVertexBlock P Q n v.val))
    (fun t ↦ blockSetoid (pairEdgeBlock P Q t.val))
    (fun t ↦ ⟨blockSetoid_mono (pairEdgeBlock_subset_left t.val),
      blockSetoid_mono (pairEdgeBlock_subset_right t.val)⟩) 1
    (fun i ↦ by
      by_cases hi : i.val ≤ 1
      · refine ⟨0, blockSetoid_iff.mpr (.inl ⟨mem_pairVertexBlock.mpr ?_,
          one_mem_pairVertexBlock _⟩)⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h | h
        · exact .inr (.inl ⟨h, .inl rfl⟩)
        · exact .inl h
      · have hik : i.val - 2 < k := by omega
        have hv : P ⟨i.val - 2, hik⟩ < n + 1 := by
          have := hPQ ⟨i.val - 2, hik⟩
          have := hQ ⟨i.val - 2, hik⟩
          omega
        refine ⟨⟨_, hv⟩, blockSetoid_iff.mpr (.inl ⟨mem_pairVertexBlock.mpr ?_,
          one_mem_pairVertexBlock _⟩)⟩
        exact .inr (.inr ⟨⟨i.val - 2, hik⟩, by simp only; omega, le_rfl, hPQ _⟩))

variable (hP0 : ∀ t, 0 < P t) (hPQ : ∀ t, P t < Q t) (hQn : ∀ t, Q t < n)
  (hdisj : ∀ t t', t < t' → Q t < P t')
include hP0

/-- Over the first fold `0` the block is `{0, 1}`: the two strands. -/
theorem pairVertexBlock_zero : pairVertexBlock P Q n 0 = {0, 1} := by
  ext i
  rw [mem_pairVertexBlock]
  simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_one, true_or, and_true]
  constructor
  · rintro (h | h | ⟨t, -, h, -⟩)
    · exact .inr h
    · exact .inl h
    · exact absurd h (by have := hP0 t; omega)
  · rintro (h | h)
    · exact .inr (.inl h)
    · exact .inl h

include hPQ hQn hdisj

/-- Over the first mark `P t` of the pair `t` the block is `{1, t + 2}`. -/
theorem pairVertexBlock_left (t : Fin k) : pairVertexBlock P Q n (P t) = {1, t.addNat 2} := by
  ext i
  rw [mem_pairVertexBlock]
  simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.val_one, Fin.val_addNat]
  have h0 := hP0 t
  have h1 := hPQ t
  have h2 := hQn t
  constructor
  · rintro (h | ⟨-, h | h⟩ | ⟨t', h, h₁, h₂⟩)
    · exact .inl h
    · omega
    · omega
    · refine .inr (h.trans ?_)
      rcases lt_trichotomy t' t with h' | rfl | h'
      · have := hdisj t' t h'
        omega
      · rfl
      · have := hdisj t t' h'
        omega
  · rintro (h | h)
    · exact .inl h
    · exact .inr (.inr ⟨t, h, le_rfl, h1.le⟩)

/-- Over the second mark `Q t` of the pair `t` the block is `{1, t + 2}`. -/
theorem pairVertexBlock_right (t : Fin k) : pairVertexBlock P Q n (Q t) = {1, t.addNat 2} := by
  ext i
  rw [mem_pairVertexBlock]
  simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.val_one, Fin.val_addNat]
  have h0 := hP0 t
  have h1 := hPQ t
  have h2 := hQn t
  constructor
  · rintro (h | ⟨-, h | h⟩ | ⟨t', h, h₁, h₂⟩)
    · exact .inl h
    · omega
    · omega
    · refine .inr (h.trans ?_)
      rcases lt_trichotomy t' t with h' | rfl | h'
      · have := hdisj t' t h'
        omega
      · rfl
      · have := hdisj t t' h'
        omega
  · rintro (h | h)
    · exact .inl h
    · exact .inr (.inr ⟨t, h, h1.le, le_rfl⟩)

omit hPQ hQn hdisj in
/-- At the first fold (the base mark `z₀`, over `0`) the index is `2` and `r ≥ 1`: the class `{A,
B}` splits over the edge `0`. -/
theorem vertexIndex_pairDatum_zero (h₁ : ∀ t, P t ≤ Q t) (h₂ : ∀ t, Q t ≤ n) (hn : 0 < n) :
    (pairDatum P Q h₁ h₂).vertexIndex (pathVertex _ 0 1) = 2 ∧
      1 ≤ (pairDatum P Q h₁ h₂).toDTMorphism.r (pathVertex _ 0 1) := by
  refine ⟨(vertexIndex_pathDatum 0 1).trans ?_, ?_⟩
  · change {j | blockSetoid (pairVertexBlock P Q n 0) 1 j}.ncard = 2
    rw [setOf_blockSetoid_of_mem (one_mem_pairVertexBlock 0), Set.ncard_coe_finset,
      pairVertexBlock_zero hP0]
    exact card_pair (by simp)
  · refine one_le_r_pathDatum (i₁ := 0) (i₂ := 1) 0 1 ⟨0, hn⟩ (.inl rfl) ?_ ?_ ?_
    · refine blockSetoid_iff.mpr (.inl ⟨one_mem_pairVertexBlock 0, ?_⟩)
      exact mem_pairVertexBlock.mpr (.inr (.inl ⟨rfl, .inl rfl⟩))
    · exact Setoid.refl' _ _
    · change ¬ blockSetoid (pairEdgeBlock P Q 0) 0 1
      rw [blockSetoid_iff]
      rintro (⟨h, -⟩ | h)
      · exact zero_notMem_pairEdgeBlock 0 h
      · exact absurd (congrArg Fin.val h) (by simp)

/-- At the first mark of a pair (over `P t`) the index is `2` and `r ≥ 1`: the class `{B, t + 2}`
splits over the edge `P t - 1`. -/
theorem vertexIndex_pairDatum_left (h₁ : ∀ t, P t ≤ Q t) (h₂ : ∀ t, Q t ≤ n) (t : Fin k) :
    (pairDatum P Q h₁ h₂).vertexIndex
        (pathVertex _ ⟨P t, by have := hPQ t; have := hQn t; omega⟩ 1) = 2 ∧
      1 ≤ (pairDatum P Q h₁ h₂).toDTMorphism.r
        (pathVertex _ ⟨P t, by have := hPQ t; have := hQn t; omega⟩ 1) := by
  have hb := pairVertexBlock_left hP0 hPQ hQn hdisj (n := n) t
  have hmem : t.addNat 2 ∈ pairVertexBlock P Q n (P t) := by
    rw [hb]
    exact mem_insert_of_mem (mem_singleton_self _)
  refine ⟨(vertexIndex_pathDatum _ 1).trans ?_, ?_⟩
  · change {j | blockSetoid (pairVertexBlock P Q n (P t)) 1 j}.ncard = 2
    rw [setOf_blockSetoid_of_mem (one_mem_pairVertexBlock _), Set.ncard_coe_finset, hb]
    exact card_pair (by simp [Fin.ext_iff])
  · have h0 := hP0 t
    refine one_le_r_pathDatum (i₁ := 1) (i₂ := t.addNat 2) _ 1 ⟨P t - 1, by
      have := hPQ t; have := hQn t; omega⟩ (.inr (by simp only; omega)) (Setoid.refl' _ _)
      (blockSetoid_iff.mpr (.inl ⟨one_mem_pairVertexBlock _, hmem⟩)) ?_
    change ¬ blockSetoid (pairEdgeBlock P Q (P t - 1)) 1 (t.addNat 2)
    simp only [blockSetoid_iff, mem_pairEdgeBlock]
    rintro (⟨-, h | ⟨t', h, h', -⟩⟩ | h)
    · simp at h
    · obtain rfl : t' = t := Fin.ext (by simp at h; omega)
      omega
    · exact absurd (congrArg Fin.val h) (by simp)

/-- At the second mark of a pair (over `Q t`) the index is `2` and `r ≥ 1`: the class `{B, t + 2}`
splits over the edge `Q t`. -/
theorem vertexIndex_pairDatum_right (h₁ : ∀ t, P t ≤ Q t) (h₂ : ∀ t, Q t ≤ n) (t : Fin k) :
    (pairDatum P Q h₁ h₂).vertexIndex (pathVertex _ ⟨Q t, Nat.lt_succ_of_lt (hQn t)⟩ 1) = 2 ∧
      1 ≤ (pairDatum P Q h₁ h₂).toDTMorphism.r
        (pathVertex _ ⟨Q t, Nat.lt_succ_of_lt (hQn t)⟩ 1) := by
  have hb := pairVertexBlock_right hP0 hPQ hQn hdisj (n := n) t
  have hmem : t.addNat 2 ∈ pairVertexBlock P Q n (Q t) := by
    rw [hb]
    exact mem_insert_of_mem (mem_singleton_self _)
  refine ⟨(vertexIndex_pathDatum _ 1).trans ?_, ?_⟩
  · change {j | blockSetoid (pairVertexBlock P Q n (Q t)) 1 j}.ncard = 2
    rw [setOf_blockSetoid_of_mem (one_mem_pairVertexBlock _), Set.ncard_coe_finset, hb]
    exact card_pair (by simp [Fin.ext_iff])
  · refine one_le_r_pathDatum (i₁ := 1) (i₂ := t.addNat 2) _ 1 ⟨Q t, hQn t⟩ (.inl rfl)
      (Setoid.refl' _ _) (blockSetoid_iff.mpr (.inl ⟨one_mem_pairVertexBlock _, hmem⟩)) ?_
    change ¬ blockSetoid (pairEdgeBlock P Q (Q t)) 1 (t.addNat 2)
    simp only [blockSetoid_iff, mem_pairEdgeBlock]
    rintro (⟨-, h | ⟨t', h, -, h'⟩⟩ | h)
    · simp at h
    · obtain rfl : t' = t := Fin.ext (by simp at h; omega)
      omega
    · exact absurd (congrArg Fin.val h) (by simp)

end PairDatum

/-! ### The cycle and its positions -/

/-- The data of the cycle map, read off a cycle walk from the base mark `z₀`. The cycle has `N`
edges, of lengths `len 0, …, len (N - 1)` in the order of the walk; the edge `j` dominates (`2 ℓ(C)
< 3 ℓ(e_j)`); the other marks are the vertices at the support indices `ps t < qs t` of the `k`
pairs, in order, all at most `j` (before the dominant edge). -/
structure CycleMapData where
  /-- The number of edges of the cycle. -/
  N : ℕ
  /-- The support index of the dominant edge `e_j` (from the vertex `j` to the vertex `j + 1`). -/
  j : ℕ
  /-- The number of pairs of marks other than the base mark. -/
  k : ℕ
  /-- The lengths of the edges, in the order of the walk. -/
  len : ℕ → ℝ
  /-- The support index of the first mark of each pair. -/
  ps : Fin k → ℕ
  /-- The support index of the second mark of each pair. -/
  qs : Fin k → ℕ
  j_lt : j < N
  len_pos : ∀ i < N, 0 < len i
  dominant : 2 * ∑ i ∈ range N, len i < 3 * len j
  ps_pos : ∀ t, 0 < ps t
  ps_lt_qs : ∀ t, ps t < qs t
  qs_le : ∀ t, qs t ≤ j
  qs_lt_ps : ∀ t t', t < t' → qs t < ps t'

namespace CycleMapData

variable (D : CycleMapData)

/-- The slope of the B-strand over the cycle edge `i`: `2` inside a pair, `1` elsewhere. -/
noncomputable def slope (i : ℕ) : ℝ :=
  if ∃ t, D.ps t ≤ i ∧ i < D.qs t then 2 else 1

/-- The position of the support index `i ≤ j` on the B-strand, which runs along the walk from `z₀`
with the slopes `slope`: `∑_{i' < i} slope i' · len i'`. -/
noncomputable def posB (i : ℕ) : ℝ :=
  ∑ i' ∈ range i, D.slope i' * D.len i'

/-- The position of the support index `i > j` on the A-strand, which runs backwards from `z₀` with
slope `1`: `∑_{i ≤ i' < N} len i'`. -/
noncomputable def posA (i : ℕ) : ℝ :=
  ∑ i' ∈ Ico i D.N, D.len i'

/-- The second fold, inside the dominant edge, where the two strands meet:
`Λ = (ℓ(e_j) + posB j + posA (j + 1)) / 2`. -/
noncomputable def fold : ℝ :=
  (D.len D.j + D.posB D.j + D.posA (D.j + 1)) / 2

/-- The position of the support index `i`: on the B-strand for `i ≤ j`, on the A-strand after. -/
noncomputable def pos (i : ℕ) : ℝ :=
  if i ≤ D.j then D.posB i else D.posA i

/-- All positions: those of the cycle's vertices and the second fold; they are the vertices of
the target path. -/
noncomputable def positions : Finset ℝ :=
  (range (D.N + 1)).image D.pos ∪ {D.fold}

/-- The number of edges of the target path. -/
noncomputable def numEdges : ℕ :=
  D.positions.card - 1

/-- There is at least one position (the second fold). -/
theorem card_positions : D.positions.card = D.numEdges + 1 := by
  have : 0 < D.positions.card := card_pos.mpr ⟨D.fold, by simp [positions]⟩
  rw [numEdges]
  omega

/-- The positions in increasing order. -/
noncomputable def posIso : Fin (D.numEdges + 1) ≃o D.positions :=
  D.positions.orderIsoOfFin D.card_positions

/-- The position of the vertex `t` of the target path. -/
noncomputable def posVal (t : Fin (D.numEdges + 1)) : ℝ :=
  D.posIso t

/-- The vertex of the target path at a position `x` (and `0` if `x` is not a position). -/
noncomputable def idx (x : ℝ) : Fin (D.numEdges + 1) :=
  if h : x ∈ D.positions then D.posIso.symm ⟨x, h⟩ else 0

/-- The vertex of the target path below the support index `i`. -/
noncomputable def vIdx (i : ℕ) : Fin (D.numEdges + 1) :=
  D.idx (D.pos i)

/-- The vertex of the target path below the first mark of the pair `t`. -/
noncomputable def P (t : Fin D.k) : ℕ :=
  (D.vIdx (D.ps t)).val

/-- The vertex of the target path below the second mark of the pair `t`. -/
noncomputable def Q (t : Fin D.k) : ℕ :=
  (D.vIdx (D.qs t)).val

/-! #### Slopes and positions -/

/-- The slope is at least `1`. -/
theorem one_le_slope (i : ℕ) : 1 ≤ D.slope i := by
  unfold slope
  split_ifs <;> norm_num

/-- The slope is at most `2`. -/
theorem slope_le_two (i : ℕ) : D.slope i ≤ 2 := by
  unfold slope
  split_ifs <;> norm_num

/-- The B-strand starts at `z₀`, at position `0`. -/
theorem posB_zero : D.posB 0 = 0 := by
  simp [posB]

/-- The B-strand grows by `slope i · len i` along the edge `i`. -/
theorem posB_succ (i : ℕ) : D.posB (i + 1) = D.posB i + D.slope i * D.len i := by
  simp [posB, sum_range_succ]

/-- Positions go up along the B-strand. -/
theorem posB_lt_posB {i i' : ℕ} (h : i < i') (h' : i' ≤ D.N) : D.posB i < D.posB i' := by
  rw [posB, posB, ← sum_range_add_sum_Ico _ h.le, lt_add_iff_pos_right]
  refine sum_pos (fun i'' hi'' ↦ ?_) (nonempty_Ico.mpr h)
  rw [mem_Ico] at hi''
  exact mul_pos (lt_of_lt_of_le one_pos (D.one_le_slope _)) (D.len_pos _ (by omega))

/-- Positions go up along the B-strand. -/
theorem posB_le_posB {i i' : ℕ} (h : i ≤ i') (h' : i' ≤ D.N) : D.posB i ≤ D.posB i' := by
  rcases h.lt_or_eq with h | rfl
  exacts [(D.posB_lt_posB h h').le, le_rfl]

/-- Positions on the B-strand are nonnegative. -/
theorem posB_nonneg {i : ℕ} (h : i ≤ D.N) : 0 ≤ D.posB i :=
  D.posB_zero ▸ D.posB_le_posB (Nat.zero_le i) h

/-- The A-strand starts at `z₀ = c_N`, at position `0`. -/
theorem posA_self : D.posA D.N = 0 := by
  simp [posA]

/-- Positions go down along the walk on the A-strand. -/
theorem posA_lt_posA {i i' : ℕ} (h : i < i') (h' : i' ≤ D.N) : D.posA i' < D.posA i := by
  rw [posA, posA, ← sum_Ico_consecutive _ h.le h', lt_add_iff_pos_left]
  refine sum_pos (fun i'' hi'' ↦ ?_) (nonempty_Ico.mpr h)
  rw [mem_Ico] at hi''
  exact D.len_pos _ (by omega)

/-- Positions go down along the walk on the A-strand. -/
theorem posA_le_posA {i i' : ℕ} (h : i ≤ i') (h' : i' ≤ D.N) : D.posA i' ≤ D.posA i := by
  rcases h.lt_or_eq with h | rfl
  exacts [(D.posA_lt_posA h h').le, le_rfl]

/-- Positions on the A-strand are nonnegative. -/
theorem posA_nonneg {i : ℕ} (h : i ≤ D.N) : 0 ≤ D.posA i :=
  D.posA_self ▸ D.posA_le_posA h le_rfl

/-- The A-strand grows by `len i` along the edge `i`, read backwards. -/
theorem posA_eq_add {i : ℕ} (h : i < D.N) : D.posA i = D.len i + D.posA (i + 1) := by
  rw [posA, posA, sum_eq_sum_Ico_succ_bot h]

/-- The length of the cycle, split at the dominant edge. -/
theorem sum_len : ∑ i ∈ range D.N, D.len i =
    ∑ i ∈ range D.j, D.len i + D.len D.j + D.posA (D.j + 1) := by
  rw [← sum_range_add_sum_Ico _ D.j_lt.le, sum_eq_sum_Ico_succ_bot D.j_lt, posA]
  ring

/-- The B-strand is at most twice the arc before the dominant edge. -/
theorem posB_j_le : D.posB D.j ≤ 2 * ∑ i ∈ range D.j, D.len i := by
  rw [posB, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [mem_range] at hi
  exact mul_le_mul_of_nonneg_right (D.slope_le_two i) (D.len_pos i (by have := D.j_lt; omega)).le

/-- The B-strand ends strictly before the second fold. -/
theorem posB_j_lt_fold : D.posB D.j < D.fold := by
  have h₁ := D.dominant
  have h₂ := D.posB_j_le
  have h₃ := D.posA_nonneg (show D.j + 1 ≤ D.N from D.j_lt)
  have h₄ := D.sum_len
  rw [fold]
  linarith

/-- The A-strand ends strictly before the second fold. -/
theorem posA_j_lt_fold : D.posA (D.j + 1) < D.fold := by
  have h₁ := D.dominant
  have h₂ := D.posB_nonneg D.j_lt.le
  have h₃ : 0 ≤ ∑ i ∈ range D.j, D.len i :=
    sum_nonneg fun i hi ↦ (D.len_pos i (by rw [mem_range] at hi; have := D.j_lt; omega)).le
  have h₄ := D.sum_len
  have h₅ := D.posA_nonneg (show D.j + 1 ≤ D.N from D.j_lt)
  rw [fold]
  linarith

/-- Up to `j` the position is on the B-strand. -/
theorem pos_of_le {i : ℕ} (h : i ≤ D.j) : D.pos i = D.posB i := by
  simp [pos, h]

/-- After `j` the position is on the A-strand. -/
theorem pos_of_lt {i : ℕ} (h : D.j < i) : D.pos i = D.posA i := by
  simp [pos, show ¬ i ≤ D.j by omega]

/-- `z₀ = c_0` is at position `0`. -/
theorem pos_zero : D.pos 0 = 0 := by
  rw [D.pos_of_le (Nat.zero_le _), posB_zero]

/-- `z₀ = c_N` is at position `0`. -/
theorem pos_self : D.pos D.N = 0 := by
  rw [D.pos_of_lt D.j_lt, posA_self]

/-- Positions are nonnegative. -/
theorem pos_nonneg {i : ℕ} (h : i ≤ D.N) : 0 ≤ D.pos i := by
  unfold pos
  split_ifs
  exacts [D.posB_nonneg h, D.posA_nonneg h]

/-- Every vertex of the cycle is strictly before the second fold. -/
theorem pos_lt_fold {i : ℕ} (h : i ≤ D.N) : D.pos i < D.fold := by
  by_cases hi : i ≤ D.j
  · rw [D.pos_of_le hi]
    exact (D.posB_le_posB hi D.j_lt.le).trans_lt D.posB_j_lt_fold
  · rw [D.pos_of_lt (by omega)]
    exact (D.posA_le_posA (by omega) h).trans_lt D.posA_j_lt_fold

/-- The second fold is at a positive position. -/
theorem fold_pos : 0 < D.fold :=
  D.pos_zero ▸ D.pos_lt_fold (Nat.zero_le _)

/-! #### The target path -/

/-- The positions of the vertices of the cycle are positions. -/
theorem pos_mem_positions {i : ℕ} (h : i ≤ D.N) : D.pos i ∈ D.positions :=
  mem_union_left _ (mem_image_of_mem _ (mem_range.mpr (by omega)))

/-- The second fold is a position. -/
theorem fold_mem_positions : D.fold ∈ D.positions :=
  mem_union_right _ (mem_singleton_self _)

/-- Positions are nonnegative. -/
theorem nonneg_of_mem_positions {x : ℝ} (hx : x ∈ D.positions) : 0 ≤ x := by
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact D.pos_nonneg (by rw [mem_range] at hi; omega)
  · rw [mem_singleton.mp hx]
    exact D.fold_pos.le

/-- The second fold is the last position. -/
theorem le_fold_of_mem_positions {x : ℝ} (hx : x ∈ D.positions) : x ≤ D.fold := by
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (D.pos_lt_fold (by rw [mem_range] at hi; omega)).le
  · exact (mem_singleton.mp hx).le

/-- The vertex `t` of the target path is at a position. -/
theorem posVal_mem (t : Fin (D.numEdges + 1)) : D.posVal t ∈ D.positions :=
  (D.posIso t).prop

/-- The positions of the target vertices increase. -/
theorem posVal_strictMono : StrictMono D.posVal :=
  fun _ _ h ↦ D.posIso.strictMono h

/-- The target vertex at a position `x` is at `x`. -/
theorem posVal_idx {x : ℝ} (hx : x ∈ D.positions) : D.posVal (D.idx x) = x := by
  simp [posVal, idx, hx]

/-- The target vertex at a position is strictly monotone in it. -/
theorem idx_lt_idx {x y : ℝ} (hx : x ∈ D.positions) (hy : y ∈ D.positions) (h : x < y) :
    D.idx x < D.idx y := by
  rw [← D.posVal_strictMono.lt_iff_lt, D.posVal_idx hx, D.posVal_idx hy]
  exact h

/-- The target vertex at a position is monotone in it. -/
theorem idx_le_idx {x y : ℝ} (hx : x ∈ D.positions) (hy : y ∈ D.positions) (h : x ≤ y) :
    D.idx x ≤ D.idx y := by
  rw [← D.posVal_strictMono.le_iff_le, D.posVal_idx hx, D.posVal_idx hy]
  exact h

/-- The first fold `0` is the target vertex `0`. -/
theorem idx_zero : D.idx 0 = 0 := by
  have h0 : (0 : ℝ) ∈ D.positions := D.pos_zero ▸ D.pos_mem_positions (Nat.zero_le _)
  by_contra h
  have := D.posVal_strictMono (Fin.pos_iff_ne_zero.mpr h)
  rw [D.posVal_idx h0] at this
  exact (D.nonneg_of_mem_positions (D.posVal_mem 0)).not_gt this

/-- The second fold is the last target vertex. -/
theorem idx_fold : D.idx D.fold = Fin.last D.numEdges := by
  by_contra h
  have := D.posVal_strictMono (Fin.lt_last_iff_ne_last.mpr h)
  rw [D.posVal_idx D.fold_mem_positions] at this
  exact (D.le_fold_of_mem_positions (D.posVal_mem _)).not_gt this

/-- The target path has an edge. -/
theorem numEdges_pos : 0 < D.numEdges := by
  have h := D.idx_lt_idx (D.pos_zero ▸ D.pos_mem_positions (Nat.zero_le _))
    D.fold_mem_positions D.fold_pos
  rw [idx_zero, idx_fold, Fin.lt_def] at h
  simpa using h

/-- `z₀ = c_0` lies over the target vertex `0`. -/
theorem vIdx_zero : D.vIdx 0 = 0 := by
  rw [vIdx, pos_zero, idx_zero]

/-- `z₀ = c_N` lies over the target vertex `0`. -/
theorem vIdx_self : D.vIdx D.N = 0 := by
  rw [vIdx, pos_self, idx_zero]

/-- Every vertex of the cycle lies strictly before the second fold. -/
theorem vIdx_lt_numEdges {i : ℕ} (h : i ≤ D.N) : (D.vIdx i).val < D.numEdges := by
  have := D.idx_lt_idx (D.pos_mem_positions h) D.fold_mem_positions (D.pos_lt_fold h)
  rw [idx_fold, Fin.lt_def, Fin.val_last] at this
  exact this

/-- Along the B-strand the vertices of the cycle go up. -/
theorem vIdx_lt_vIdx_of_le {i i' : ℕ} (h : i < i') (h' : i' ≤ D.j) : D.vIdx i < D.vIdx i' := by
  refine D.idx_lt_idx (D.pos_mem_positions (by have := D.j_lt; omega))
    (D.pos_mem_positions (by have := D.j_lt; omega)) ?_
  rw [D.pos_of_le (by omega), D.pos_of_le h']
  exact D.posB_lt_posB h (by have := D.j_lt; omega)

/-- Along the A-strand the vertices of the cycle go down. -/
theorem vIdx_lt_vIdx_of_lt {i i' : ℕ} (hj : D.j < i) (h : i < i') (h' : i' ≤ D.N) :
    D.vIdx i' < D.vIdx i := by
  refine D.idx_lt_idx (D.pos_mem_positions h') (D.pos_mem_positions (by omega)) ?_
  rw [D.pos_of_lt (by omega), D.pos_of_lt hj]
  exact D.posA_lt_posA h h'

/-- Along the B-strand the vertices of the cycle go up (weakly). -/
theorem vIdx_le_vIdx_of_le {i i' : ℕ} (h : i ≤ i') (h' : i' ≤ D.j) : D.vIdx i ≤ D.vIdx i' := by
  rcases h.lt_or_eq with h | rfl
  exacts [(D.vIdx_lt_vIdx_of_le h h').le, le_rfl]

/-- On the B-strand the order of target vertices is that of the walk. -/
theorem lt_of_vIdx_lt {i i' : ℕ} (h : D.vIdx i < D.vIdx i') (hi : i ≤ D.j) : i < i' := by
  by_contra h'
  exact (D.vIdx_le_vIdx_of_le (not_lt.mp h') hi).not_gt h

/-- The vertices of the cycle off `z₀` lie strictly after the first fold. -/
theorem vIdx_pos {i : ℕ} (h₀ : 0 < i) (h : i < D.N) : 0 < (D.vIdx i).val := by
  by_cases hi : i ≤ D.j
  · have := D.vIdx_lt_vIdx_of_le h₀ hi
    rwa [vIdx_zero] at this
  · have := D.vIdx_lt_vIdx_of_lt (by omega) h le_rfl
    rwa [vIdx_self] at this

/-! #### The pairs below the target path -/

/-- The first mark of a pair lies after the first fold. -/
theorem P_pos (t : Fin D.k) : 0 < D.P t :=
  D.vIdx_pos (D.ps_pos t) (by have := D.qs_le t; have := D.ps_lt_qs t; have := D.j_lt; omega)

/-- The marks of a pair lie over distinct vertices, in order. -/
theorem P_lt_Q (t : Fin D.k) : D.P t < D.Q t :=
  D.vIdx_lt_vIdx_of_le (D.ps_lt_qs t) (D.qs_le t)

/-- The second mark of a pair lies before the second fold. -/
theorem Q_lt (t : Fin D.k) : D.Q t < D.numEdges :=
  D.vIdx_lt_numEdges (by have := D.qs_le t; have := D.j_lt; omega)

/-- Pairs lie over disjoint intervals, in order. -/
theorem Q_lt_P {t t' : Fin D.k} (h : t < t') : D.Q t < D.P t' :=
  D.vIdx_lt_vIdx_of_le (D.qs_lt_ps t t' h)
    (by have := D.qs_le t'; have := D.ps_lt_qs t'; omega)

/-! #### The cycle map -/

/-- The gluing datum of the cycle map over the target path, `pairDatum` with the pairs below the
marks. -/
noncomputable def datum : GluingDatum (ofEnds (pathEnds D.numEdges)) (D.k + 2) :=
  pairDatum D.P D.Q (fun t ↦ (D.P_lt_Q t).le) (fun t ↦ (D.Q_lt t).le)

/-- The length of the edge `t` of the target path: the difference of consecutive positions. -/
noncomputable def targetLength (t : Fin D.numEdges) : ℝ :=
  D.posVal t.succ - D.posVal t.castSucc

/-- Target lengths are positive. -/
theorem targetLength_pos (t : Fin D.numEdges) : 0 < D.targetLength t :=
  sub_pos.mpr (D.posVal_strictMono Fin.castSucc_lt_succ)

/-- The cycle map, the DT-morphism `φ_M` of the datum (DV19, Lemma 38) with the target lengths
`targetLength`, a tropical morphism (DV19, Def. 16). -/
noncomputable def morphism : TropicalMorphism D.datum.graph (ofEnds (pathEnds D.numEdges)) :=
  { D.datum.toDTMorphism with
    targetLength := D.targetLength
    targetLength_pos := fun t _ ↦ D.targetLength_pos t }

/-- The cycle map has degree `k + 2`. -/
theorem hasDegree_morphism : D.morphism.HasDegree (D.k + 2) :=
  D.datum.hasDegree_toDTMorphism

/-- The vertex of the source below the support index `i`: on the B-strand (sheet `1`) for
`i ≤ j`, on the A-strand (sheet `0`) after. -/
noncomputable def vertex (i : ℕ) : V(D.datum.graph) :=
  pathVertex _ (D.vIdx i) (if i ≤ D.j then 1 else 0)

/-- At the base mark `z₀` (the first fold) the cycle map has index `2` and `r ≥ 1`. -/
theorem vertex_zero_spec :
    D.morphism.vertexIndex (D.vertex 0) = 2 ∧ 1 ≤ D.morphism.r (D.vertex 0) := by
  simp only [vertex, Nat.zero_le, ↓reduceIte, vIdx_zero]
  exact vertexIndex_pairDatum_zero D.P_pos _ _ D.numEdges_pos

/-- At the first mark of each pair the cycle map has index `2` and `r ≥ 1`. -/
theorem vertex_ps_spec (t : Fin D.k) :
    D.morphism.vertexIndex (D.vertex (D.ps t)) = 2 ∧ 1 ≤ D.morphism.r (D.vertex (D.ps t)) := by
  simp only [vertex, (D.ps_lt_qs t).le.trans (D.qs_le t), ↓reduceIte]
  exact vertexIndex_pairDatum_left D.P_pos D.P_lt_Q D.Q_lt (fun _ _ h ↦ D.Q_lt_P h) _ _ t

/-- At the second mark of each pair the cycle map has index `2` and `r ≥ 1`. -/
theorem vertex_qs_spec (t : Fin D.k) :
    D.morphism.vertexIndex (D.vertex (D.qs t)) = 2 ∧ 1 ≤ D.morphism.r (D.vertex (D.qs t)) := by
  simp only [vertex, D.qs_le t, ↓reduceIte]
  exact vertexIndex_pairDatum_right D.P_pos D.P_lt_Q D.Q_lt (fun _ _ h ↦ D.Q_lt_P h) _ _ t

/-! #### The source graph: classes -/

/-- The vertex labels of the source: classes `⟨v, ⟦i⟧⟩`. -/
abbrev Vert : Type := Σ v : V(ofEnds (pathEnds D.numEdges)), Quotient (D.datum.vertexRel v)

/-- The edge labels of the source: classes `⟨t, ⟦i⟧⟩`. -/
abbrev Edge : Type := Σ t : E(ofEnds (pathEnds D.numEdges)), Quotient (D.datum.edgeRel t)

/-- The block over the vertex `v` of the target path. -/
noncomputable abbrev vBlock (v : Fin (D.numEdges + 1)) : Finset (Fin (D.k + 2)) :=
  pairVertexBlock D.P D.Q D.numEdges v.val

/-- The block over the edge `t` of the target path. -/
noncomputable abbrev eBlock (t : Fin D.numEdges) : Finset (Fin (D.k + 2)) :=
  pairEdgeBlock D.P D.Q t.val

/-- Two vertex classes agree when they lie over the same vertex and are glued there. -/
theorem vert_eq_iff {v v' : Fin (D.numEdges + 1)} {i i' : Fin (D.k + 2)} :
    (pathVertex D.datum v i).val = (pathVertex D.datum v' i').val ↔
      v = v' ∧ ((i ∈ D.vBlock v ∧ i' ∈ D.vBlock v) ∨ i = i') := by
  constructor
  · intro h
    obtain rfl : v = v' := congrArg (fun x : D.Vert ↦ x.1.val) h
    refine ⟨rfl, blockSetoid_iff.mp (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h).2))⟩
  · rintro ⟨rfl, h⟩
    exact congrArg (fun a ↦ (⟨_, a⟩ : D.Vert)) (Quotient.sound (blockSetoid_iff.mpr h))

/-- Two edge classes agree when they lie over the same edge and are glued there. -/
theorem edge_eq_iff {t t' : Fin D.numEdges} {i i' : Fin (D.k + 2)} :
    (pathEdge D.datum t i).val = (pathEdge D.datum t' i').val ↔
      t = t' ∧ ((i ∈ D.eBlock t ∧ i' ∈ D.eBlock t) ∨ i = i') := by
  constructor
  · intro h
    obtain rfl : t = t' := congrArg (fun x : D.Edge ↦ x.1.val) h
    refine ⟨rfl, blockSetoid_iff.mp (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h).2))⟩
  · rintro ⟨rfl, h⟩
    exact congrArg (fun a ↦ (⟨_, a⟩ : D.Edge)) (Quotient.sound (blockSetoid_iff.mpr h))

/-- The B-strand is in every block over a vertex. -/
theorem one_mem_vBlock (v : Fin (D.numEdges + 1)) : (1 : Fin (D.k + 2)) ∈ D.vBlock v :=
  one_mem_pairVertexBlock _

/-- The B-strand is in every block over an edge. -/
theorem one_mem_eBlock (t : Fin D.numEdges) : (1 : Fin (D.k + 2)) ∈ D.eBlock t :=
  mem_pairEdgeBlock.mpr (.inl (Fin.val_one _))

/-- The A-strand is glued to the B-strand exactly at the two folds. -/
theorem zero_mem_vBlock_iff {v : Fin (D.numEdges + 1)} :
    (0 : Fin (D.k + 2)) ∈ D.vBlock v ↔ v.val = 0 ∨ v.val = D.numEdges := by
  rw [vBlock, mem_pairVertexBlock]
  simp

/-- The A-strand is glued over no edge. -/
theorem zero_notMem_eBlock (t : Fin D.numEdges) : (0 : Fin (D.k + 2)) ∉ D.eBlock t :=
  zero_notMem_pairEdgeBlock _

/-- The sheet of the pair `t` is glued to the B-strand over `[P t, Q t]`. -/
theorem addNat_mem_vBlock_iff {t : Fin D.k} {v : Fin (D.numEdges + 1)} :
    t.addNat 2 ∈ D.vBlock v ↔ D.P t ≤ v.val ∧ v.val ≤ D.Q t := by
  rw [vBlock, mem_pairVertexBlock]
  simp only [Fin.val_addNat, OfNat.ofNat_ne_zero, false_and, false_or,
    Nat.add_eq_zero_iff, and_false, Nat.add_right_cancel_iff, Fin.val_inj, exists_eq_left']
  omega

/-- The sheet of the pair `t` is glued to the B-strand over the edges of `[P t, Q t]`. -/
theorem addNat_mem_eBlock_iff {t : Fin D.k} {t' : Fin D.numEdges} :
    t.addNat 2 ∈ D.eBlock t' ↔ D.P t ≤ t'.val ∧ t'.val < D.Q t := by
  rw [eBlock, mem_pairEdgeBlock]
  simp only [Fin.val_addNat, Nat.add_right_cancel_iff, Fin.val_inj, exists_eq_left']
  omega

/-! #### The source graph: the cycle -/

/-- The vertex number `m` of the cycle in the source, read from `z₀` up the B-strand (`m ≤ n`, over
the target vertex `m`) and back down the A-strand (`n ≤ m ≤ 2n`, over the target vertex `2n - m`).
-/
noncomputable def cycV (m : ℕ) : D.Vert :=
  if h : m ≤ D.numEdges then (pathVertex D.datum ⟨m, by omega⟩ 1).val
  else (pathVertex D.datum ⟨2 * D.numEdges - m, by omega⟩ 0).val

/-- The edge number `m` of the cycle in the source, from `cycV m` to `cycV (m + 1)`. -/
noncomputable def cycE (m : ℕ) : D.Edge :=
  if h : m < D.numEdges then (pathEdge D.datum ⟨m, h⟩ 1).val
  else (pathEdge D.datum ⟨2 * D.numEdges - 1 - m, by have := D.numEdges_pos; omega⟩ 0).val

/-- On the B-strand. -/
theorem cycV_of_le {m : ℕ} (h : m ≤ D.numEdges) :
    D.cycV m = (pathVertex D.datum ⟨m, by omega⟩ 1).val := by
  simp only [cycV, h, ↓reduceDIte]

/-- On the A-strand. -/
theorem cycV_of_lt {m : ℕ} (h : D.numEdges < m) :
    D.cycV m = (pathVertex D.datum ⟨2 * D.numEdges - m, by omega⟩ 0).val := by
  simp only [cycV, show ¬ m ≤ D.numEdges by omega, ↓reduceDIte]

/-- At the second fold the two strands meet. -/
theorem cycV_numEdges :
    D.cycV D.numEdges = (pathVertex D.datum ⟨D.numEdges, by omega⟩ 0).val := by
  rw [cycV_of_le _ le_rfl, vert_eq_iff]
  exact ⟨rfl, .inl ⟨D.one_mem_vBlock _, D.zero_mem_vBlock_iff.mpr (.inr rfl)⟩⟩

/-- Around the cycle back at the first fold. -/
theorem cycV_two_mul : D.cycV (2 * D.numEdges) = D.cycV 0 := by
  have := D.numEdges_pos
  rw [cycV_of_lt _ (by omega), cycV_of_le _ (Nat.zero_le _), vert_eq_iff]
  refine ⟨Fin.ext (by simp), .inl ⟨D.zero_mem_vBlock_iff.mpr (.inl (by simp)), D.one_mem_vBlock _⟩⟩

/-- On the B-strand. -/
theorem cycE_of_lt {m : ℕ} (h : m < D.numEdges) : D.cycE m = (pathEdge D.datum ⟨m, h⟩ 1).val := by
  simp only [cycE, h, ↓reduceDIte]

/-- On the A-strand. -/
theorem cycE_of_le {m : ℕ} (h : D.numEdges ≤ m) :
    D.cycE m = (pathEdge D.datum ⟨2 * D.numEdges - 1 - m,
      by have := D.numEdges_pos; omega⟩ 0).val := by
  simp only [cycE, show ¬ m < D.numEdges by omega, ↓reduceDIte]

/-- The edge `cycE m` joins `cycV m` and `cycV (m + 1)`. -/
theorem cycE_isLink {m : ℕ} (h : m < 2 * D.numEdges) :
    D.datum.graph.IsLink (D.cycE m) (D.cycV m) (D.cycV (m + 1)) := by
  by_cases hm : m < D.numEdges
  · rw [D.cycE_of_lt hm, D.cycV_of_le hm.le, D.cycV_of_le hm]
    exact pathEdge_isLink _ ⟨m, hm⟩ 1
  · have hl := pathEdge_isLink D.datum ⟨2 * D.numEdges - 1 - m,
      by have := D.numEdges_pos; omega⟩ 0
    rw [D.cycE_of_le (by omega), D.cycV_of_lt (show D.numEdges < m + 1 by omega)]
    have h₁ : (Fin.castSucc ⟨2 * D.numEdges - 1 - m, by have := D.numEdges_pos; omega⟩ :
        Fin (D.numEdges + 1)) = ⟨2 * D.numEdges - (m + 1), by omega⟩ := Fin.ext (by simp; omega)
    have h₂ : (Fin.succ ⟨2 * D.numEdges - 1 - m, by have := D.numEdges_pos; omega⟩ :
        Fin (D.numEdges + 1)) = ⟨2 * D.numEdges - m, by omega⟩ := Fin.ext (by simp; omega)
    rw [h₁, h₂] at hl
    have hcm : D.cycV m = (pathVertex D.datum ⟨2 * D.numEdges - m, by omega⟩ 0).val := by
      rcases (not_lt.mp hm).lt_or_eq with hm' | rfl
      · exact D.cycV_of_lt hm'
      · rw [cycV_numEdges]
        exact congrArg (fun v ↦ (pathVertex D.datum v 0).val) (Fin.ext (by simp; omega))
    rw [hcm]
    exact hl.symm

/-- The vertices of the cycle in the source are distinct. -/
theorem cycV_injOn : Set.InjOn D.cycV (Set.Iio (2 * D.numEdges)) := by
  intro m hm m' hm' h
  simp only [Set.mem_Iio] at hm hm'
  by_cases h₁ : m ≤ D.numEdges <;> by_cases h₂ : m' ≤ D.numEdges
  · rw [D.cycV_of_le h₁, D.cycV_of_le h₂, vert_eq_iff] at h
    exact congrArg Fin.val h.1
  · rw [D.cycV_of_le h₁, D.cycV_of_lt (by omega), vert_eq_iff] at h
    obtain ⟨h, h' | h'⟩ := h
    · have h₃ : m = 0 ∨ m = D.numEdges := by simpa using D.zero_mem_vBlock_iff.mp h'.2
      have h₄ : m = 2 * D.numEdges - m' := by simpa using congrArg Fin.val h
      omega
    · exact absurd (congrArg Fin.val h') (by simp)
  · rw [D.cycV_of_lt (by omega), D.cycV_of_le h₂, vert_eq_iff] at h
    obtain ⟨h, h' | h'⟩ := h
    · have h₃ : 2 * D.numEdges - m = 0 ∨ 2 * D.numEdges - m = D.numEdges := by
        simpa using D.zero_mem_vBlock_iff.mp h'.1
      have h₄ : 2 * D.numEdges - m = m' := by simpa using congrArg Fin.val h
      omega
    · exact absurd (congrArg Fin.val h') (by simp)
  · rw [D.cycV_of_lt (by omega), D.cycV_of_lt (by omega), vert_eq_iff] at h
    have := congrArg Fin.val h.1
    simp only at this
    omega

/-- The edges of the cycle in the source are distinct. -/
theorem cycE_injOn : Set.InjOn D.cycE (Set.Iio (2 * D.numEdges)) := by
  intro m hm m' hm' h
  simp only [Set.mem_Iio] at hm hm'
  by_cases h₁ : m < D.numEdges <;> by_cases h₂ : m' < D.numEdges
  · rw [D.cycE_of_lt h₁, D.cycE_of_lt h₂, edge_eq_iff] at h
    exact congrArg Fin.val h.1
  · rw [D.cycE_of_lt h₁, D.cycE_of_le (by omega), edge_eq_iff] at h
    obtain ⟨-, h' | h'⟩ := h
    · exact absurd h'.2 (D.zero_notMem_eBlock _)
    · exact absurd (congrArg Fin.val h') (by simp)
  · rw [D.cycE_of_le (by omega), D.cycE_of_lt h₂, edge_eq_iff] at h
    obtain ⟨-, h' | h'⟩ := h
    · exact absurd h'.1 (D.zero_notMem_eBlock _)
    · exact absurd (congrArg Fin.val h') (by simp)
  · rw [D.cycE_of_le (by omega), D.cycE_of_le (by omega), edge_eq_iff] at h
    have := congrArg Fin.val h.1
    simp only at this
    omega

/-- The coordinate of the support index `i` on the cycle of the source: `vIdx i` up the
B-strand for `i ≤ j`, `2n - vIdx i` down the A-strand after. -/
noncomputable def cycIdx (i : ℕ) : ℕ :=
  if i ≤ D.j then (D.vIdx i).val else 2 * D.numEdges - (D.vIdx i).val

/-- `z₀ = c_0` is at the coordinate `0`. -/
theorem cycIdx_zero : D.cycIdx 0 = 0 := by
  simp [cycIdx, vIdx_zero]

/-- `z₀ = c_N` is at the coordinate `2n`. -/
theorem cycIdx_self : D.cycIdx D.N = 2 * D.numEdges := by
  simp [cycIdx, show ¬ D.N ≤ D.j by have := D.j_lt; omega, vIdx_self]

/-- The coordinates of the vertices of the cycle go up along the walk. -/
theorem cycIdx_lt_cycIdx {i : ℕ} (h : i < D.N) : D.cycIdx i < D.cycIdx (i + 1) := by
  have := D.vIdx_lt_numEdges (show i + 1 ≤ D.N by omega)
  rcases lt_trichotomy i D.j with hi | rfl | hi
  · simp only [cycIdx, hi.le, show i + 1 ≤ D.j by omega, ↓reduceIte]
    exact D.vIdx_lt_vIdx_of_le (Nat.lt_succ_self i) (by omega)
  · have := D.vIdx_lt_numEdges h.le
    simp only [cycIdx, le_rfl, show ¬ D.j + 1 ≤ D.j by omega, ↓reduceIte]
    omega
  · have h' := D.vIdx_lt_vIdx_of_lt hi (show i < i + 1 by omega) (by omega)
    rw [Fin.lt_def] at h'
    simp only [cycIdx, show ¬ i ≤ D.j by omega, show ¬ i + 1 ≤ D.j by omega, ↓reduceIte]
    omega

/-- The coordinates of the vertices of the walk increase. -/
theorem cycIdx_strictMonoOn : StrictMonoOn D.cycIdx (Set.Iic D.N) := by
  intro i _ i' hi' h
  rw [Set.mem_Iic] at hi'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  clear h
  induction d with
  | zero => exact D.cycIdx_lt_cycIdx (by omega)
  | succ d ih => exact (ih (by omega)).trans (D.cycIdx_lt_cycIdx (by omega))

/-- The coordinates of the vertices `c_i`, `i < N`, are below `2n`. -/
theorem cycIdx_lt {i : ℕ} (h : i < D.N) : D.cycIdx i < 2 * D.numEdges :=
  D.cycIdx_self ▸ D.cycIdx_strictMonoOn (Set.mem_Iic.mpr h.le) (Set.mem_Iic.mpr le_rfl) h

/-- The vertex of the cycle at the coordinate of the support index `i` is the vertex of the
source below `i`. -/
theorem cycV_cycIdx {i : ℕ} (h : i ≤ D.N) : D.cycV (D.cycIdx i) = (D.vertex i).val := by
  have := D.vIdx_lt_numEdges h
  by_cases hi : i ≤ D.j
  · simp only [cycIdx, vertex, hi, ↓reduceIte]
    exact D.cycV_of_le this.le
  · simp only [cycIdx, vertex, hi, ↓reduceIte]
    rw [D.cycV_of_lt (by omega)]
    exact congrArg (fun v ↦ (pathVertex D.datum v 0).val) (Fin.ext (by simp; omega))

/-- Every coordinate on the cycle lies on the arc between two consecutive vertices of the walk. -/
theorem exists_cycIdx_le {m : ℕ} (hm : m < 2 * D.numEdges) :
    ∃ i < D.N, D.cycIdx i ≤ m ∧ m < D.cycIdx (i + 1) := by
  classical
  have hex : ∃ i, i ≤ D.N ∧ m < D.cycIdx i := ⟨D.N, le_rfl, D.cycIdx_self ▸ hm⟩
  let i₁ := Nat.find hex
  have hi₁ : i₁ ≤ D.N ∧ m < D.cycIdx i₁ := Nat.find_spec hex
  have hpos : 0 < i₁ := by
    by_contra h0
    have : i₁ = 0 := by omega
    have := hi₁.2
    rw [‹i₁ = 0›, cycIdx_zero] at this
    omega
  refine ⟨i₁ - 1, by omega, ?_, by rw [Nat.sub_add_cancel hpos]; exact hi₁.2⟩
  have := Nat.find_min hex (show i₁ - 1 < i₁ by omega)
  push Not at this
  exact this (by omega)

/-! #### The source graph: the pendant arcs of the pairs -/

/-- A vertex class off its block is determined by its vertex and its sheet. -/
theorem vert_eq_of_notMem {v v' : Fin (D.numEdges + 1)} {i i' : Fin (D.k + 2)}
    (hi : i ∉ D.vBlock v) (h : (pathVertex D.datum v i).val = (pathVertex D.datum v' i').val) :
    v = v' ∧ i = i' := by
  obtain ⟨rfl, h | h⟩ := D.vert_eq_iff.mp h
  exacts [absurd h.1 hi, ⟨rfl, h⟩]

/-- An edge class off its block is determined by its edge and its sheet. -/
theorem edge_eq_of_notMem {t t' : Fin D.numEdges} {i i' : Fin (D.k + 2)}
    (hi : i ∉ D.eBlock t) (h : (pathEdge D.datum t i).val = (pathEdge D.datum t' i').val) :
    t = t' ∧ i = i' := by
  obtain ⟨rfl, h | h⟩ := D.edge_eq_iff.mp h
  exacts [absurd h.1 hi, ⟨rfl, h⟩]

/-- The number of edges of the pendant arc `q = (t, b)` of the sheet of the pair `t`: below
`P t` (`b = false`, `P t` edges) or above `Q t` (`b = true`, `n - Q t` edges). -/
noncomputable def pendLen (q : Fin D.k × Bool) : ℕ :=
  if q.2 then D.numEdges - D.Q q.1 else D.P q.1

/-- Where the pendant arc `q` meets the cycle: the coordinate `P t` or `Q t` (on the
B-strand). -/
noncomputable def pendBase (q : Fin D.k × Bool) : ℕ :=
  if q.2 then D.Q q.1 else D.P q.1

/-- The first mark of a pair lies over a vertex of the target path. -/
theorem P_le (t : Fin D.k) : D.P t ≤ D.numEdges :=
  ((D.P_lt_Q t).trans (D.Q_lt t)).le

/-- The vertex number `a` of the pendant arc `q = (t, b)`, on the sheet `t + 2`, over the target
vertex `P t - a` or `Q t + a`. -/
noncomputable def pendV (q : Fin D.k × Bool) (a : ℕ) : D.Vert :=
  if q.2 then (pathVertex D.datum ⟨min (D.Q q.1 + a) D.numEdges, by omega⟩ (q.1.addNat 2)).val
  else (pathVertex D.datum ⟨D.P q.1 - a, by have := D.P_le q.1; omega⟩ (q.1.addNat 2)).val

/-- The edge number `a` of the pendant arc `q`, from `pendV q a` to `pendV q (a + 1)`. -/
noncomputable def pendE (q : Fin D.k × Bool) (a : ℕ) : D.Edge :=
  if q.2 then (pathEdge D.datum ⟨min (D.Q q.1 + a) (D.numEdges - 1),
    by have := D.numEdges_pos; omega⟩ (q.1.addNat 2)).val
  else (pathEdge D.datum ⟨D.P q.1 - 1 - a, by have := D.P_lt_Q q.1; have := D.Q_lt q.1; omega⟩
    (q.1.addNat 2)).val

/-- The arc below `P t`. -/
theorem pendV_false (t : Fin D.k) (a : ℕ) :
    D.pendV (t, false) a =
      (pathVertex D.datum ⟨D.P t - a, by have := D.P_le t; omega⟩ (t.addNat 2)).val := rfl

/-- The arc above `Q t`. -/
theorem pendV_true (t : Fin D.k) {a : ℕ} (ha : a ≤ D.numEdges - D.Q t) :
    D.pendV (t, true) a =
      (pathVertex D.datum ⟨D.Q t + a, by have := D.Q_lt t; omega⟩ (t.addNat 2)).val := by
  have := D.Q_lt t
  simp only [pendV, ↓reduceIte]
  exact congrArg (fun v ↦ (pathVertex D.datum v _).val) (Fin.ext (by simp; omega))

/-- The arc below `P t`. -/
theorem pendE_false (t : Fin D.k) (a : ℕ) :
    D.pendE (t, false) a = (pathEdge D.datum ⟨D.P t - 1 - a,
      by have := D.P_lt_Q t; have := D.Q_lt t; omega⟩ (t.addNat 2)).val := rfl

/-- The arc above `Q t`. -/
theorem pendE_true (t : Fin D.k) {a : ℕ} (ha : a < D.numEdges - D.Q t) :
    D.pendE (t, true) a = (pathEdge D.datum ⟨D.Q t + a, by omega⟩ (t.addNat 2)).val := by
  simp only [pendE, ↓reduceIte]
  exact congrArg (fun v ↦ (pathEdge D.datum v _).val) (Fin.ext (by simp; omega))

/-- A pendant arc starts on the cycle. -/
theorem pendV_zero (q : Fin D.k × Bool) : D.pendV q 0 = D.cycV (D.pendBase q) := by
  obtain ⟨t, _ | _⟩ := q
  · simp only [pendBase, Bool.false_eq_true, ↓reduceIte]
    rw [pendV_false, D.cycV_of_le (D.P_le t), vert_eq_iff]
    refine ⟨Fin.ext (by simp), .inl ⟨D.addNat_mem_vBlock_iff.mpr ⟨by simp, ?_⟩,
      D.one_mem_vBlock _⟩⟩
    simp only [Nat.sub_zero]
    exact (D.P_lt_Q t).le
  · simp only [pendBase, ↓reduceIte]
    rw [D.pendV_true t (Nat.zero_le _), D.cycV_of_le (D.Q_lt t).le, vert_eq_iff]
    refine ⟨Fin.ext (by simp), .inl ⟨D.addNat_mem_vBlock_iff.mpr ⟨?_, by simp⟩,
      D.one_mem_vBlock _⟩⟩
    simp only [add_zero]
    exact (D.P_lt_Q t).le

/-- The edge `pendE q a` joins `pendV q a` and `pendV q (a + 1)`. -/
theorem pendE_isLink {q : Fin D.k × Bool} {a : ℕ} (ha : a < D.pendLen q) :
    D.datum.graph.IsLink (D.pendE q a) (D.pendV q a) (D.pendV q (a + 1)) := by
  obtain ⟨t, _ | _⟩ := q
  · simp only [pendLen, Bool.false_eq_true, ↓reduceIte] at ha
    have hl := pathEdge_isLink D.datum ⟨D.P t - 1 - a,
      by have := D.P_lt_Q t; have := D.Q_lt t; omega⟩ (t.addNat 2)
    have h₁ : (Fin.castSucc ⟨D.P t - 1 - a, by have := D.P_lt_Q t; have := D.Q_lt t; omega⟩ :
        Fin (D.numEdges + 1)) = ⟨D.P t - (a + 1), by have := D.P_le t; omega⟩ :=
      Fin.ext (by simp; omega)
    have h₂ : (Fin.succ ⟨D.P t - 1 - a, by have := D.P_lt_Q t; have := D.Q_lt t; omega⟩ :
        Fin (D.numEdges + 1)) = ⟨D.P t - a, by have := D.P_le t; omega⟩ :=
      Fin.ext (by simp; omega)
    rw [h₁, h₂] at hl
    rw [pendE_false, pendV_false, pendV_false]
    exact hl.symm
  · simp only [pendLen, ↓reduceIte] at ha
    rw [D.pendE_true t ha, D.pendV_true t ha.le, D.pendV_true t (by omega)]
    exact pathEdge_isLink D.datum ⟨D.Q t + a, by omega⟩ (t.addNat 2)

/-- The interior and far vertices of a pendant arc are off the blocks. -/
theorem pendV_eq {q : Fin D.k × Bool} {a : ℕ} (ha₁ : 1 ≤ a) (ha : a ≤ D.pendLen q) :
    ∃ v : Fin (D.numEdges + 1), D.pendV q a = (pathVertex D.datum v (q.1.addNat 2)).val ∧
      q.1.addNat 2 ∉ D.vBlock v ∧ v.val = if q.2 then D.Q q.1 + a else D.P q.1 - a := by
  obtain ⟨t, _ | _⟩ := q
  · simp only [pendLen, Bool.false_eq_true, ↓reduceIte] at ha ⊢
    refine ⟨_, D.pendV_false t a, fun h ↦ ?_, rfl⟩
    have := (D.addNat_mem_vBlock_iff.mp h).1
    simp only at this
    omega
  · simp only [pendLen, ↓reduceIte] at ha ⊢
    refine ⟨_, D.pendV_true t ha, fun h ↦ ?_, rfl⟩
    have := (D.addNat_mem_vBlock_iff.mp h).2
    simp only at this
    omega

/-- The edges of a pendant arc are off the blocks. -/
theorem pendE_eq {q : Fin D.k × Bool} {a : ℕ} (ha : a < D.pendLen q) :
    ∃ t' : Fin D.numEdges, D.pendE q a = (pathEdge D.datum t' (q.1.addNat 2)).val ∧
      q.1.addNat 2 ∉ D.eBlock t' ∧ t'.val = if q.2 then D.Q q.1 + a else D.P q.1 - 1 - a := by
  obtain ⟨t, _ | _⟩ := q
  · simp only [pendLen, Bool.false_eq_true, ↓reduceIte] at ha ⊢
    refine ⟨_, D.pendE_false t a, fun h ↦ ?_, rfl⟩
    have := (D.addNat_mem_eBlock_iff.mp h).1
    simp only at this
    omega
  · simp only [pendLen, ↓reduceIte] at ha ⊢
    refine ⟨_, D.pendE_true t ha, fun h ↦ ?_, rfl⟩
    have := (D.addNat_mem_eBlock_iff.mp h).2
    simp only at this
    omega

/-- The sheet of a pair is not the A-strand. -/
theorem addNat_ne_zero (t : Fin D.k) : t.addNat 2 ≠ (0 : Fin (D.k + 2)) :=
  fun h ↦ by simpa using congrArg Fin.val h

/-- The sheet of a pair is not the B-strand. -/
theorem addNat_ne_one (t : Fin D.k) : t.addNat 2 ≠ (1 : Fin (D.k + 2)) :=
  fun h ↦ by simpa using congrArg Fin.val h

/-- The vertex of the cycle at a coordinate is on the A- or the B-strand. -/
theorem exists_cycV_eq (m : ℕ) : ∃ (v : Fin (D.numEdges + 1)) (i : Fin (D.k + 2)),
    D.cycV m = (pathVertex D.datum v i).val ∧ (i = 0 ∨ i = 1) := by
  by_cases h : m ≤ D.numEdges
  · exact ⟨_, _, D.cycV_of_le h, .inr rfl⟩
  · exact ⟨_, _, D.cycV_of_lt (by omega), .inl rfl⟩

/-- The edge of the cycle at a coordinate is on the A- or the B-strand. -/
theorem exists_cycE_eq (m : ℕ) : ∃ (t : Fin D.numEdges) (i : Fin (D.k + 2)),
    D.cycE m = (pathEdge D.datum t i).val ∧ (i = 0 ∨ i = 1) := by
  by_cases h : m < D.numEdges
  · exact ⟨_, _, D.cycE_of_lt h, .inr rfl⟩
  · exact ⟨_, _, D.cycE_of_le (by omega), .inl rfl⟩

/-- The pendant arcs leave the cycle at their base. -/
theorem pendV_ne_cycV {q : Fin D.k × Bool} {a : ℕ} (ha₁ : 1 ≤ a) (ha : a ≤ D.pendLen q)
    (m : ℕ) : D.pendV q a ≠ D.cycV m := by
  obtain ⟨v, hv, hb, -⟩ := D.pendV_eq ha₁ ha
  obtain ⟨v', i, hv', hi⟩ := D.exists_cycV_eq m
  rw [hv, hv']
  intro h
  have := (D.vert_eq_of_notMem hb h).2
  rcases hi with rfl | rfl
  exacts [D.addNat_ne_zero _ this, D.addNat_ne_one _ this]

/-- The edges of the pendant arcs are not on the cycle. -/
theorem pendE_ne_cycE {q : Fin D.k × Bool} {a : ℕ} (ha : a < D.pendLen q) (m : ℕ) :
    D.pendE q a ≠ D.cycE m := by
  obtain ⟨t, ht, hb, -⟩ := D.pendE_eq ha
  obtain ⟨t', i, ht', hi⟩ := D.exists_cycE_eq m
  rw [ht, ht']
  intro h
  have := (D.edge_eq_of_notMem hb h).2
  rcases hi with rfl | rfl
  exacts [D.addNat_ne_zero _ this, D.addNat_ne_one _ this]

/-- The vertices of the pendant arcs off the cycle are distinct. -/
theorem pendV_inj {q q' : Fin D.k × Bool} {a a' : ℕ} (ha₁ : 1 ≤ a) (ha : a ≤ D.pendLen q)
    (ha₁' : 1 ≤ a') (ha' : a' ≤ D.pendLen q') (h : D.pendV q a = D.pendV q' a') :
    q = q' ∧ a = a' := by
  obtain ⟨v, hv, hb, hval⟩ := D.pendV_eq ha₁ ha
  obtain ⟨v', hv', -, hval'⟩ := D.pendV_eq ha₁' ha'
  rw [hv, hv'] at h
  obtain ⟨rfl, ht⟩ := D.vert_eq_of_notMem hb h
  obtain ⟨t, b⟩ := q
  obtain ⟨t', b'⟩ := q'
  obtain rfl : t = t' := Fin.ext (by simpa using congrArg Fin.val ht)
  have h₁ := D.P_lt_Q t
  cases b <;> cases b' <;> simp only [pendLen, Bool.false_eq_true, ↓reduceIte] at hval hval' ha ha'
  · exact ⟨rfl, by omega⟩
  · omega
  · omega
  · exact ⟨rfl, by omega⟩

/-- The edges of the pendant arcs are distinct. -/
theorem pendE_inj {q q' : Fin D.k × Bool} {a a' : ℕ} (ha : a < D.pendLen q)
    (ha' : a' < D.pendLen q') (h : D.pendE q a = D.pendE q' a') : q = q' ∧ a = a' := by
  obtain ⟨u, hu, hb, hval⟩ := D.pendE_eq ha
  obtain ⟨u', hu', -, hval'⟩ := D.pendE_eq ha'
  rw [hu, hu'] at h
  obtain ⟨rfl, ht⟩ := D.edge_eq_of_notMem hb h
  obtain ⟨t, b⟩ := q
  obtain ⟨t', b'⟩ := q'
  obtain rfl : t = t' := Fin.ext (by simpa using congrArg Fin.val ht)
  have h₁ := D.P_lt_Q t
  cases b <;> cases b' <;> simp only [pendLen, Bool.false_eq_true, ↓reduceIte] at hval hval' ha ha'
  · exact ⟨rfl, by omega⟩
  · omega
  · omega
  · exact ⟨rfl, by omega⟩

/-- Every vertex of the source is on the cycle or on a pendant arc. -/
theorem exists_vert (x : D.Vert) : (∃ m < 2 * D.numEdges, x = D.cycV m) ∨
    ∃ q a, 1 ≤ a ∧ a ≤ D.pendLen q ∧ x = D.pendV q a := by
  obtain ⟨⟨v, hv⟩, c⟩ := x
  obtain ⟨i, rfl⟩ := Quotient.exists_rep c
  change (∃ m < 2 * D.numEdges, (pathVertex D.datum v i).val = D.cycV m) ∨
    ∃ q a, 1 ≤ a ∧ a ≤ D.pendLen q ∧ (pathVertex D.datum v i).val = D.pendV q a
  have hn := D.numEdges_pos
  by_cases hi : i ∈ D.vBlock v
  · refine .inl ⟨v.val, by omega, ?_⟩
    rw [D.cycV_of_le (by omega), vert_eq_iff]
    exact ⟨rfl, .inl ⟨hi, D.one_mem_vBlock _⟩⟩
  · by_cases h0 : i = 0
    · subst h0
      have := D.zero_mem_vBlock_iff.not.mp hi
      refine .inl ⟨2 * D.numEdges - v.val, by omega, ?_⟩
      rw [D.cycV_of_lt (by omega)]
      exact congrArg (fun w ↦ (pathVertex D.datum w 0).val) (Fin.ext (by simp; omega))
    · have h1 : i ≠ 1 := fun h ↦ hi (h ▸ D.one_mem_vBlock v)
      have hi2 : 2 ≤ i.val := by
        have : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have : i.val ≠ 1 := fun h ↦ h1 (Fin.ext (by simpa using h))
        omega
      obtain ⟨t, rfl⟩ : ∃ t : Fin D.k, i = t.addNat 2 :=
        ⟨⟨i.val - 2, by omega⟩, Fin.ext (by simp; omega)⟩
      have := D.addNat_mem_vBlock_iff.not.mp hi
      right
      by_cases hv' : v.val < D.P t
      · refine ⟨(t, false), D.P t - v.val, by omega, by simp [pendLen], ?_⟩
        rw [pendV_false]
        exact congrArg (fun w ↦ (pathVertex D.datum w _).val) (Fin.ext (by simp; omega))
      · refine ⟨(t, true), v.val - D.Q t, by omega, by simp [pendLen]; omega, ?_⟩
        rw [D.pendV_true t (by omega)]
        exact congrArg (fun w ↦ (pathVertex D.datum w _).val) (Fin.ext (by simp; omega))

/-- Every edge of the source is on the cycle or on a pendant arc. -/
theorem exists_edge (f : D.Edge) : (∃ m < 2 * D.numEdges, f = D.cycE m) ∨
    ∃ q a, a < D.pendLen q ∧ f = D.pendE q a := by
  obtain ⟨⟨u, hu⟩, c⟩ := f
  obtain ⟨i, rfl⟩ := Quotient.exists_rep c
  change (∃ m < 2 * D.numEdges, (pathEdge D.datum u i).val = D.cycE m) ∨
    ∃ q a, a < D.pendLen q ∧ (pathEdge D.datum u i).val = D.pendE q a
  by_cases hi : i ∈ D.eBlock u
  · refine .inl ⟨u.val, by omega, ?_⟩
    rw [D.cycE_of_lt u.isLt, edge_eq_iff]
    exact ⟨rfl, .inl ⟨hi, D.one_mem_eBlock _⟩⟩
  · by_cases h0 : i = 0
    · subst h0
      refine .inl ⟨2 * D.numEdges - 1 - u.val, by omega, ?_⟩
      rw [D.cycE_of_le (by omega)]
      exact congrArg (fun w ↦ (pathEdge D.datum w 0).val) (Fin.ext (by simp; omega))
    · have h1 : i ≠ 1 := fun h ↦ hi (h ▸ D.one_mem_eBlock u)
      have hi2 : 2 ≤ i.val := by
        have : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have : i.val ≠ 1 := fun h ↦ h1 (Fin.ext (by simpa using h))
        omega
      obtain ⟨t, rfl⟩ : ∃ t : Fin D.k, i = t.addNat 2 :=
        ⟨⟨i.val - 2, by omega⟩, Fin.ext (by simp; omega)⟩
      have := D.addNat_mem_eBlock_iff.not.mp hi
      right
      by_cases hu' : u.val < D.P t
      · refine ⟨(t, false), D.P t - 1 - u.val, by simp [pendLen]; omega, ?_⟩
        rw [pendE_false]
        exact congrArg (fun w ↦ (pathEdge D.datum w _).val) (Fin.ext (by simp; omega))
      · refine ⟨(t, true), u.val - D.Q t, by simp [pendLen]; omega, ?_⟩
        rw [D.pendE_true t (by omega)]
        exact congrArg (fun w ↦ (pathEdge D.datum w _).val) (Fin.ext (by simp; omega))

/-! #### The source lengths -/

/-- The position of the target vertex `m` (capped at the second fold). -/
noncomputable def posN (m : ℕ) : ℝ :=
  D.posVal ⟨min m D.numEdges, by omega⟩

/-- Target lengths are differences of consecutive positions. -/
theorem targetLength_eq (t : Fin D.numEdges) :
    D.targetLength t = D.posN (t.val + 1) - D.posN t.val := by
  rw [targetLength, posN, posN]
  congr 2 <;> ext <;> simp

/-- The target vertex below `c_i` is at the position of `c_i`. -/
theorem posN_vIdx {i : ℕ} (h : i ≤ D.N) : D.posN (D.vIdx i).val = D.pos i := by
  rw [posN, ← D.posVal_idx (D.pos_mem_positions h)]
  exact congrArg D.posVal (Fin.ext (by simpa [vIdx] using Fin.is_le _))

/-- The last target vertex is at the second fold. -/
theorem posN_numEdges : D.posN D.numEdges = D.fold := by
  rw [posN, ← D.posVal_idx D.fold_mem_positions, idx_fold]
  exact congrArg D.posVal (Fin.ext (by simp))

/-- Consecutive differences telescope. -/
theorem sum_Ico_posN {a b : ℕ} (h : a ≤ b) :
    ∑ m ∈ Ico a b, (D.posN (m + 1) - D.posN m) = D.posN b - D.posN a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab, ih]
    ring

/-- The index of the edge class `⟨t, ⟦i⟧⟩`: the size of the class of `i` over `t`. -/
theorem edgeIndex_pathEdge (t : Fin D.numEdges) (i : Fin (D.k + 2)) :
    D.morphism.edgeIndex (pathEdge D.datum t i) = {j | blockSetoid (D.eBlock t) i j}.ncard := by
  change {i' | Quotient.mk _ i' = Quotient.mk (D.datum.edgeRel ⟨t, _⟩) i}.ncard = _
  congr 1
  ext j
  exact ⟨fun h ↦ Setoid.symm' _ (Quotient.eq.mp h), fun h ↦ Quotient.eq.mpr (Setoid.symm' _ h)⟩

/-- The source length of the edge class `⟨t, ⟦i⟧⟩` is the target length of `t` over the size of the
class (DV19, Def. 16). -/
theorem sourceLength_pathEdge (t : Fin D.numEdges) (i : Fin (D.k + 2)) :
    D.morphism.sourceLength (pathEdge D.datum t i).val =
      D.targetLength t / ({j | blockSetoid (D.eBlock t) i j}.ncard : ℝ) := by
  rw [TropicalMorphism.sourceLength_of_mem _ (pathEdge D.datum t i).prop]
  exact congrArg (D.targetLength t / ·) (congrArg Nat.cast (D.edgeIndex_pathEdge t i))

/-- The block over the edge `t` has two sheets inside a pair, one outside. -/
theorem card_eBlock (t : Fin D.numEdges) :
    ((D.eBlock t).card : ℝ) = if ∃ t', D.P t' ≤ t.val ∧ t.val < D.Q t' then 2 else 1 := by
  split_ifs with h
  · obtain ⟨t', h₁, h₂⟩ := h
    have : D.eBlock t = {1, t'.addNat 2} := by
      ext i
      simp only [eBlock, mem_pairEdgeBlock, mem_insert, mem_singleton, Fin.ext_iff,
        Fin.val_one, Fin.val_addNat]
      constructor
      · rintro (h | ⟨t'', h, h₃, h₄⟩)
        · exact .inl h
        · refine .inr (h.trans ?_)
          rcases lt_trichotomy t'' t' with h' | rfl | h'
          · have := D.Q_lt_P h'
            omega
          · rfl
          · have := D.Q_lt_P h'
            omega
      · rintro (h | h)
        · exact .inl h
        · exact .inr ⟨t', h, h₁, h₂⟩
    rw [this, card_pair (by simp [Fin.ext_iff])]
    norm_num
  · push Not at h
    have : D.eBlock t = {1} := by
      ext i
      simp only [eBlock, mem_pairEdgeBlock, mem_singleton, Fin.ext_iff, Fin.val_one]
      constructor
      · rintro (h' | ⟨t'', -, h₃, h₄⟩)
        · exact h'
        · exact absurd h₄ (not_lt.mpr (h t'' h₃))
      · exact .inl
    rw [this, card_singleton, Nat.cast_one]

/-- Source lengths up the B-strand: over the size of the block. -/
theorem sourceLength_cycE_of_lt {m : ℕ} (h : m < D.numEdges) :
    D.morphism.sourceLength (D.cycE m) =
      (D.posN (m + 1) - D.posN m) / ((D.eBlock ⟨m, h⟩).card : ℝ) := by
  rw [D.cycE_of_lt h, sourceLength_pathEdge, targetLength_eq,
    setOf_blockSetoid_of_mem (D.one_mem_eBlock _), Set.ncard_coe_finset]

/-- Source lengths down the A-strand: the target lengths. -/
theorem sourceLength_cycE_of_le {m : ℕ} (h : D.numEdges ≤ m) :
    D.morphism.sourceLength (D.cycE m) =
      D.posN (2 * D.numEdges - 1 - m + 1) - D.posN (2 * D.numEdges - 1 - m) := by
  rw [D.cycE_of_le h, sourceLength_pathEdge, targetLength_eq,
    setOf_blockSetoid_of_notMem (D.zero_notMem_eBlock _), Set.ncard_singleton, Nat.cast_one,
    div_one]

/-- On the B-strand, inside the arc of the cycle edge `i < j`, the slope is that of `i`. -/
theorem card_eBlock_of_mem_arc {i : ℕ} (hi : i < D.j) {m : ℕ} (h₁ : (D.vIdx i).val ≤ m)
    (h₂ : m < (D.vIdx (i + 1)).val) (hm : m < D.numEdges) :
    ((D.eBlock ⟨m, hm⟩).card : ℝ) = D.slope i := by
  rw [card_eBlock, slope]
  congr 1
  apply propext
  constructor
  · rintro ⟨t, ht₁, ht₂⟩
    refine ⟨t, ?_, ?_⟩
    · have : D.vIdx (D.ps t) < D.vIdx (i + 1) := by
        rw [Fin.lt_def]
        exact lt_of_le_of_lt ht₁ h₂
      have := D.lt_of_vIdx_lt this ((D.ps_lt_qs t).le.trans (D.qs_le t))
      omega
    · have : D.vIdx i < D.vIdx (D.qs t) := by
        rw [Fin.lt_def]
        exact lt_of_le_of_lt h₁ ht₂
      exact D.lt_of_vIdx_lt this hi.le
  · rintro ⟨t, ht₁, ht₂⟩
    refine ⟨t, le_trans ?_ h₁, lt_of_lt_of_le h₂ ?_⟩
    · exact D.vIdx_le_vIdx_of_le ht₁ hi.le
    · exact D.vIdx_le_vIdx_of_le ht₂ (D.qs_le t)

/-- The source lengths along a B-edge `e_i`, `i < j`, add up to its length. -/
theorem sum_arc_of_lt {i : ℕ} (hi : i < D.j) :
    ∑ m ∈ Ico (D.vIdx i).val (D.vIdx (i + 1)).val, D.morphism.sourceLength (D.cycE m) =
      D.len i := by
  have hlt := D.vIdx_lt_vIdx_of_le (show i < i + 1 by omega) (show i + 1 ≤ D.j by omega)
  have hn := D.vIdx_lt_numEdges (show i + 1 ≤ D.N by have := D.j_lt; omega)
  have hs : 0 < D.slope i := lt_of_lt_of_le one_pos (D.one_le_slope i)
  have key : ∀ m ∈ Ico (D.vIdx i).val (D.vIdx (i + 1)).val,
      D.morphism.sourceLength (D.cycE m) = (D.posN (m + 1) - D.posN m) / D.slope i := by
    intro m hm
    rw [mem_Ico] at hm
    rw [D.sourceLength_cycE_of_lt (show m < D.numEdges by omega),
      D.card_eBlock_of_mem_arc hi hm.1 hm.2]
  rw [sum_congr rfl key, ← Finset.sum_div, D.sum_Ico_posN (Fin.lt_def.mp hlt).le,
    D.posN_vIdx (by have := D.j_lt; omega), D.posN_vIdx (by have := D.j_lt; omega),
    D.pos_of_le (show i + 1 ≤ D.j by omega), D.pos_of_le hi.le, posB_succ]
  field_simp
  ring

/-- Down the A-strand: a sum over `[2n - b, 2n - a)` read backwards is the sum over `[a, b)`. -/
theorem sum_reflect {a b : ℕ} (hab : a ≤ b) (hb : b ≤ D.numEdges) :
    ∑ m ∈ Ico (2 * D.numEdges - b) (2 * D.numEdges - a),
      (D.posN (2 * D.numEdges - 1 - m + 1) - D.posN (2 * D.numEdges - 1 - m)) =
      D.posN b - D.posN a := by
  have hn := D.numEdges_pos
  rw [sum_Ico_reflect (fun m ↦ D.posN (m + 1) - D.posN m) _ (by omega),
    show 2 * D.numEdges - 1 + 1 - (2 * D.numEdges - a) = a by omega,
    show 2 * D.numEdges - 1 + 1 - (2 * D.numEdges - b) = b by omega, D.sum_Ico_posN hab]

/-- The source lengths along an A-edge `e_i`, `i > j`, add up to its length. -/
theorem sum_arc_of_gt {i : ℕ} (hji : D.j < i) (hi : i < D.N) :
    ∑ m ∈ Ico (2 * D.numEdges - (D.vIdx i).val) (2 * D.numEdges - (D.vIdx (i + 1)).val),
      D.morphism.sourceLength (D.cycE m) = D.len i := by
  have hlt := D.vIdx_lt_vIdx_of_lt hji (show i < i + 1 by omega) (show i + 1 ≤ D.N by omega)
  have hn := D.vIdx_lt_numEdges hi.le
  rw [Fin.lt_def] at hlt
  have key : ∀ m ∈ Ico (2 * D.numEdges - (D.vIdx i).val) (2 * D.numEdges - (D.vIdx (i + 1)).val),
      D.morphism.sourceLength (D.cycE m) =
        D.posN (2 * D.numEdges - 1 - m + 1) - D.posN (2 * D.numEdges - 1 - m) := by
    intro m hm
    rw [mem_Ico] at hm
    exact D.sourceLength_cycE_of_le (by omega)
  rw [sum_congr rfl key, D.sum_reflect hlt.le hn.le, D.posN_vIdx hi.le, D.posN_vIdx (by omega),
    D.pos_of_lt hji, D.pos_of_lt (show D.j < i + 1 by omega), D.posA_eq_add hi]
  ring

/-- The source lengths along the dominant edge `e_j` (up the B-strand to the second fold, then
down the A-strand) add up to its length. -/
theorem sum_arc_j :
    ∑ m ∈ Ico (D.vIdx D.j).val (2 * D.numEdges - (D.vIdx (D.j + 1)).val),
      D.morphism.sourceLength (D.cycE m) = D.len D.j := by
  have h₁ := D.vIdx_lt_numEdges D.j_lt.le
  have h₂ := D.vIdx_lt_numEdges (show D.j + 1 ≤ D.N from D.j_lt)
  have key₁ : ∀ m ∈ Ico (D.vIdx D.j).val D.numEdges,
      D.morphism.sourceLength (D.cycE m) = D.posN (m + 1) - D.posN m := by
    intro m hm
    rw [mem_Ico] at hm
    have hno : ¬ ∃ t, D.P t ≤ m ∧ m < D.Q t := by
      rintro ⟨t, -, ht⟩
      have : D.vIdx (D.qs t) ≤ D.vIdx D.j := D.vIdx_le_vIdx_of_le (D.qs_le t) le_rfl
      rw [Fin.le_def] at this
      exact absurd (lt_of_lt_of_le ht (this.trans hm.1)) (lt_irrefl _)
    rw [D.sourceLength_cycE_of_lt hm.2, card_eBlock]
    simp only [hno, ↓reduceIte, div_one]
  have key₂ : ∀ m ∈ Ico D.numEdges (2 * D.numEdges - (D.vIdx (D.j + 1)).val),
      D.morphism.sourceLength (D.cycE m) =
        D.posN (2 * D.numEdges - 1 - m + 1) - D.posN (2 * D.numEdges - 1 - m) := by
    intro m hm
    rw [mem_Ico] at hm
    exact D.sourceLength_cycE_of_le hm.1
  have h₃ := D.sum_reflect h₂.le le_rfl
  rw [show 2 * D.numEdges - D.numEdges = D.numEdges by omega] at h₃
  rw [← sum_Ico_consecutive _ h₁.le (show D.numEdges ≤ 2 * D.numEdges - _ by omega),
    sum_congr rfl key₁, sum_congr rfl key₂, D.sum_Ico_posN h₁.le, h₃, posN_numEdges,
    D.posN_vIdx D.j_lt.le, D.posN_vIdx D.j_lt, D.pos_of_le le_rfl,
    D.pos_of_lt (show D.j < D.j + 1 by omega), fold]
  ring

/-- Along the arc of the source cycle below each edge `e_i` of the cycle the source lengths add up
to the length of `e_i`. -/
theorem sum_arc {i : ℕ} (hi : i < D.N) :
    ∑ m ∈ Ico (D.cycIdx i) (D.cycIdx (i + 1)), D.morphism.sourceLength (D.cycE m) = D.len i := by
  rcases lt_trichotomy i D.j with h | rfl | h
  · simp only [cycIdx, h.le, show i + 1 ≤ D.j by omega, ↓reduceIte]
    exact D.sum_arc_of_lt h
  · simp only [cycIdx, le_rfl, show ¬ D.j + 1 ≤ D.j by omega, ↓reduceIte]
    exact D.sum_arc_j
  · simp only [cycIdx, show ¬ i ≤ D.j by omega, show ¬ i + 1 ≤ D.j by omega, ↓reduceIte]
    exact D.sum_arc_of_gt h hi

/-! ### From a cycle walk -/

section OfWalk

/-- A list of reals sums to the sum of its entries by index. -/
theorem sum_range_getD (l : List ℝ) : ∑ i ∈ range l.length, l.getD i 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    ring

/-- The `i`-th entry of the lengths of the edges of a walk. -/
theorem getD_map_length_edges {Γ : Realization} {z₀ : Γ.V} (p : Γ.graph.Walk z₀ z₀) {i : ℕ}
    (hi : i < p.length) :
    (p.edges.map Γ.length).getD i 0 = Γ.length (p.edges[i]'(by rwa [Walk.length_edges])) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
  simp

variable {Γ : Realization} [DecidableEq Γ.V] {z₀ : Γ.V} (p : Γ.graph.Walk z₀ z₀)

/-- A closed walk first meets its start at step `0`. -/
theorem idxOf_support_start : p.support.idxOf z₀ = 0 := by
  cases p with
  | nil => simp [Walk.support_nil]
  | cons e h q => simp [Walk.support_cons]

/-- A closed walk first meets any other vertex after step `0`. -/
theorem idxOf_support_pos {x : Γ.V} (hx : x ≠ z₀) : 0 < p.support.idxOf x := by
  cases p with
  | nil =>
    rw [Walk.support_nil, List.idxOf_cons_ne _ (Ne.symm hx)]
    omega
  | cons e h q =>
    rw [Walk.support_cons, List.idxOf_cons_ne _ (Ne.symm hx)]
    omega

variable {R : Finset Γ.V} (hR : Odd R.card) (hz₀ : z₀ ∈ R) (hRp : ∀ x ∈ R, x ∈ p.support)
include hR hz₀ hRp

/-- The support indices of the marks other than `z₀`: there are `2 (|R| / 2)` of them. -/
theorem card_image_idxOf : ((R.erase z₀).image p.support.idxOf).card = 2 * (R.card / 2) := by
  rw [card_image_of_injOn fun x hx y _ hxy ↦
      (List.idxOf_inj (hRp x (mem_of_mem_erase (mem_coe.mp hx)))).mp hxy,
    card_erase_of_mem hz₀]
  have := Nat.odd_iff.mp hR
  omega

variable (j : ℕ) (hj : j < p.length)
  (he : 2 * (p.edges.map Γ.length).sum < 3 * Γ.length (p.edges[j]'(by rwa [Walk.length_edges])))
  (hRj : ∀ x ∈ R, x ≠ z₀ → p.support.idxOf x ≤ j)

/-- The support index of the `m`-th mark other than `z₀`, in increasing order. -/
noncomputable def markIdx : Fin (2 * (R.card / 2)) ↪o ℕ :=
  ((R.erase z₀).image p.support.idxOf).orderEmbOfFin (card_image_idxOf p hR hz₀ hRp)

/-- Each mark index is that of a mark other than `z₀`. -/
theorem exists_mem_of_markIdx (m : Fin (2 * (R.card / 2))) :
    ∃ x ∈ R, x ≠ z₀ ∧ p.support.idxOf x = markIdx p hR hz₀ hRp m := by
  obtain ⟨x, hx, hxm⟩ := mem_image.mp
    (orderEmbOfFin_mem ((R.erase z₀).image p.support.idxOf) (card_image_idxOf p hR hz₀ hRp) m)
  exact ⟨x, mem_of_mem_erase hx, ne_of_mem_erase hx, hxm⟩

include he hRj in
/-- The data of the cycle map of a cycle walk `p` from `z₀`, with the marks `R` (`|R|` odd, `z₀ ∈
R`, the others before the dominant edge `p.edges[j]`), paired consecutively along the walk. -/
noncomputable def ofWalk : CycleMapData where
  N := p.length
  j := j
  k := R.card / 2
  len i := (p.edges.map Γ.length).getD i 0
  ps t := markIdx p hR hz₀ hRp ⟨2 * t.val, by omega⟩
  qs t := markIdx p hR hz₀ hRp ⟨2 * t.val + 1, by omega⟩
  j_lt := hj
  len_pos i hi := by
    rw [getD_map_length_edges p hi]
    exact Γ.length_pos _ (p.edges_subset_edgeSet (List.getElem_mem _))
  dominant := by
    have h₁ := sum_range_getD (p.edges.map Γ.length)
    rw [List.length_map, Walk.length_edges] at h₁
    rw [h₁, getD_map_length_edges p hj]
    exact he
  ps_pos t := by
    obtain ⟨x, -, hx, hxm⟩ := exists_mem_of_markIdx p hR hz₀ hRp ⟨2 * t.val, by omega⟩
    rw [← hxm]
    exact idxOf_support_pos p hx
  ps_lt_qs t := (markIdx p hR hz₀ hRp).strictMono (Fin.mk_lt_mk.mpr (by omega))
  qs_le t := by
    obtain ⟨x, hxR, hx, hxm⟩ := exists_mem_of_markIdx p hR hz₀ hRp ⟨2 * t.val + 1, by omega⟩
    rw [← hxm]
    exact hRj x hxR hx
  qs_lt_ps t t' h := (markIdx p hR hz₀ hRp).strictMono (Fin.mk_lt_mk.mpr (by
    have : t.val < t'.val := h
    omega))

include he hRj in
/-- Every mark is the base mark `z₀` (support index `0`) or a mark of a pair. -/
theorem idxOf_mem (x : Γ.V) (hx : x ∈ R) : p.support.idxOf x = 0 ∨
    ∃ t, p.support.idxOf x = (ofWalk p hR hz₀ hRp j hj he hRj).ps t ∨
      p.support.idxOf x = (ofWalk p hR hz₀ hRp j hj he hRj).qs t := by
  by_cases hxz : x = z₀
  · exact .inl (hxz ▸ idxOf_support_start p)
  · right
    have hmem : p.support.idxOf x ∈ (R.erase z₀).image p.support.idxOf :=
      mem_image_of_mem _ (mem_erase.mpr ⟨hxz, hx⟩)
    have hmem' : p.support.idxOf x ∈ Set.range (markIdx p hR hz₀ hRp) := by
      rw [markIdx, range_orderEmbOfFin]
      exact mem_coe.mpr hmem
    obtain ⟨m, hm⟩ := hmem'
    refine ⟨⟨m.val / 2, by
      have := m.isLt
      change m.val / 2 < R.card / 2
      omega⟩, ?_⟩
    rcases Nat.even_or_odd m.val with ⟨a, ha⟩ | ⟨a, ha⟩
    · left
      change _ = markIdx p hR hz₀ hRp _
      rw [← hm]
      congr 1
      ext
      simp only
      omega
    · right
      change _ = markIdx p hR hz₀ hRp _
      rw [← hm]
      congr 1
      ext
      simp only
      omega

end OfWalk

end CycleMapData

open CycleMapData in
/-- The cycle map. For a cycle walk `p` from `z₀` with an odd set `R` of marks on it, containing
`z₀`, and a dominant edge `e = p.edges[j]` (`2 ℓ(p) < 3 ℓ(e)`) with every other mark before `e`,
there is a tropical morphism `τ` from a finite connected loopless graph to a finite path, of degree
`|R| / 2 + 2`, and a vertex map `ι` from the cycle such that every mark `c` has `m(ι c) = 2` and
`r(ι c) ≥ 1`. The modification conjunct (the source is a modification of the cycle along `ι`) is
`DV19.CoolsDraisma.CycleMapData.isModificationAlong_ofWalk`. -/
theorem exists_cycleMorphism_marks (Γ : Realization) [DecidableEq Γ.V] {z₀ : Γ.V}
    (p : Γ.graph.Walk z₀ z₀) {R : Finset Γ.V} (hR : Odd R.card) (hz₀ : z₀ ∈ R)
    (hRp : ∀ x ∈ R, x ∈ p.support) (j : ℕ) (hj : j < p.length)
    (he : 2 * (p.edges.map Γ.length).sum < 3 * Γ.length (p.edges[j]'(by rwa [Walk.length_edges])))
    (hRj : ∀ x ∈ R, x ≠ z₀ → p.support.idxOf x ≤ j) :
    ∃ (α β α' β' : Type) (G : Graph α β) (T : Graph α' β') (_ : G.Loopless) (_ : T.Loopless)
      (τ : TropicalMorphism G T) (_ : V(G).Finite) (_ : E(G).Finite)
      (ι : V(Γ.graph.walkGraph p) → V(G)),
      T.IsTree ∧ V(T).Finite ∧ E(T).Finite ∧ τ.HasDegree (R.card / 2 + 2) ∧ G.Connected ∧
        ∀ c : V(Γ.graph.walkGraph p), c.val ∈ R →
          τ.vertexIndex (ι c) = 2 ∧ 1 ≤ τ.r (ι c) := by
  set D := ofWalk p hR hz₀ hRp j hj he hRj
  refine ⟨_, _, _, _, D.datum.graph, ofEnds (pathEnds D.numEdges), inferInstance, inferInstance,
    D.morphism, Set.toFinite _, Set.toFinite _, fun c ↦ D.vertex (p.support.idxOf c.val),
    isTree_ofEnds_pathEnds _, Set.toFinite _, Set.toFinite _, D.hasDegree_morphism,
    D.datum.connected_graph, fun c hc ↦ ?_⟩
  dsimp only
  rcases idxOf_mem p hR hz₀ hRp j hj he hRj c.val hc with h | ⟨t, h | h⟩ <;> rw [h]
  exacts [D.vertex_zero_spec, D.vertex_ps_spec t, D.vertex_qs_spec t]

/-! ### Sanity examples -/

section Examples

/-- Degenerate: over the path with one edge and no pairs, the datum is the fold of a digon
(`DV19.GenusOne.fold`): degree `2`, and the base mark has index `2` and `r ≥ 1`. -/
example : (pairDatum (n := 1) (k := 0) Fin.elim0 Fin.elim0 (fun t ↦ t.elim0)
      (fun t ↦ t.elim0)).toDTMorphism.HasDegree 2 ∧
    (pairDatum (n := 1) (k := 0) Fin.elim0 Fin.elim0 (fun t ↦ t.elim0)
      (fun t ↦ t.elim0)).vertexIndex (pathVertex _ 0 1) = 2 :=
  ⟨GluingDatum.hasDegree_toDTMorphism _,
    (vertexIndex_pairDatum_zero (fun t ↦ t.elim0) _ _ one_pos).1⟩

/-- Degenerate: a loop of length `2` with only the base mark (`k = 0`). -/
noncomputable def loopData : CycleMapData where
  N := 1
  j := 0
  k := 0
  len _ := 2
  ps := Fin.elim0
  qs := Fin.elim0
  j_lt := one_pos
  len_pos _ _ := two_pos
  dominant := by norm_num
  ps_pos t := t.elim0
  ps_lt_qs t := t.elim0
  qs_le t := t.elim0
  qs_lt_ps t := t.elim0

/-- For the loop the second fold is at half its length, and the cycle map has degree `2`. -/
example : loopData.fold = 1 ∧ loopData.morphism.HasDegree 2 :=
  ⟨by norm_num [CycleMapData.fold, CycleMapData.posB, CycleMapData.posA, loopData],
    loopData.hasDegree_morphism⟩

/-- A triangle with edges of lengths `1, 1, 10`, the dominant edge last, and one pair of marks
at the vertices `1, 2`: the pair doubles the edge `1`, so the B-strand has length `1 + 2 · 1`,
and the second fold is at `(10 + 3 + 0) / 2`. -/
noncomputable def triangleData : CycleMapData where
  N := 3
  j := 2
  k := 1
  len i := if i = 2 then 10 else 1
  ps _ := 1
  qs _ := 2
  j_lt := by norm_num
  len_pos i _ := by split_ifs <;> norm_num
  dominant := by norm_num [sum_range_succ]
  ps_pos _ := one_pos
  ps_lt_qs _ := one_lt_two
  qs_le _ := le_rfl
  qs_lt_ps t t' h := absurd h (by simp [Fin.lt_def])

example : triangleData.fold = 13 / 2 ∧ triangleData.morphism.HasDegree 3 := by
  have h₀ : triangleData.slope 0 = 1 := by
    have : ¬ ∃ t, triangleData.ps t ≤ 0 ∧ 0 < triangleData.qs t := fun ⟨_, h, _⟩ ↦
      absurd h (by change ¬ (1 ≤ 0); omega)
    simp only [CycleMapData.slope, this, ↓reduceIte]
  have h₁ : triangleData.slope 1 = 2 := by
    have : ∃ t, triangleData.ps t ≤ 1 ∧ 1 < triangleData.qs t :=
      ⟨⟨0, Nat.one_pos⟩, le_rfl, one_lt_two⟩
    simp only [CycleMapData.slope, this, ↓reduceIte]
  have hl : ∀ i, triangleData.len i = if i = 2 then 10 else 1 := fun _ ↦ rfl
  have hj : triangleData.j = 2 := rfl
  have hN : triangleData.N = 3 := rfl
  refine ⟨?_, triangleData.hasDegree_morphism⟩
  norm_num [CycleMapData.fold, CycleMapData.posB, CycleMapData.posA, h₀, h₁, hl, hj, hN,
    sum_range_succ]

end Examples

end DV19.CoolsDraisma
