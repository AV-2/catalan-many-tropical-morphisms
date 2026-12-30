/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.Balancing
public import DV19.Gluing.Iso
public import DV19.Constructions.GraphGqA0

/-!
# Local pictures above a vertex `A₀` over `w₀`

DV19, §6.5–§6.7. For a member `M^(q)` of `P*(M₀)` and a vertex `A₀` of `G₀` above `w₀`, the paper
draws `ndG^q_{A₀}`: the non-dangling vertices of `G^(q)` that contract to `A₀`, and the
non-dangling edges above `t₁` between them. By Lemma 86 it is a path `B_0 –e_1– B_1 – ⋯ – B_n`.
Its contribution to `det A^(q)` is `σ^q(J_{A₀}, 1) = ∑_i c_{h(e_i)} / |e_i|` (L2924–2933).

A member is compatible with `M` only through an isomorphism `f : M₀ → M^(q)₀` of limits, which
permutes `[d]`. So a picture is data that does not depend on that frame
(`DV19.GluingDatum.LocalPicture`), and "the member `N` has the picture `P` above `A₀`" is a
relation through `f` (`DV19.GluingDatum.CompatibleMember.HasPicture`). It is not a function of
`N`: putting `ndG^q_{A₀}` in path order needs Lemma 86. The design is.

## Main definitions

* `DV19.GluingDatum.LocalPicture`: the path `ndG^q_{A₀}` as data (sizes, `H`-labels, and where the
  non-dangling edges of `G₀` at `A₀` attach).
* `DV19.GluingDatum.LocalPicture.contribution`: `∑_i c_{λ(h(e_i))} / |e_i|`, and
  `DV19.GluingDatum.LocalPicture.edgeData`, the multiset of pairs `(|e_i|, λ(h(e_i)))`.
* `DV19.GluingDatum.CompatibleMember.side`: the paper's `S^(q)`, read through `f`.
* `DV19.GluingDatum.CompatibleMember.HasPictureVia`, `HasPicture`.

## Main statements

* `DV19.GluingDatum.CompatibleMember.HasPicture.exists_sigma_eq`: a member's `σ` over the edges
  above `t₁` inside `A₀` is the contribution of its picture.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)}

/-- DV19, §6.5–§6.6. The picture of `ndG^q_{A₀}` as data: a path `B_0 –e_1– B_1 – ⋯ – e_n – B_n`
(Lemma 86) with the sizes `|B_i|` and `|e_i|`, the labels `λ_H(h(e_i))` of the edges of `H` that
contain the `e_i`, and, for each non-dangling edge `e` of `G₀` at `A₀`, the index of the vertex
`B_i` that `e` meets. Edge `i` (0-based) joins `B_i` and `B_{i+1}`. -/
structure LocalPicture (M₀ : GluingDatum (T.contract {t.val}) d) (A₀ : V(M₀.graph)) (m : ℕ) where
  /-- The number `n` of edges of the path. -/
  length : ℕ
  /-- The sizes `|B_i|`. -/
  vertexSize : Fin (length + 1) → ℕ
  /-- The sizes `|e_i|`. -/
  edgeSize : Fin length → ℕ
  /-- The labels `λ_H(h(e_i))`. -/
  edgeLabel : Fin length → Fin m
  /-- The non-dangling edge `e` of `G₀` at `A₀` meets `B_(attach e)`. -/
  attach : M₀.graph.ndEdges A₀.val → Fin (length + 1)

namespace LocalPicture

variable {M₀ : GluingDatum (T.contract {t.val}) d} {A₀ : V(M₀.graph)} {m : ℕ}

/-- DV19, L2924–2933. The contribution `∑_i c_{λ(h(e_i))} / |e_i|` of the picture to the
determinant, for the first row `c` of the adjugate. -/
noncomputable def contribution (P : LocalPicture M₀ A₀ m) (c : Fin m → ℝ) : ℝ :=
  ∑ i, c (P.edgeLabel i) / P.edgeSize i

/-- The multiset of the pairs `(|e_i|, λ_H(h(e_i)))` of the edges of the picture: the data that
the case analysis of §6.7 lists for each member. -/
def edgeData (P : LocalPicture M₀ A₀ m) : Multiset (ℕ × Fin m) :=
  Finset.univ.val.map fun i ↦ (P.edgeSize i, P.edgeLabel i)

/-- The pairs `(|e_i|, λ_H(h(e_i)))` of the edges of the picture at its vertex `B_k`: for the
uniqueness of members (Lemma 83, U rows), with the vertex `B_(attach e)` of a non-dangling edge `e`
at `A₀` it says how the directions at `A₀` sit in the picture, in a way that does not depend on
the direction in which the path is read. -/
def edgesAt (P : LocalPicture M₀ A₀ m) (k : Fin (P.length + 1)) : Multiset (ℕ × Fin m) :=
  (Finset.univ.filter fun i : Fin P.length ↦ i.castSucc = k ∨ i.succ = k).val.map
    fun i ↦ (P.edgeSize i, P.edgeLabel i)

theorem mem_edgesAt {P : LocalPicture M₀ A₀ m} {k : Fin (P.length + 1)} {p : ℕ × Fin m} :
    p ∈ P.edgesAt k ↔ ∃ i : Fin P.length, (i.castSucc = k ∨ i.succ = k) ∧
      (P.edgeSize i, P.edgeLabel i) = p := by
  simp [edgesAt]

@[simp]
theorem edgesAt_of_length_eq_zero (P : LocalPicture M₀ A₀ m) (h : P.length = 0)
    (k : Fin (P.length + 1)) : P.edgesAt k = 0 := by
  have : IsEmpty (Fin P.length) := by rw [h]; infer_instance
  simp [edgesAt, Finset.univ_eq_empty]

/-- The edges at a vertex of a picture with one edge: that edge. -/
theorem edgesAt_of_length_eq_one (P : LocalPicture M₀ A₀ m) (h1 : P.length = 1)
    (k : Fin (P.length + 1)) :
    P.edgesAt k = {(P.edgeSize ⟨0, by omega⟩, P.edgeLabel ⟨0, by omega⟩)} := by
  unfold edgesAt
  have hf : (Finset.univ.filter fun i : Fin P.length ↦ i.castSucc = k ∨ i.succ = k) =
      {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
    have := i.isLt
    have := k.isLt
    omega
  rw [hf]
  rfl

/-- The edges at the first vertex of a picture with two edges. -/
theorem edgesAt_of_length_eq_two_of_val_eq_zero (P : LocalPicture M₀ A₀ m) (h2 : P.length = 2)
    (k : Fin (P.length + 1)) (hk : k.val = 0) :
    P.edgesAt k = {(P.edgeSize ⟨0, by omega⟩, P.edgeLabel ⟨0, by omega⟩)} := by
  unfold edgesAt
  have hf : (Finset.univ.filter fun i : Fin P.length ↦ i.castSucc = k ∨ i.succ = k) =
      {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
    omega
  rw [hf]
  rfl

/-- The edges at the middle vertex of a picture with two edges. -/
theorem edgesAt_of_length_eq_two_of_val_eq_one (P : LocalPicture M₀ A₀ m) (h2 : P.length = 2)
    (k : Fin (P.length + 1)) (hk : k.val = 1) :
    P.edgesAt k = {(P.edgeSize ⟨0, by omega⟩, P.edgeLabel ⟨0, by omega⟩),
      (P.edgeSize ⟨1, by omega⟩, P.edgeLabel ⟨1, by omega⟩)} := by
  unfold edgesAt
  have hf : (Finset.univ.filter fun i : Fin P.length ↦ i.castSucc = k ∨ i.succ = k) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    have := i.isLt
    omega
  rw [hf]
  rfl

/-- The edges at the last vertex of a picture with two edges. -/
theorem edgesAt_of_length_eq_two_of_val_eq_two (P : LocalPicture M₀ A₀ m) (h2 : P.length = 2)
    (k : Fin (P.length + 1)) (hk : k.val = 2) :
    P.edgesAt k = {(P.edgeSize ⟨1, by omega⟩, P.edgeLabel ⟨1, by omega⟩)} := by
  unfold edgesAt
  have hf : (Finset.univ.filter fun i : Fin P.length ↦ i.castSucc = k ∨ i.succ = k) =
      {⟨1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
    have := i.isLt
    omega
  rw [hf]
  rfl

/-- The contribution of a picture depends only on its `edgeData`. -/
theorem contribution_eq_edgeData (P : LocalPicture M₀ A₀ m) (c : Fin m → ℝ) :
    P.contribution c = (P.edgeData.map fun p ↦ c p.2 / p.1).sum := by
  simp [contribution, edgeData, Finset.sum_eq_multiset_sum, Function.comp_def]

@[simp]
theorem contribution_of_length_eq_zero (P : LocalPicture M₀ A₀ m) (h : P.length = 0)
    (c : Fin m → ℝ) : P.contribution c = 0 := by
  unfold contribution
  have : IsEmpty (Fin P.length) := by rw [h]; infer_instance
  exact Finset.sum_of_isEmpty _

end LocalPicture

variable {g : ℤ} {m : ℕ} {M : GluingDatum T d} {L : M.Labelling m m}
  {M₀ : GluingDatum (T.contract {t.val}) d}

namespace CompatibleMember

/-- The edges of `G^(q)` above the contracted edge `t₁` that meet a vertex contracting to `A'`, a
vertex of the limit `G^(q)₀` (the paper's `J_{A₀}`, inside `φ^{-1}(t₁)`). -/
def edgesAboveInto (N : CompatibleMember L M₀) (A' : V(N.limit.graph)) : Set E(N.datum.graph) :=
  {e | e.val.1 = N.edge ∧ ∃ B : V(N.datum.graph), N.datum.graph.Inc e.val B.val ∧
    N.limit.ContractsTo N.datum B A'}

/-- The edges of `T₀` that the isomorphism `f : M₀ → M^(q)₀` of limits puts at the end `x` of the
contracted edge of the member: the paper's `S^(q)` (or `S'^(q)`) of §6.4, as a set of edges of
`T₀`. -/
def side (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)) :
    Set E(T.contract {t.val}) :=
  {s | N.tree.Inc (ofContractEdge (f.tree.edgeEquiv s)).val x.val}

/-- DV19, §6.5–§6.7. The member `N` has the picture `P` above `A₀` through the isomorphism
`f : M₀ → M^(q)₀` of limits. Injections `B` and `e` map onto the non-dangling vertices of `G^(q)`
that contract to `f(A₀)` and onto the non-dangling edges above `t₁` between them. The edge `e_i`
joins `B_i` and `B_{i+1}`, the sizes and the `H`-labels are those of `P`, and each non-dangling
edge of `G₀` at `A₀`, carried to `G^(q)` by `f`, meets `B_(attach e)`. -/
def HasPictureVia (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (A₀ : V(M₀.graph))
    (P : LocalPicture M₀ A₀ m) : Prop :=
  ∃ (B : Fin (P.length + 1) → V(N.datum.graph)) (e : Fin P.length → E(N.datum.graph)),
    Function.Injective B ∧ Function.Injective e ∧
    (∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val) ∧
    (∀ x, x ∈ Set.range e ↔ x ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge x.val) ∧
    (∀ i, N.datum.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val) ∧
    (∀ i, N.datum.vertexIndex (B i) = P.vertexSize i) ∧
    (∀ i, N.datum.edgeIndex (e i) = P.edgeSize i) ∧
    (∀ i, ∃ h : E(combinatorialType N.datum.graph), (e i).val ∈ h.val ∧
      N.labelling.source h = P.edgeLabel i) ∧
    ∀ (x : M₀.graph.ndEdges A₀.val) (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
      f.graphEdge x.val.val = ⟨s, Quotient.mk _ j⟩ →
      N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ (B (P.attach x)).val

/-- DV19, §6.5–§6.7. The member `N` has the picture `P` above `A₀`: through some isomorphism of
limits that witnesses compatibility (`DV19.GluingDatum.CompatibleMember.HasPictureVia`). -/
def HasPicture (N : CompatibleMember L M₀) (A₀ : V(M₀.graph)) (P : LocalPicture M₀ A₀ m) :
    Prop :=
  ∃ f : M₀.Iso N.limit, CompatibleVia L N.labelling f ∧ N.HasPictureVia f A₀ P

/-- A picture from an enumeration. If `B` and `e` list the non-dangling vertices of `G^(q)` that
contract to `f(A₀)` and the non-dangling edges above `t₁` between them, in path order, each `e_i`
lies in an edge of `H`, and each non-dangling edge of `G₀` at `A₀`, carried by `f`, meets some
`B_k`, then `N` has a picture above `A₀` through `f`: sizes and labels are read off `B` and `e`. -/
theorem HasPictureVia.exists_of_enum (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
    (A₀ : V(M₀.graph)) {n : ℕ} (B : Fin (n + 1) → V(N.datum.graph)) (e : Fin n → E(N.datum.graph))
    (hB : Function.Injective B) (he : Function.Injective e)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (her : ∀ x, x ∈ Set.range e ↔ x ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge x.val)
    (hl : ∀ i, N.datum.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hch : ∀ i, ∃ h : E(combinatorialType N.datum.graph), (e i).val ∈ h.val)
    (hatt : ∀ x : M₀.graph.ndEdges A₀.val, ∃ k, ∀ (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
      f.graphEdge x.val.val = ⟨s, Quotient.mk _ j⟩ →
      N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ (B k).val) :
    ∃ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P :=
  ⟨⟨n, fun i ↦ N.datum.vertexIndex (B i), fun i ↦ N.datum.edgeIndex (e i),
      fun i ↦ N.labelling.source (hch i).choose, fun x ↦ (hatt x).choose⟩,
    B, e, hB, he, hBr, her, hl, fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ ⟨_, (hch i).choose_spec, rfl⟩,
    fun x ↦ (hatt x).choose_spec⟩

/-- The limit of a member at its contracted edge. -/
theorem isLimit (N : CompatibleMember L M₀) : N.limit.IsLimit N.datum := N.compatibleAt.2.1

/-- DV19, §6.4: the isomorphism `f : M₀ → M^(q)₀` of limits sends `w₀` to the contracted vertex
of the member. By Eq. (C), `ch + val = 4` at `w₀`, and `f` keeps `ch` and `val`; at every vertex of
the member's limit other than the contracted one `ch + val = 3`, since the member is
change-minimal and `ch`, `val` are kept there. -/
theorem vertexEquiv_eq_contractVertex [T.Loopless] [(T.contract {t.val}).Loopless]
    (h : M₀.IsLimit M) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (hcm : M.toDTMorphism.IsChangeMinimal)
    (N : CompatibleMember L M₀) (hN : N.datum.toDTMorphism.IsChangeMinimal)
    (f : M₀.Iso N.limit) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) :
    f.tree.vertexEquiv (contractVertex {t.val} u) = contractVertex {N.edge.val} x := by
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have hC := h.change_add_degree huv hg hcm
  have hz : N.limit.toDTMorphism.change (f.tree.vertexEquiv (contractVertex {t.val} u)) +
      (N.tree.contract {N.edge.val}).degree
        (f.tree.vertexEquiv (contractVertex {t.val} u)).val = 4 := by
    rw [f.change_vertexEquiv, f.tree.degree_vertexEquiv]
    omega
  obtain ⟨z, hzV, hzw⟩ := (f.tree.vertexEquiv (contractVertex {t.val} u)).prop
  by_contra hne
  have hzx : (⟨z, hzV⟩ : V(N.tree)) ≠ x := by
    rintro rfl
    exact hne (Subtype.ext hzw.symm)
  have hzy : (⟨z, hzV⟩ : V(N.tree)) ≠ y := by
    rintro rfl
    exact hne (Subtype.ext (hzw.symm.trans (mk_eq_mk_of_isLink rfl hxy).symm))
  have hzc : f.tree.vertexEquiv (contractVertex {t.val} u) =
      contractVertex {N.edge.val} ⟨z, hzV⟩ := Subtype.ext hzw.symm
  rw [hzc, N.isLimit.change_contractVertex_of_ne hxy hzx hzy, contractVertex_val,
    degree_contract_singleton_of_ne hxy (fun h' ↦ hzx (Subtype.ext h'))
      (fun h' ↦ hzy (Subtype.ext h'))] at hz
  have := hN ⟨z, hzV⟩
  unfold DTMorphism.IsChangeMinimalAt at this
  omega

/-- DV19, §6.4: the edges of `T₀` at `w₀` split between the two ends `x`, `y` of the contracted
edge of a member: each goes to exactly one of them (to both would make it parallel to the
contracted edge). -/
theorem mem_side_iff_not_mem_side [T.Loopless] [(T.contract {t.val}).Loopless]
    (h : M₀.IsLimit M) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (hcm : M.toDTMorphism.IsChangeMinimal)
    (N : CompatibleMember L M₀) (hN : N.datum.toDTMorphism.IsChangeMinimal)
    (f : M₀.Iso N.limit) {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    {s : E(T.contract {t.val})}
    (hs : (T.contract {t.val}).Inc s.val (contractVertex {t.val} u).val) :
    s ∈ N.side f y ↔ s ∉ N.side f x := by
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hcm hN f hxy
  have hpar : ∀ s'' : E(N.tree), N.tree.Inc s''.val x.val → N.tree.Inc s''.val y.val →
      s''.val = N.edge.val := fun s'' hx' hy' ↦ by
    obtain ⟨w, hw⟩ := hx'
    rcases hy'.eq_or_eq_of_isLink hw with hyx | hyw
    · exact absurd hyx.symm hxy.ne
    · rw [hyw] at hxy
      exact N.datum.isTree.isForest.eq_of_isLink hxy hw
  have hne := (f.tree.edgeEquiv s).prop.2
  constructor
  · intro hy hx
    exact hne (Set.mem_singleton_iff.mpr (hpar _ hx hy))
  · intro hx
    have h1 : (N.tree.contract {N.edge.val}).Inc (f.tree.edgeEquiv s).val
        (contractVertex {N.edge.val} x).val := by
      rw [← hfw]; exact (f.tree.map_inc_iff s _).mpr hs
    obtain ⟨Y, hl⟩ := h1
    obtain ⟨⟨a, b, hab, ha, -⟩, -⟩ := contract_isLink.mp hl
    rcases (mk_eq_mk_iff_of_isLink hxy).mp ha with rfl | rfl
    · exact absurd hab.inc_left hx
    · exact hab.inc_left

/-- DV19, §6.4: `|S^(q)|, |S'^(q)| ≤ 2`. At an end `z` of the contracted edge of a change-minimal
member, `f` puts at most two edges of `T₀`: they go to the edges at `z` other than the contracted
one, and `val z ≤ 3`. -/
theorem ncard_side_le [T.Loopless] (N : CompatibleMember L M₀)
    (hN : N.datum.toDTMorphism.IsChangeMinimal) (f : M₀.Iso N.limit) {z : V(N.tree)}
    (hz : N.tree.Inc N.edge.val z.val) : (N.side f z).ncard ≤ 2 := by
  classical
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have h3 : N.tree.degree z.val ≤ 3 := by
    have h1 := hN z
    unfold DTMorphism.IsChangeMinimalAt at h1
    have h2 : 0 ≤ N.datum.toDTMorphism.change z :=
      finsum_nonneg fun A ↦ finsum_nonneg fun _ ↦ N.datum.toDTMorphism.r_nonneg A
    omega
  have hmaps : Set.MapsTo (fun s ↦ (ofContractEdge (f.tree.edgeEquiv s)).val) (N.side f z)
      (N.tree.incidenceSet z.val \ {N.edge.val}) := fun s hs ↦
    ⟨hs, (f.tree.edgeEquiv s).prop.2⟩
  have hinj : Set.InjOn (fun s ↦ (ofContractEdge (f.tree.edgeEquiv s)).val) (N.side f z) :=
    fun s _ s' _ hss' ↦ f.tree.edgeEquiv.injective (Subtype.ext hss')
  have hle := Set.ncard_le_ncard_of_injOn _ hmaps hinj
    ((N.tree.finite_incidenceSet z.val).subset Set.sdiff_subset)
  rw [Set.ncard_sdiff_singleton_of_mem hz, ← incidenceCount_def,
    ← degree_eq_incidenceCount] at hle
  omega

/-- The member's limit keeps the genus: it is isomorphic to `M₀`, of genus `g(M) = g`, and the
member has genus `g`. -/
theorem genus_limit [T.Loopless] [Fintype E(T)] (hM : M.IsFD g)
  (hg : M₀.graph.genus = M.graph.genus)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit) :
    N.limit.graph.genus = N.datum.graph.genus := by
  rw [f.toGraphIso.genus_eq, hg, hM.2.2, hN.1.2.1]

/-- `f` sends a vertex above `x` to a vertex above `τ(x)`. -/
theorem vertexMap_vertexEquiv [(T.contract {t.val}).Loopless] (N : CompatibleMember L M₀)
  (f : M₀.Iso N.limit)
    (A₀ : V(M₀.graph)) :
    N.limit.toDTMorphism.vertexMap (f.toGraphIso.vertexEquiv A₀) =
      f.tree.vertexEquiv (M₀.toDTMorphism.vertexMap A₀) := rfl

/-- `f` keeps the non-dangling valency. -/
theorem ndDegree_vertexEquiv [(T.contract {t.val}).Loopless] (N : CompatibleMember L M₀)
  (f : M₀.Iso N.limit)
    (A₀ : V(M₀.graph)) :
    N.limit.graph.ndDegree (f.toGraphIso.vertexEquiv A₀).val = M₀.graph.ndDegree A₀.val := by
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  rw [ndDegree, ndDegree, ← degree_eq_incidenceCount, ← degree_eq_incidenceCount,
    f.toGraphIso.degree_deleteDangling M₀.connected_graph]

/-- `f` keeps danglingness of vertices. -/
theorem isDanglingVertex_vertexEquiv_iff [(T.contract {t.val}).Loopless] (N : CompatibleMember L M₀)
  (f : M₀.Iso N.limit)
    (A₀ : V(M₀.graph)) :
    N.limit.graph.IsDanglingVertex (f.toGraphIso.vertexEquiv A₀).val ↔
      M₀.graph.IsDanglingVertex A₀.val := by
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  exact f.toGraphIso.isDanglingVertex_vertexEquiv_iff M₀.connected_graph A₀

/-- The picture of `N` above `A₀` through `f` is the graph `nd G^q_{f(A₀)}` of §6.5: it has
`P.length` edges and `P.length + 1` vertices. -/
theorem HasPictureVia.ncard_ndFibre {N : CompatibleMember L M₀} {f : M₀.Iso N.limit}
    {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) :
    (E(ndFibre N.limit N.datum (f.toGraphIso.vertexEquiv A₀))).ncard = P.length ∧
      (V(ndFibre N.limit N.datum (f.toGraphIso.vertexEquiv A₀))).ncard = P.length + 1 := by
  classical
  obtain ⟨B, e, hB, he, hBr, her, -⟩ := hP
  set A' := f.toGraphIso.vertexEquiv A₀
  have hV : V(ndFibre N.limit N.datum A') = Subtype.val '' Set.range B := by
    ext A
    constructor
    · rintro ⟨hd, hA, hc⟩
      exact ⟨⟨A, hA⟩, (hBr ⟨A, hA⟩).mpr ⟨hc, hd⟩, rfl⟩
    · rintro ⟨A, hAr, rfl⟩
      obtain ⟨hc, hd⟩ := (hBr A).mp hAr
      exact ⟨hd, A.prop, hc⟩
  have hE : E(ndFibre N.limit N.datum A') = Subtype.val '' Set.range e := by
    ext x
    rw [edge_mem_iff_exists_isLink]
    constructor
    · rintro ⟨a, b, ⟨⟨hxF, hl⟩, ha, hb⟩⟩
      obtain ⟨hlG, hxd, -, -⟩ := deleteDangling_isLink.mp hl
      refine ⟨⟨x, hlG.edge_mem⟩, (her _).mpr ⟨⟨hxF, ⟨a, ha.2.1⟩, hlG.inc_left, ha.2.2⟩, hxd⟩, rfl⟩
    · rintro ⟨x, hxr, rfl⟩
      obtain ⟨⟨hx1, b, hinc, hc⟩, hxd⟩ := (her x).mp hxr
      obtain ⟨y, hl⟩ := hinc
      have hyV : y ∈ V(N.datum.graph) := hl.right_mem
      have hxe : x.val ∈ E(N.datum.graph.deleteDangling) := by
        rw [edgeSet_deleteDangling]; exact ⟨x.prop, hxd⟩
      have hcy : ContractsTo N.limit N.datum ⟨y, hyV⟩ A' := by
        rw [N.isLimit.contractsTo_iff_below_eq] at hc ⊢
        rw [← hc]
        exact (N.isLimit.below_eq_of_contractLink ⟨x.val, hx1, hl⟩).symm
      refine ⟨b.val, y, ⟨⟨hx1, deleteDangling_isLink.mpr ⟨hl, hxd,
        not_isDanglingVertex_of_inc hxe hl.inc_left,
        not_isDanglingVertex_of_inc hxe hl.inc_right⟩⟩,
        ⟨not_isDanglingVertex_of_inc hxe hl.inc_left, b.prop, hc⟩,
        ⟨not_isDanglingVertex_of_inc hxe hl.inc_right, hyV, hcy⟩⟩⟩
  rw [hV, hE, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_range_of_injective hB,
    Set.ncard_range_of_injective he]
  simp

/-- A vertex `A'` of the member's limit that contains a non-dangling edge above `t₁` is
non-dangling (Lemma 65) and lies above the contracted vertex. -/
theorem of_mem_edgesAboveInto (N : CompatibleMember L M₀)
    (hgN : N.limit.graph.genus = N.datum.graph.genus) {A' : V(N.limit.graph)}
    {e : E(N.datum.graph)} (he : e ∈ N.edgesAboveInto A')
    (hnd : ¬ N.datum.graph.IsDanglingEdge e.val)
    {x : V(N.tree)} (hx : N.tree.Inc N.edge.val x.val) :
    ¬ N.limit.graph.IsDanglingVertex A'.val ∧
      N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
  obtain ⟨he1, B, hBi, hBc⟩ := he
  have hee : e.val ∈ E(N.datum.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]; exact ⟨e.prop, hnd⟩
  have hBnd := not_isDanglingVertex_of_inc hee hBi
  refine ⟨fun hA ↦ hBnd ((N.isLimit.isDanglingVertex_iff hgN A').mp hA B hBc), ?_⟩
  have hBt : N.tree.Inc N.edge.val B.val.1.val := by
    have := (N.datum.graph_inc.mp hBi).1
    rwa [show e.val.1 = N.edge from he1] at this
  change A'.val.1 = _
  rw [← hBc.1]
  apply Subtype.ext
  rw [contractVertex_val, contractVertex_val]
  obtain ⟨w, hw⟩ := hx
  rcases hBt.eq_or_eq_of_isLink hw with h' | h'
  · rw [h']
  · rw [h']
    exact (mk_eq_mk_of_isLink (Set.mem_singleton _) hw).symm

/-- DV19, §6.2, L2758–2765 (Lemma 84 with L2762): the determinant of a member is `σ` over the edges
above its contracted edge `t₁`, for `c` the row of `adj A_M` of `t`, which is common to all
members (`CompatibleAt.adjugate_eq`). -/
theorem det_eq_sigma [T.Loopless] (N : CompatibleMember L M₀)
    (hg : M₀.graph.genus = M.graph.genus) (hgN : N.limit.graph.genus = N.datum.graph.genus) :
    N.labelling.matrix.det = N.labelling.sigma (L.matrix.adjugate (L.tree t))
      {e | N.datum.toDTMorphism.edgeMap e = N.edge} := by
  have h1 := N.labelling.sigma_adjugate (N.labelling.tree N.edge) (N.labelling.tree N.edge)
  simp only [↓reduceIte, Equiv.symm_apply_apply] at h1
  rw [N.compatibleAt.adjugate_eq hg hgN, h1]

/-- DV19, L2924–2933: `σ` over the edges above the contracted edge `t₁` of a member is the sum,
over the vertices `A'` of its limit, of `σ` over the edges above `t₁` inside `A'`. Each such edge
has both ends in one vertex of the limit. -/
theorem sigma_eq_finsum_edgesAboveInto (N : CompatibleMember L M₀) (c : Fin m → ℝ) :
    N.labelling.sigma c {e | N.datum.toDTMorphism.edgeMap e = N.edge} =
      ∑ᶠ A' : V(N.limit.graph), N.labelling.sigma c (N.edgesAboveInto A') := by
  classical
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.tree.contract {N.edge.val}) := N.limit.finite_vertexSet.to_subtype
  have : Finite V(N.limit.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  set F : E(N.datum.graph) → ℝ := fun e ↦ ∑ᶠ (h : E(combinatorialType N.datum.graph))
    (_ : e.val ∈ h.val), c (N.labelling.source h) / N.datum.toDTMorphism.edgeIndex e with hF
  have hσ : ∀ J, N.labelling.sigma c J = ∑ᶠ e ∈ J, F e := fun J ↦ rfl
  simp only [hσ]
  have hdisj : Pairwise (Function.onFun Disjoint fun A' : V(N.limit.graph) ↦
      N.edgesAboveInto A') := by
    intro A₁ A₂ hne
    refine Set.disjoint_left.mpr fun e ⟨he1, B₁, hi1, hc1⟩ ⟨_, B₂, hi2, hc2⟩ ↦ hne ?_
    rw [N.isLimit.contractsTo_iff_below_eq] at hc1 hc2
    obtain ⟨w, hw⟩ := hi1
    apply Subtype.ext
    rw [← hc1, ← hc2]
    rcases hi2.eq_or_eq_of_isLink hw with h2 | h2
    · rw [h2]
    · rw [h2]
      exact N.isLimit.below_eq_of_contractLink ⟨e.val, he1, hw⟩
  have hU : {e : E(N.datum.graph) | N.datum.toDTMorphism.edgeMap e = N.edge} =
      ⋃ A' : V(N.limit.graph), N.edgesAboveInto A' := by
    ext e
    rw [Set.mem_iUnion]
    constructor
    · intro he
      obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet e.prop
      exact ⟨⟨N.isLimit.below a, by rw [vertexSet_graph]; trivial⟩, he, ⟨a, hab.left_mem⟩,
        hab.inc_left, (N.isLimit.contractsTo_iff_below_eq _ _).mpr rfl⟩
    · rintro ⟨A', he, -⟩
      exact he
  rw [hU, finsum_mem_iUnion hdisj fun _ ↦ Set.toFinite _]

/-- DV19, L2924–2933: `σ` over the edges above `t₁` inside a vertex `A'` of `G^(q)₀`, when the
non-dangling ones are listed injectively by `e`, with sizes and `H`-labels given. The dangling
edges lie in no edge of `H` and contribute `0`. -/
theorem sigma_edgesAboveInto_eq (N : CompatibleMember L M₀) (A' : V(N.limit.graph))
    {n : ℕ} (e : Fin n → E(N.datum.graph)) (he : Function.Injective e)
    (hrange : ∀ x, x ∈ Set.range e ↔ x ∈ N.edgesAboveInto A' ∧
      ¬ N.datum.graph.IsDanglingEdge x.val)
    (size : Fin n → ℕ) (hsize : ∀ i, N.datum.edgeIndex (e i) = size i) (label : Fin n → Fin m)
    (hlabel : ∀ i, ∃ h : E(combinatorialType N.datum.graph), (e i).val ∈ h.val ∧
      N.labelling.source h = label i) (c : Fin m → ℝ) :
    N.labelling.sigma c (N.edgesAboveInto A') = ∑ i, c (label i) / size i := by
  classical
  set F : E(N.datum.graph) → ℝ := fun x ↦ ∑ᶠ (h : E(combinatorialType N.datum.graph))
    (_ : x.val ∈ h.val), c (N.labelling.source h) / N.datum.toDTMorphism.edgeIndex x with hF
  have hfalse : ∀ {p : Prop} (g : p → ℝ), ¬ p → ∑ᶠ hp : p, g hp = 0 := fun g hp ↦ by
    have := isEmpty_Prop.mpr hp
    exact finsum_of_isEmpty g
  -- A dangling edge lies in no edge of `H`.
  have hdang : ∀ x, N.datum.graph.IsDanglingEdge x.val → F x = 0 := fun x hx ↦
    finsum_eq_zero_of_forall_eq_zero fun h ↦ hfalse _ fun hxh ↦
      not_isDanglingEdge_of_mem (mem_edgeSet_deleteDangling_of_mem hxh) hx
  -- At `e i` the only edge of `H` is the chain of `e i`.
  have hval : ∀ i, F (e i) = c (label i) / size i := fun i ↦ by
    obtain ⟨h₀, h₀e, h₀l⟩ := hlabel i
    rw [hF]
    dsimp only
    rw [finsum_eq_single _ h₀ fun h hh ↦ hfalse _ fun hxh ↦
      hh (Subtype.ext ((val_eq_chain_of_mem hxh).trans (val_eq_chain_of_mem h₀e).symm)),
      finsum_eq_if]
    simp only [h₀e, ↓reduceIte, h₀l]
    congr 2
    exact_mod_cast hsize i
  have hJ : ∀ x, (∑ᶠ (_ : x ∈ N.edgesAboveInto A'), F x) = ∑ᶠ (_ : x ∈ Set.range e), F x := by
    intro x
    rw [finsum_eq_if, finsum_eq_if]
    by_cases hx : x ∈ Set.range e
    · simp only [hx, ((hrange x).mp hx).1, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      split_ifs with hxJ
      · exact hdang x (by_contra fun hnd ↦ hx ((hrange x).mpr ⟨hxJ, hnd⟩))
      · rfl
  unfold Labelling.sigma
  rw [finsum_congr hJ, finsum_mem_range he, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ hval i

/-- DV19, L2924–2933: the picture determines the contribution of `A₀`. If `N` has the picture `P`
above `A₀`, then for the isomorphism `f` of limits it comes with, `σ` of `N` over the edges above
`t₁` inside `f(A₀)` is the contribution of `P`. -/
theorem HasPictureVia.sigma_eq {N : CompatibleMember L M₀} {f : M₀.Iso N.limit}
    {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P) (c : Fin m → ℝ) :
    N.labelling.sigma c (N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀)) = P.contribution c := by
  obtain ⟨B, e, -, he, -, hrange, -, -, hsize, hlabel, -⟩ := hP
  exact N.sigma_edgesAboveInto_eq _ e he hrange P.edgeSize hsize P.edgeLabel hlabel c

/-- DV19, L2924–2933: the picture determines the contribution of `A₀`. If `N` has the picture `P`
above `A₀`, then for the isomorphism `f` of limits it comes with, `σ` of `N` over the edges above
`t₁` inside `f(A₀)` is the contribution of `P`. -/
theorem HasPicture.exists_sigma_eq {N : CompatibleMember L M₀} {A₀ : V(M₀.graph)}
    {P : LocalPicture M₀ A₀ m} (hP : N.HasPicture A₀ P) (c : Fin m → ℝ) :
    ∃ f : M₀.Iso N.limit, CompatibleVia L N.labelling f ∧
      N.labelling.sigma c (N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀)) =
        P.contribution c := by
  obtain ⟨f, hf, hP⟩ := hP
  exact ⟨f, hf, hP.sigma_eq c⟩

end CompatibleMember

end GluingDatum

/-! ### Sanity examples -/

section Examples

open GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {M₀ : GluingDatum (T.contract {t.val}) d}
  {A₀ : V(M₀.graph)}

/-- Degenerate: `ndG^q_{A₀}` a single vertex `B_0 = A₀`, as in case {aux-r0-nd2} with `α`, `β` on
the same side. It contributes nothing. -/
example (c : Fin 3 → ℝ) :
    (⟨0, fun _ ↦ 2, Fin.elim0, Fin.elim0, fun _ ↦ 0⟩ : LocalPicture M₀ A₀ 3).contribution c = 0 :=
  LocalPicture.contribution_of_length_eq_zero _ rfl c

/-- One edge `e'` of size 2 in the edge of `H` labelled `1`, as for `M^(3)` in case
{w2-r2-nd3-M-11}: the contribution is `c(e')/2`. -/
example (c : Fin 3 → ℝ) :
    (⟨1, fun _ ↦ 2, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 0⟩ : LocalPicture M₀ A₀ 3).contribution c =
      c 1 / 2 := by
  simp [LocalPicture.contribution]

/-- `edgeData` of a one-edge picture. -/
example : (⟨1, fun _ ↦ 2, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 0⟩ : LocalPicture M₀ A₀ 3).edgeData =
    {(2, 1)} := by
  simp [LocalPicture.edgeData]

/-- `edgesAt` of a one-edge picture: the edge is at both ends. -/
example : (⟨1, fun _ ↦ 2, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 0⟩ : LocalPicture M₀ A₀ 3).edgesAt 0 =
    {(2, 1)} := by
  simp [LocalPicture.edgesAt]
  rfl

/-- Degenerate: a one-vertex picture has no edge at its vertex. -/
example : (⟨0, fun _ ↦ 2, Fin.elim0, Fin.elim0, fun _ ↦ 0⟩ : LocalPicture M₀ A₀ 3).edgesAt 0 =
    0 :=
  LocalPicture.edgesAt_of_length_eq_zero _ rfl 0

end Examples

end DV19
