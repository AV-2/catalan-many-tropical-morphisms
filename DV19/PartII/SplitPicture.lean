/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W2Members
public import DV19.PartII.Setup

/-!
# The Type of a member, read off its picture (Var26, §5.1)

Var26, §5.1 (L1229–1234): a member of `P*(M₀)` at a non-trivalent limit resolves the 4-valent
vertex `A` into the two ends `A₁, A₂` of the edge `h₁` of its `H` above the contracted edge, and
its Type is which edges of `G₀` at `A` sit at which end. In each case of §5.2–§5.4 the member is
given by a picture at `A` (`DV19.GluingDatum.CompatibleMember.HasPictureVia`): a path
`B₀ – ⋯ – B_n` of non-dangling edges above the contracted edge, with the edges of `G₀` at `A`
attached to its vertices. The two vertices with three non-dangling edges (path edges and attached
edges) are `A₁` and `A₂`, and the path between them is `h₁`. This file reads the Type off the
picture, once for all the cases (`Constructions/V4`, `V3`, `V2` apply it).

## Main statements

* `DV19.GluingDatum.CompatibleMember.hasSplitVia_of_hasPictureVia`: if the vertices `i₀ < i₁` of
  a picture have three non-dangling edges each and nothing is attached strictly between them, the
  member resolves `A` with the edges attached at or before `i₀` at one end.
* `DV19.GluingDatum.CompatibleMember.AttachesVia.eq`: the vertex at which an edge of `G₀` at `A₀`
  arrives is unique (in a picture, `B_(attach x)`).
* `DV19.GluingDatum.CompatibleMember.HasPictureVia.inc_cases`,
  `DV19.GluingDatum.CompatibleMember.HasPictureVia.ndDegree_eq`: the non-dangling edges at a
  vertex `B_a` of a picture are the path edges at `B_a` and the edges attached to it.

The proof: the inner vertices of the segment from `B_{i₀}` to `B_{i₁}` are divalent in `G̃` and its
ends are not, so the segment is a chain, an edge `h₁` of `H` above the contracted edge. A walk
through non-dangling edges above the contracted edge stays among the `B_a` and moves along the
path, so outside `h₁` it stays on one side of the segment.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace LocalPicture

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {M₀ : GluingDatum (T.contract {t.val}) d}
  {A₀ : V(M₀.graph)} {m : ℕ}

/-- An inner vertex `B_a` (`0 < a < n`) of a picture is on two edges of the path, `e_{a-1}` and
`e_a`. -/
theorem card_edgesAt_of_pos_of_lt (P : LocalPicture M₀ A₀ m) (a : Fin (P.length + 1))
    (h0 : 0 < a.val) (hn : a.val < P.length) : Multiset.card (P.edgesAt a) = 2 := by
  unfold edgesAt
  rw [Multiset.card_map, Finset.card_val, Finset.card_eq_two]
  refine ⟨⟨a.val - 1, by omega⟩, ⟨a.val, hn⟩, by simp [Fin.ext_iff]; omega, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  omega

end LocalPicture

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {L : M.Labelling m m}

namespace CompatibleMember

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The edge `(s, [j])` of `G^(q)` in `AttachesVia` and `HasPictureVia`, for any representative
`(s, [j])` of an edge `ε₀` of the limit, is the edge `N.isLimit.edgeOver ε₀` over `ε₀`. -/
theorem inc_edgeOver_of_forall (N : CompatibleMember L M₀)
    {ε₀ : Σ s : E(N.tree.contract {N.edge.val}), Quotient (N.limit.edgeRel s)}
    {X : Σ v : V(N.tree), Quotient (N.datum.vertexRel v)}
    (h : ∀ (s : E(N.tree.contract {N.edge.val})) (j : Fin d), ε₀ = ⟨s, Quotient.mk _ j⟩ →
      N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ X) :
    N.datum.graph.Inc (N.isLimit.edgeOver ε₀) X := by
  obtain ⟨s, c⟩ := ε₀
  obtain ⟨j, rfl⟩ := Quotient.exists_rep c
  exact h s j rfl

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The edge `x` of `G₀` at `A₀` arrives at `X` through the edge of `G^(q)` over `f(x)`. -/
theorem AttachesVia.inc_edgeOver {N : CompatibleMember L M₀} {f : M₀.Iso N.limit}
    {A₀ : V(M₀.graph)} {x : M₀.graph.ndEdges A₀.val} {X : V(N.datum.graph)}
    (hx : N.AttachesVia f x X) :
    N.datum.graph.Inc (N.isLimit.edgeOver (f.graphEdge x.val.val)) X.val := by
  obtain ⟨-, s, j, hs, hinc⟩ := hx
  rw [hs]
  exact hinc

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The vertex at which an edge `x` of `G₀` at `A₀` arrives is unique: any vertex over `f(A₀)`
that the edge over `f(x)` meets is it. In a picture, it is `B_(attach x)`. -/
theorem AttachesVia.eq {N : CompatibleMember L M₀} {f : M₀.Iso N.limit}
    {A₀ : V(M₀.graph)} {x : M₀.graph.ndEdges A₀.val} {X Y : V(N.datum.graph)}
    (hx : N.AttachesVia f x X)
    (hY : N.limit.ContractsTo N.datum Y (f.toGraphIso.vertexEquiv A₀))
    (hinc : ∀ (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
      f.graphEdge x.val.val = ⟨s, Quotient.mk _ j⟩ →
      N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ Y.val) : X = Y :=
  N.eq_of_inc_edgeOver _ hx.1 hY hx.inc_edgeOver (N.inc_edgeOver_of_forall hinc)

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The non-dangling edges of `G^(q)` at a vertex `B_a` of a picture through `f` at `A₀` are the
edges `e_j` of the path at `B_a` and the edges over the edges `f(x)` of the limit, for the edges
`x` of `G₀` at `A₀` attached to `B_a`. An edge above the contracted edge at `B_a` is an `e_j`.
Any other edge at `B_a` is over an edge of the limit at `f(A₀)`, non-dangling when the limit keeps
the genus, so `f` carries it back to an edge `x` of `G₀` at `A₀`; it meets `B_(attach x)`, and it
has only one end over `f(A₀)`. -/
theorem HasPictureVia.inc_cases {N : CompatibleMember L M₀} {f : M₀.Iso N.limit}
    {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hgN : N.limit.graph.genus = N.datum.graph.genus)
    {B : Fin (P.length + 1) → V(N.datum.graph)} {e : Fin P.length → E(N.datum.graph)}
    (hB : Function.Injective B)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (her : ∀ x, x ∈ Set.range e ↔ x ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge x.val)
    (hl : ∀ i, N.datum.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hatt : ∀ (x : M₀.graph.ndEdges A₀.val) (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
      f.graphEdge x.val.val = ⟨s, Quotient.mk _ j⟩ →
      N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ (B (P.attach x)).val)
    {a : Fin (P.length + 1)} {ε : E(N.datum.graph)} (hε : N.datum.graph.Inc ε.val (B a).val)
    (hnd : ¬ N.datum.graph.IsDanglingEdge ε.val) :
    (∃ j, (j.castSucc = a ∨ j.succ = a) ∧ ε = e j) ∨
      ∃ x, P.attach x = a ∧ ε.val = N.isLimit.edgeOver (f.graphEdge x.val.val) := by
  have hBa := ((hBr (B a)).mp ⟨a, rfl⟩).1
  by_cases h1 : ε.val.1 = N.edge
  · left
    obtain ⟨j, rfl⟩ := (her ε).mpr ⟨⟨h1, B a, hε, hBa⟩, hnd⟩
    refine ⟨j, ?_, rfl⟩
    rcases hε.eq_or_eq_of_isLink (hl j) with h | h
    · exact .inl (hB (Subtype.ext h)).symm
    · exact .inr (hB (Subtype.ext h)).symm
  · right
    obtain ⟨ε₀, hε₀⟩ := N.isLimit.exists_edgeOver_eq (e := ε.val) ⟨ε.prop, h1⟩
    -- `ε₀` is an edge of the limit at `f(A₀)`
    obtain ⟨Z, hZ⟩ := hε
    have hc : (N.datum.graph.contract (N.datum.edgesAbove N.edge)).IsLink (N.isLimit.edgeOver ε₀)
        (Quot.mk _ (B a).val) (Quot.mk _ Z) :=
      contract_isLink.mpr ⟨⟨_, _, hε₀ ▸ hZ, rfl, rfl⟩, (N.isLimit.edgeOver_mem ε₀).2⟩
    have hc₀ := (N.isLimit.isLink_contractBelow_iff ε₀ _ _).mpr hc
    rw [IsLimit.contractBelow_mk, (N.isLimit.contractsTo_iff_below_eq _ _).mp hBa] at hc₀
    -- carried back by `f` to an edge `x` of `G₀` at `A₀`
    set x₀ : E(M₀.graph) := f.toGraphIso.edgeEquiv.symm ⟨ε₀, N.limit.mem_edgeSet_graph' ε₀⟩
    have hfx : f.graphEdge x₀.val = ε₀ := by
      rw [← f.toGraphIso_edgeEquiv_apply, Equiv.apply_symm_apply]
    have hxA : M₀.graph.Inc x₀.val A₀.val := by
      rw [← f.toGraphIso.map_inc_iff, Equiv.apply_symm_apply]
      exact hc₀.inc_left
    have hxnd : ¬ M₀.graph.IsDanglingEdge x₀.val := by
      rw [← f.isDanglingEdge_graphEdge_iff, hfx, ← N.isLimit.isDanglingEdge_edgeOver_iff hgN,
        hε₀]
      exact hnd
    set x : M₀.graph.ndEdges A₀.val := ⟨x₀, hxA, hxnd⟩
    have hinc : N.datum.graph.Inc ε.val (B (P.attach x)).val := by
      have := N.inc_edgeOver_of_forall (hatt x)
      rwa [show x.val.val = x₀.val from rfl, hfx, hε₀] at this
    have hBx := ((hBr (B (P.attach x))).mp ⟨_, rfl⟩).1
    have hεe : N.datum.graph.Inc (N.isLimit.edgeOver ε₀) (B a).val := hε₀ ▸ hZ.inc_left
    refine ⟨x, (hB (N.eq_of_inc_edgeOver ε₀ hBa hBx hεe (hε₀ ▸ hinc))).symm, ?_⟩
    rw [show x.val.val = x₀.val from rfl, hfx, hε₀]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The non-dangling valency of a vertex `B_a` of a picture: the edges of the path at `B_a` and
the edges of `G₀` at `A₀` attached to it (`HasPictureVia.inc_cases`), different edges of `G₀`
giving different edges of `G^(q)`. -/
theorem HasPictureVia.ndDegree_eq {N : CompatibleMember L M₀} {f : M₀.Iso N.limit}
    {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hgN : N.limit.graph.genus = N.datum.graph.genus)
    {B : Fin (P.length + 1) → V(N.datum.graph)} {e : Fin P.length → E(N.datum.graph)}
    (hB : Function.Injective B) (he : Function.Injective e)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (her : ∀ x, x ∈ Set.range e ↔ x ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge x.val)
    (hl : ∀ i, N.datum.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hatt : ∀ (x : M₀.graph.ndEdges A₀.val) (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
      f.graphEdge x.val.val = ⟨s, Quotient.mk _ j⟩ →
      N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ (B (P.attach x)).val)
    (a : Fin (P.length + 1)) :
    N.datum.graph.ndDegree (B a).val =
      Multiset.card (P.edgesAt a) + Nat.card {x // P.attach x = a} := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  set F : {j : Fin P.length // j.castSucc = a ∨ j.succ = a} ⊕ {x // P.attach x = a} →
      E(N.datum.graph) := Sum.elim (fun j ↦ e j.val)
    (fun x ↦ ⟨N.isLimit.edgeOver (f.graphEdge x.val.val.val), N.datum.mem_edgeSet_graph' _⟩)
  have he1 : ∀ j, (e j).val.1 = N.edge := fun j ↦ ((her (e j)).mp ⟨j, rfl⟩).1.1
  have hFinj : Function.Injective F := by
    rintro (j | x) (j' | x') h
    · exact congrArg Sum.inl (Subtype.ext (he h))
    · have h' : (e j.val).val = N.isLimit.edgeOver _ := congrArg Subtype.val h
      exact absurd (show (e j.val).val.1 = N.edge from he1 _) (h' ▸ (N.isLimit.edgeOver_mem _).2)
    · have h' : N.isLimit.edgeOver _ = (e j'.val).val := congrArg Subtype.val h
      exact absurd (show (e j'.val).val.1 = N.edge from he1 _) (h' ▸ (N.isLimit.edgeOver_mem _).2)
    · have h' : N.isLimit.edgeOver _ = N.isLimit.edgeOver _ := congrArg Subtype.val h
      have h'' := f.graphEdge_bijective.1 (N.isLimit.edgeOver_injective h')
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext (Subtype.ext h'')))
  have hrange : N.datum.graph.ndEdges (B a).val = Set.range F := by
    ext ε
    constructor
    · rintro ⟨hε, hnd⟩
      rcases HasPictureVia.inc_cases hgN hB hBr her hl hatt hε hnd with ⟨j, hj, rfl⟩ |
        ⟨x, hx, hεx⟩
      · exact ⟨.inl ⟨j, hj⟩, rfl⟩
      · exact ⟨.inr ⟨x, hx⟩, Subtype.ext hεx.symm⟩
    · rintro ⟨j | x, rfl⟩
      · obtain ⟨j, hj⟩ := j
        refine ⟨?_, ((her (e j)).mp ⟨_, rfl⟩).2⟩
        change N.datum.graph.Inc (e j).val (B a).val
        rcases hj with rfl | rfl
        · exact (hl j).inc_left
        · exact (hl j).inc_right
      · refine ⟨?_, ?_⟩
        · have := N.inc_edgeOver_of_forall (hatt x.val)
          rwa [x.prop] at this
        · change ¬ N.datum.graph.IsDanglingEdge (N.isLimit.edgeOver _)
          rw [N.isLimit.isDanglingEdge_edgeOver_iff hgN, f.isDanglingEdge_graphEdge_iff]
          exact x.val.prop.2
  rw [ndDegree_eq_ncard_ndEdges, hrange, Set.ncard_range_of_injective hFinj, Nat.card_sum,
    Nat.card_eq_fintype_card (α := {j : Fin P.length // _}), Fintype.card_subtype,
    LocalPicture.edgesAt, Multiset.card_map, Finset.card_val]

omit [(T.contract {t.val}).Loopless] in
/-- Var26, §5.1 (L1194, L1229–1234). Let `N ∈ P*(M₀)` have the picture `P` at the 4-valent vertex
`A` through `f`, and let the vertices `B_{i₀}`, `B_{i₁}` (`i₀ < i₁`) of the picture each carry
three non-dangling edges of `G^(q)`: their edges in the path (`P.edgesAt`) and the edges of `G₀`
at `A` attached to them (`P.attach`). If nothing is attached strictly between them, the path from
`B_{i₀}` to `B_{i₁}` is the edge `h₁` of `H(N)` above the contracted edge (its inner vertices are
divalent), and removing it leaves the vertices at or before `i₀` on one side and those at or after
`i₁` on the other. So `N` resolves `A` with the edges attached at or before `i₀` at one end. -/
theorem hasSplitVia_of_hasPictureVia (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    {A : V(M₀.graph)} (N : CompatibleMember L M₀)
    (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit) (P : LocalPicture M₀ A m)
    (hP : N.HasPictureVia f A P) (i₀ i₁ : Fin (P.length + 1)) (hlt : i₀ < i₁)
    (h₀ : Multiset.card (P.edgesAt i₀) + Nat.card {x // P.attach x = i₀} = 3)
    (h₁ : Multiset.card (P.edgesAt i₁) + Nat.card {x // P.attach x = i₁} = 3)
    (hmid : ∀ x, P.attach x ≤ i₀ ∨ i₁ ≤ P.attach x) :
    N.HasSplitVia f A {x | P.attach x ≤ i₀} := by
  classical
  obtain ⟨B, e, hB, he, hBr, her, hl, -, -, -, hatt⟩ := hP
  have hgN := N.genus_limit hM hg hN f
  have hG2 : 2 ≤ N.datum.graph.genus := by
    rw [hN.1.2.1, ← hM.2.2]
    exact hM.two_le_genus
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  rw [Fin.lt_def] at hlt
  have hi₁ := i₁.isLt
  -- the valencies in `G̃` of the vertices of the picture
  have hdeg : ∀ a, N.datum.graph.deleteDangling.degree (B a).val =
      Multiset.card (P.edgesAt a) + Nat.card {x // P.attach x = a} := fun a ↦ by
    rw [degree_eq_incidenceCount]
    exact HasPictureVia.ndDegree_eq hgN hB he hBr her hl hatt a
  have hinner : ∀ a : Fin (P.length + 1), i₀.val < a.val → a.val < i₁.val →
      N.datum.graph.deleteDangling.degree (B a).val = 2 := fun a ha₀ ha₁ ↦ by
    have : IsEmpty {x // P.attach x = a} := ⟨fun ⟨x, hx⟩ ↦ by
      rcases hmid x with h' | h' <;> rw [hx, Fin.le_def] at h' <;> omega⟩
    rw [hdeg, Nat.card_of_isEmpty, P.card_edgesAt_of_pos_of_lt a (by omega) (by omega)]
  have hend : ∀ a : Fin (P.length + 1), (a.val = i₀.val ∨ a.val = i₁.val) →
      N.datum.graph.deleteDangling.degree (B a).val ≠ 2 := by
    rintro a (ha | ha) <;> obtain rfl := Fin.ext ha <;> rw [hdeg] <;> omega
  have he1 : ∀ j, (e j).val.1 = N.edge := fun j ↦ ((her (e j)).mp ⟨j, rfl⟩).1.1
  have hend' : ∀ j, ¬ N.datum.graph.IsDanglingEdge (e j).val := fun j ↦
    ((her (e j)).mp ⟨j, rfl⟩).2
  have hed : ∀ j, (e j).val ∈ E(N.datum.graph.deleteDangling) := fun j ↦ by
    rw [edgeSet_deleteDangling]
    exact ⟨(e j).prop, hend' j⟩
  -- the segment of the path from `B_{i₀}` to `B_{i₁}` is a chain
  set j₀ : Fin P.length := ⟨i₀.val, by omega⟩
  have hseg : ∀ ε, ε ∈ chain N.datum.graph (e j₀).val ↔
      ∃ j : Fin P.length, i₀.val ≤ j.val ∧ j.val < i₁.val ∧ ε = (e j).val := by
    intro ε
    constructor
    · refine fun hε ↦ chain_subset_of_forall_chainStep (S := {ε | ∃ j : Fin P.length,
        i₀.val ≤ j.val ∧ j.val < i₁.val ∧ ε = (e j).val}) ?_ ⟨j₀, le_rfl, hlt, rfl⟩ hε
      rintro _ φ ⟨v, hv2, hεv, hφv⟩ ⟨j, hj₀, hj₁, rfl⟩
      obtain ⟨c, rfl, hc₀, hc₁⟩ : ∃ c : Fin (P.length + 1), v = (B c).val ∧ i₀.val ≤ c.val ∧
          c.val ≤ i₁.val := by
        rcases (deleteDangling_inc_iff.mp hεv).1.eq_or_eq_of_isLink (hl j) with h' | h'
        · exact ⟨_, h', by simp; omega, by simp; omega⟩
        · exact ⟨_, h', by simp; omega, by simp; omega⟩
      have hc₀' : i₀.val < c.val := lt_of_le_of_ne hc₀ fun h' ↦ hend c (.inl h'.symm) hv2
      have hc₁' : c.val < i₁.val := lt_of_le_of_ne hc₁ fun h' ↦ hend c (.inr h') hv2
      obtain ⟨hφinc, hφnd⟩ := deleteDangling_inc_iff.mp hφv
      rcases HasPictureVia.inc_cases (ε := ⟨φ, hφinc.edge_mem⟩) hgN hB hBr her hl hatt hφinc
        hφnd with ⟨j', hj', hφ⟩ | ⟨x, hx, -⟩
      · refine ⟨j', ?_, ?_, congrArg Subtype.val hφ⟩ <;>
          rcases hj' with h' | h' <;> rw [Fin.ext_iff] at h' <;> simp at h' <;> omega
      · exfalso
        rcases hmid x with h' | h' <;> rw [hx, Fin.le_def] at h' <;> omega
    · rintro ⟨j, hj₀, hj₁, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k, j.val = i₀.val + k := ⟨j.val - i₀.val, by omega⟩
      induction k generalizing j with
      | zero =>
        rw [show j = j₀ from Fin.ext hk]
        exact mem_chain_self (hed j₀)
      | succ k ih =>
        set j' : Fin P.length := ⟨i₀.val + k, by omega⟩
        have hjj : j'.succ = j.castSucc := Fin.ext (by simp [j']; omega)
        refine mem_chain_of_inc_of_mem (hinner j.castSucc (by simp; omega) (by simp; omega))
          (ih j' (by simp [j']) (by simp [j']; omega) rfl)
          (deleteDangling_inc_iff.mpr ⟨hjj ▸ (hl j').inc_right, hend' j'⟩)
          (deleteDangling_inc_iff.mpr ⟨(hl j).inc_left, hend' j⟩)
  set c₁ : E(combinatorialType N.datum.graph) :=
    ⟨chain N.datum.graph (e j₀).val,
      chain_mem_edgeSet_combinatorialType N.datum.connected_graph hG2 (hed j₀)⟩
  have hsub : c₁.val ⊆ N.datum.edgesAbove N.edge := fun ε hε ↦ by
    obtain ⟨j, -, -, rfl⟩ := (hseg ε).mp hε
    exact he1 j
  -- the edges of the path outside the segment
  set R := {ε : Σ s : E(N.tree), Quotient (N.datum.edgeRel s) | ε.1 = N.edge ∧
    ¬ N.datum.graph.IsDanglingEdge ε ∧ ε ∉ c₁.val}
  have hR : ∀ j : Fin P.length, (e j).val ∈ R ↔ (j.val < i₀.val ∨ i₁.val ≤ j.val) := by
    intro j
    refine ⟨fun hj ↦ ?_, fun hj ↦ ⟨he1 j, hend' j, fun hm ↦ ?_⟩⟩
    · obtain ⟨-, -, hj⟩ := hj
      by_contra hc
      exact hj ((hseg _).mpr ⟨j, by omega, by omega, rfl⟩)
    · obtain ⟨j', hj₀, hj₁, hjj⟩ := (hseg _).mp hm
      obtain rfl := he (Subtype.ext hjj)
      omega
  -- a walk outside the segment stays on one side
  have hside : ∀ a b : Fin (P.length + 1),
      (N.datum.graph.restrict R).Reachable (B a).val (B b).val →
        (a.val ≤ i₀.val ↔ b.val ≤ i₀.val) := by
    intro a b hab
    have hcl : ∀ ε u v, (N.datum.graph.restrict R).IsLink ε u v →
        u ∈ {v | ∃ c : Fin (P.length + 1), v = (B c).val ∧ (c.val ≤ i₀.val ↔ a.val ≤ i₀.val)} →
        v ∈ {v | ∃ c : Fin (P.length + 1), v = (B c).val ∧
          (c.val ≤ i₀.val ↔ a.val ≤ i₀.val)} := by
      rintro ε u v ⟨hεR, huv⟩ ⟨c, rfl, hc⟩
      obtain ⟨j, hj⟩ := (her ⟨ε, huv.edge_mem⟩).mpr
        ⟨⟨hεR.1, B c, huv.inc_left, ((hBr (B c)).mp ⟨c, rfl⟩).1⟩, hεR.2.1⟩
      have hjR := (hR j).mp (by rw [hj]; exact hεR)
      have hl' := hl j
      rw [hj] at hl'
      rcases huv.eq_and_eq_or_eq_and_eq hl' with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
      · obtain rfl := hB (Subtype.ext h₁')
        refine ⟨j.succ, h₂', ?_⟩
        simp only [Fin.val_succ, Fin.val_castSucc] at hc ⊢
        omega
      · obtain rfl := hB (Subtype.ext h₁')
        refine ⟨j.castSucc, h₂', ?_⟩
        simp only [Fin.val_succ, Fin.val_castSucc] at hc ⊢
        omega
    obtain ⟨c, hc, hca⟩ := hab.mem_of_forall_isLink (show (B a).val ∈ {v | ∃ c : Fin (P.length + 1),
      v = (B c).val ∧ (c.val ≤ i₀.val ↔ a.val ≤ i₀.val)} from ⟨a, rfl, Iff.rfl⟩) hcl
    rw [hB (Subtype.ext hc)]
    exact hca.symm
  -- and walks along the path outside the segment join the vertices of each side
  have hrun : ∀ (c : Fin (P.length + 1)) (k : ℕ) (hk : c.val + k < P.length + 1),
      (∀ j : Fin P.length, c.val ≤ j.val → j.val < c.val + k →
        (j.val < i₀.val ∨ i₁.val ≤ j.val)) →
      (N.datum.graph.restrict R).Reachable (B c).val (B ⟨c.val + k, hk⟩).val := by
    intro c k
    induction k with
    | zero => exact fun _ _ ↦ Reachable.refl (N.datum.mem_vertexSet_graph _)
    | succ k ih =>
      intro hk hall
      set j : Fin P.length := ⟨c.val + k, by omega⟩
      have hjR := (hR j).mpr (hall j (by simp [j]) (by simp [j]))
      have hlink : (N.datum.graph.restrict R).IsLink (e j).val (B j.castSucc).val
          (B j.succ).val := ⟨hjR, hl j⟩
      refine (ih (by omega) fun j' h₁' h₂' ↦ hall j' h₁' (by omega)).trans ?_
      convert hlink.reachable using 3 <;> simp [j, Fin.ext_iff]; omega
  have hreach : ∀ a b : Fin (P.length + 1), (a ≤ i₀ ∨ i₁ ≤ a) → (b ≤ i₀ ∨ i₁ ≤ b) →
      ((N.datum.graph.restrict R).Reachable (B a).val (B b).val ↔ (a ≤ i₀ ↔ b ≤ i₀)) := by
    intro a b ha hb
    simp only [Fin.le_def] at ha hb ⊢
    refine ⟨hside a b, fun hab ↦ ?_⟩
    have key : ∀ a b : Fin (P.length + 1), a.val ≤ b.val → (a.val ≤ i₀.val ∨ i₁.val ≤ a.val) →
        (b.val ≤ i₀.val ∨ i₁.val ≤ b.val) → (a.val ≤ i₀.val ↔ b.val ≤ i₀.val) →
        (N.datum.graph.restrict R).Reachable (B a).val (B b).val := by
      intro a b hle ha hb hab
      have := hrun a (b.val - a.val) (by omega) fun j h₁' h₂' ↦ by omega
      exact (show (⟨a.val + (b.val - a.val), _⟩ : Fin (P.length + 1)) = b from
        Fin.ext (by simp; omega)) ▸ this
    rcases le_total a.val b.val with hle | hle
    · exact key a b hle ha hb hab
    · exact (key b a hle hb ha hab.symm).symm
  refine ⟨c₁, hsub, fun x y X Y hx hy ↦ ?_⟩
  obtain rfl := hx.eq ((hBr _).mp ⟨_, rfl⟩).1 (hatt x)
  obtain rfl := hy.eq ((hBr _).mp ⟨_, rfl⟩).1 (hatt y)
  exact (hreach _ _ (hmid x) (hmid y)).symm

end CompatibleMember

end GluingDatum

end DV19
