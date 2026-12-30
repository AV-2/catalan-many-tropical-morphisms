/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Relabel
public import DV19.Constructions.W4Force
public import DV19.Constructions.W2Pictures
public import DV19.Constructions.BranchIso

/-!
# The cells of a picture (Var26, §5, uniqueness of members)

Let a member `N` have the picture `P` (vertices `B k`, edges `e i`) above a vertex `A₀` of `G₀`
through `f`, and let `x y` be the ends of its contracted edge. Each sheet `j` of the class of
`f(A₀)` gives the vertices `[x, j]`, `[y, j]` and the edge `[t, j]` between them. The sheets fall
into *cells* by the pair (`[x, j]`, `[y, j]`): a picture vertex or a dangling vertex at each end.
The number of sheets in each cell is picture data:

* `[x, j] = B k`, `[y, j] = B k'`: the sheets of the picture edges between `B k` and `B k'`
  (`DV19.GluingDatum.CompatibleMember.card_cell_vertex_vertex`);
* `[x, j] = B k`, `[y, j]` dangling: the sheets of `B k` not on a picture edge.

These counts give the sheet permutation of the uniqueness of members.

## Main statements

* `DV19.GluingDatum.CompatibleMember.card_filter_vertex_eq`,
  `DV19.GluingDatum.CompatibleMember.card_filter_edge_eq`: sizes as numbers of sheets.
* `DV19.GluingDatum.CompatibleMember.card_cell_vertex_vertex`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace CompatibleMember

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {L : M.Labelling m m} {N : CompatibleMember L M₀}

open scoped Classical in
/-- The size of a vertex `B₀` of `G^(q)` over `x` is the number of sheets `j` with `[x, j] = B₀`;
no sheet gives `B₀` over another vertex. -/
theorem card_filter_vertex_eq (x : V(N.tree)) (B₀ : V(N.datum.graph)) :
    (Finset.univ.filter fun j : Fin d ↦
      (⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B₀).card =
      if B₀.val.1 = x then N.datum.vertexIndex B₀ else 0 := by
  obtain ⟨⟨x', c⟩, hm⟩ := B₀
  split_ifs with hx
  · change x' = x at hx
    subst hx
    rw [vertexIndex, ← Set.ncard_coe_finset]
    congr 1
    ext j
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Subtype.mk.injEq,
      Sigma.mk.injEq, heq_eq_eq, true_and]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h
    exact hx (congrArg (fun A : V(N.datum.graph) ↦ A.val.1) h).symm

open scoped Classical in
/-- The size of an edge `ε` of `G^(q)` above the contracted edge is the number of sheets `j` with
`[t, j] = ε`. -/
theorem card_filter_edge_eq (ε : E(N.datum.graph)) (hε : ε.val.1 = N.edge) :
    (Finset.univ.filter fun j : Fin d ↦
      (⟨⟨N.edge, Quotient.mk _ j⟩, N.datum.mem_edgeSet_graph' _⟩ : E(N.datum.graph)) = ε).card =
      N.datum.edgeIndex ε := by
  obtain ⟨⟨t', c⟩, hm⟩ := ε
  obtain rfl : t' = N.edge := hε
  rw [edgeIndex, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Subtype.mk.injEq,
    Sigma.mk.injEq, heq_eq_eq, true_and]

section Picture

variable [T.Loopless] [(T.contract {t.val}).Loopless] {f : M₀.Iso N.limit} {x y : V(N.tree)}
  {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m} {B : Fin (P.length + 1) → V(N.datum.graph)}
  {e : Fin P.length → E(N.datum.graph)}

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- A vertex `[x, j]` that is a picture vertex makes `[t, j]` an edge of the picture when `[y, j]`
is one too: both ends are non-dangling, so the edge is, and it lies above the contracted edge. -/
theorem exists_eq_sheet_edge (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (her : ∀ z, z ∈ Set.range e ↔ z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge z.val)
    {j : Fin d} {k k' : Fin (P.length + 1)}
    (hk : (⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k)
    (hk' : (⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k') :
    ∃ i, e i = ⟨⟨N.edge, Quotient.mk _ j⟩, N.datum.mem_edgeSet_graph' _⟩ := by
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  obtain ⟨hc, hnd⟩ := (hBr (B k)).mp ⟨k, rfl⟩
  have hnd' := ((hBr (B k')).mp ⟨k', rfl⟩).2
  rw [← hk] at hc hnd
  rw [← hk'] at hnd'
  have hlj := N.datum.isLink_mk hxy j
  have hndE := Graph.not_isDanglingEdge_of_isLink N.datum.connected_graph hlj hnd hnd'
  exact (her _).mpr ⟨⟨rfl, _, hlj.inc_left, hc⟩, hndE⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The ends of the edge `[t, j]` are `[x, j]` and `[y, j]`: if it is the picture edge `e i`,
these are `B i` and `B (i + 1)` in some order. -/
theorem sheet_eq_or_eq_of_edge_eq (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hl : ∀ i, N.datum.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    {j : Fin d} {i : Fin P.length}
    (hi : e i = ⟨⟨N.edge, Quotient.mk _ j⟩, N.datum.mem_edgeSet_graph' _⟩) :
    ((⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B i.castSucc ∧
      (⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B i.succ) ∨
    ((⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B i.succ ∧
      (⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) =
        B i.castSucc) := by
  have hlj := N.datum.isLink_mk hxy j
  have hli := hl i
  rw [hi] at hli
  rcases hlj.eq_and_eq_or_eq_and_eq hli with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨Subtype.ext h1, Subtype.ext h2⟩
  · exact .inr ⟨Subtype.ext h1, Subtype.ext h2⟩

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
open scoped Classical in
/-- The cell of the sheets `j` with `[x, j] = B k` and `[y, j] = B k'`: the sheets of the picture
edges between `B k` and `B k'`, when `B k` lies over `x` and `B k'` over `y`; empty otherwise. -/
theorem card_cell_vertex_vertex (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hB : Function.Injective B) (he : Function.Injective e)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (her : ∀ z, z ∈ Set.range e ↔ z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge z.val)
    (hl : ∀ i, N.datum.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (k k' : Fin (P.length + 1)) :
    (Finset.univ.filter fun j : Fin d ↦
      (⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k ∧
      (⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k').card =
      if (B k).val.1 = x ∧ (B k').val.1 = y then
        ∑ i ∈ Finset.univ.filter (fun i : Fin P.length ↦
          (i.castSucc = k ∧ i.succ = k') ∨ (i.succ = k ∧ i.castSucc = k')),
          N.datum.edgeIndex (e i)
      else 0 := by
  have hxy' : x ≠ y := fun h ↦ by
    have : N.tree.Loopless := N.datum.isTree.isForest.loopless
    exact hxy.ne (congrArg Subtype.val h)
  have he1 : ∀ i, (e i).val.1 = N.edge := fun i ↦ ((her (e i)).mp ⟨i, rfl⟩).1.1
  split_ifs with hs
  · obtain ⟨hkx, hky⟩ := hs
    set F : Finset (Fin P.length) := Finset.univ.filter fun i : Fin P.length ↦
      (i.castSucc = k ∧ i.succ = k') ∨ (i.succ = k ∧ i.castSucc = k')
    have hset : (Finset.univ.filter fun j : Fin d ↦
        (⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k ∧
        (⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k') =
        F.biUnion fun i ↦ Finset.univ.filter fun j : Fin d ↦
          (⟨⟨N.edge, Quotient.mk _ j⟩, N.datum.mem_edgeSet_graph' _⟩ : E(N.datum.graph)) = e i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, F]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨i, hi⟩ := exists_eq_sheet_edge hxy hBr her h1 h2
        refine ⟨i, ?_, hi.symm⟩
        rcases sheet_eq_or_eq_of_edge_eq hxy hl hi with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact .inl ⟨hB (h3.symm.trans h1), hB (h4.symm.trans h2)⟩
        · exact .inr ⟨hB (h3.symm.trans h1), hB (h4.symm.trans h2)⟩
      · rintro ⟨i, hi, hj⟩
        have hx1 : ∀ {a : Fin (P.length + 1)},
            (⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B a →
            (B a).val.1 = x := fun h ↦ by rw [← h]
        have hy1 : ∀ {a : Fin (P.length + 1)},
            (⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B a →
            (B a).val.1 = y := fun h ↦ by rw [← h]
        rcases sheet_eq_or_eq_of_edge_eq hxy hl hj.symm with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hi with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · rw [h5] at h3; rw [h6] at h4; exact ⟨h3, h4⟩
        · rw [h6] at h3; exact absurd ((hx1 h3).symm.trans hky) hxy'
        · rw [h6] at h3; exact absurd ((hx1 h3).symm.trans hky) hxy'
        · rw [h5] at h3; rw [h6] at h4; exact ⟨h3, h4⟩
    rw [hset, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i _ ↦ card_filter_edge_eq (e i) (he1 i)
    · intro i _ i' _ hii'
      refine Finset.disjoint_left.mpr fun j hj hj' ↦ hii' (he ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      exact hj.symm.trans hj'
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j - ⟨h1, h2⟩
    refine hs ⟨?_, ?_⟩
    · rw [← h1]
    · rw [← h2]

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- `[x, j]` and `[y, j]` contract to the same vertex of the limit: `[t, j]` joins them. -/
theorem contractsTo_sheet_iff (hxy : N.tree.IsLink N.edge.val x.val y.val) (j : Fin d)
    (A' : V(N.limit.graph)) :
    N.limit.ContractsTo N.datum ⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ A' ↔
      N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ A' := by
  rw [N.isLimit.contractsTo_iff_below_eq, N.isLimit.contractsTo_iff_below_eq,
    N.isLimit.below_eq_of_contractLink ⟨⟨N.edge, Quotient.mk _ j⟩, rfl,
      (N.datum.isLink_mk hxy j).symm⟩]

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
open scoped Classical in
/-- The sheets of a picture vertex `B k` over `x`: those with `[y, j]` dangling and those with
`[y, j]` a picture vertex `B k'`. -/
theorem card_cell_vertex_add (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hB : Function.Injective B)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val) (k : Fin (P.length + 1)) :
    (Finset.univ.filter fun j : Fin d ↦
      (⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k ∧
      N.datum.graph.IsDanglingVertex ⟨y, Quotient.mk _ j⟩).card +
    ∑ k', (Finset.univ.filter fun j : Fin d ↦
      (⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k ∧
      (⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k').card =
      if (B k).val.1 = x then N.datum.vertexIndex (B k) else 0 := by
  rw [← card_filter_vertex_eq x (B k), ← Finset.card_biUnion, ← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · rintro (⟨h1, -⟩ | ⟨k', h1, -⟩) <;> exact h1
    · intro h1
      by_cases hd : N.datum.graph.IsDanglingVertex ⟨y, Quotient.mk _ j⟩
      · exact .inl ⟨h1, hd⟩
      · have hc := ((hBr (B k)).mp ⟨k, rfl⟩).1
        rw [← h1, ← contractsTo_sheet_iff hxy] at hc
        obtain ⟨k', hk'⟩ := (hBr _).mpr ⟨hc, hd⟩
        exact .inr ⟨k', h1, hk'.symm⟩
  · refine Finset.disjoint_left.mpr fun j hj hj' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hj hj'
    obtain ⟨k', -, h2⟩ := hj'
    have := ((hBr (B k')).mp ⟨k', rfl⟩).2
    rw [← h2] at this
    exact this hj.2
  · intro k₁ _ k₂ _ hk
    refine Finset.disjoint_left.mpr fun j hj hj' ↦ hk (hB ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    exact hj.2.symm.trans hj'.2

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- A sheet of a non-dangling vertex of the limit has a non-dangling end: if `[x, j]` and
`[y, j]` were both dangling (singletons, by dangling-no-glue), the class of `j` would be `{j}`
and every vertex over it dangling. -/
theorem not_isDanglingVertex_and_isDanglingVertex (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (hdng : N.datum.toDTMorphism.DanglingNoGlue) {A' : V(N.limit.graph)}
    (hA' : ¬ N.limit.graph.IsDanglingVertex A'.val) {j : Fin d}
    (hj : N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ A')
    (hx : N.datum.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩) :
    ¬ N.datum.graph.IsDanglingVertex ⟨y, Quotient.mk _ j⟩ := by
  intro hy
  have hiso : ∀ a b, (N.datum.vertexRel x ⊔ N.datum.vertexRel y) a b → (a = j ↔ b = j) := by
    intro a b hab
    rw [Setoid.sup_eq_eqvGen] at hab
    induction hab with
    | rel a b h =>
      rcases h with h | h
      · exact ⟨fun ha ↦ by subst ha; exact N.datum.eq_of_vertexRel_of_isDanglingVertex hdng hx h,
          fun hb ↦ by
            subst hb
            exact N.datum.eq_of_vertexRel_of_isDanglingVertex hdng hx
              ((N.datum.vertexRel x).iseqv.symm h)⟩
      · exact ⟨fun ha ↦ by subst ha; exact N.datum.eq_of_vertexRel_of_isDanglingVertex hdng hy h,
          fun hb ↦ by
            subst hb
            exact N.datum.eq_of_vertexRel_of_isDanglingVertex hdng hy
              ((N.datum.vertexRel y).iseqv.symm h)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine hA' ((N.isLimit.isDanglingVertex_iff hgN A').mpr fun Bv hBv ↦ ?_)
  obtain ⟨⟨v, c⟩, hv⟩ := Bv
  obtain ⟨k, rfl⟩ := Quotient.exists_rep c
  have hb := ((N.isLimit.contractsTo_iff_below_eq _ _).mp hBv).trans
    ((N.isLimit.contractsTo_iff_below_eq _ _).mp hj).symm
  rw [IsLimit.below_mk, IsLimit.below_mk] at hb
  obtain ⟨hvx, hkj⟩ := Setoid.sigma_mk_eq_mk_iff.mp hb
  rw [hvx, N.isLimit.vertexRel_eq, iSup_contractVertex_eq_sup _ hxy] at hkj
  have hkj' : k = j := (hiso k j hkj).mpr rfl
  subst hkj'
  rcases (mk_eq_mk_iff_of_isLink hxy).mp (congrArg Subtype.val hvx) with h' | h'
  · obtain rfl : v = x := Subtype.ext h'
    exact hx
  · obtain rfl : v = y := Subtype.ext h'
    exact hy

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- Consecutive picture vertices lie over different ends of the contracted edge: the picture edge
between them lies above it. -/
theorem fst_succ_eq_iff (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (her : ∀ z, z ∈ Set.range e ↔ z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge z.val)
    (hl : ∀ i, N.datum.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (i : Fin P.length) : (B i.succ).val.1 = x ↔ ¬ (B i.castSucc).val.1 = x := by
  have : N.tree.Loopless := N.datum.isTree.isForest.loopless
  have hxy' : x ≠ y := fun h ↦ hxy.ne (congrArg Subtype.val h)
  have he1 : (e i).val.1 = N.edge := ((her (e i)).mp ⟨i, rfl⟩).1.1
  have hT := (N.datum.graph_isLink.mp (hl i)).1
  rw [he1] at hT
  rcases hT.eq_and_eq_or_eq_and_eq hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Subtype.ext h1, Subtype.ext h2]
    exact ⟨fun h ↦ absurd h.symm hxy', fun h ↦ absurd rfl h⟩
  · rw [Subtype.ext h1, Subtype.ext h2]
    exact ⟨fun _ ↦ hxy'.symm, fun _ ↦ rfl⟩

end Picture

/-- Two predicates on the vertices of a path that both alternate along it agree everywhere once
they agree at one vertex. -/
theorem iff_of_alternate {n : ℕ} {s s' : Fin (n + 1) → Prop}
    (hs : ∀ i : Fin n, s i.succ ↔ ¬ s i.castSucc) (hs' : ∀ i : Fin n, s' i.succ ↔ ¬ s' i.castSucc)
    {k₀ : Fin (n + 1)} (h₀ : s k₀ ↔ s' k₀) (k : Fin (n + 1)) : s k ↔ s' k := by
  have key : ∀ k : Fin (n + 1), (s k ↔ s' k) ↔ (s 0 ↔ s' 0) := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Iff.rfl
    | succ m ih =>
      have h1 := hs ⟨m, by omega⟩
      have h2 := hs' ⟨m, by omega⟩
      rw [show (⟨m + 1, hk⟩ : Fin (n + 1)) = (⟨m, by omega⟩ : Fin n).succ from rfl, h1, h2]
      exact not_iff_not.trans (ih (by omega))
  exact (key k).mpr ((key k₀).mp h₀)

section Picture'

variable [T.Loopless] [(T.contract {t.val}).Loopless] {f : M₀.Iso N.limit} {x y : V(N.tree)}
  {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m} {B : Fin (P.length + 1) → V(N.datum.graph)}
  {e : Fin P.length → E(N.datum.graph)}

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
open scoped Classical in
/-- Let `e₀` be an edge of `T₀` at `w₀` whose lift to the member is at `x`. The sheets `j` of a
picture vertex `B k` over `x` whose edge `[e₀, j]` is non-dangling correspond, by `f`, to the
sheets of the edges of `G₀` above `e₀` that the picture attaches to `B k`. -/
theorem card_cell_edge_nd (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (hB : Function.Injective B)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (hatt : ∀ (z : M₀.graph.ndEdges A₀.val) (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
      f.graphEdge z.val.val = ⟨s, Quotient.mk _ j⟩ →
      N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ (B (P.attach z)).val)
    {e₀ : E(T.contract {t.val})}
    (he₀ : N.tree.Inc (ofContractEdge (f.tree.edgeEquiv e₀)).val x.val)
    {k : Fin (P.length + 1)} (hkx : (B k).val.1 = x) :
    (Finset.univ.filter fun j : Fin d ↦
      (⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k ∧
      ¬ N.datum.graph.IsDanglingEdge
        ⟨ofContractEdge (f.tree.edgeEquiv e₀), Quotient.mk _ j⟩).card =
    (Finset.univ.filter fun i : Fin d ↦ ∃ z : M₀.graph.ndEdges A₀.val,
      z.val.val = ⟨e₀, Quotient.mk _ i⟩ ∧ P.attach z = k).card := by
  have : N.tree.Loopless := N.datum.isTree.isForest.loopless
  obtain ⟨far, hfar⟩ := he₀
  have hfx : far ≠ x.val := fun h ↦ hfar.ne h.symm
  have hcB := ((hBr (B k)).mp ⟨k, rfl⟩).1
  refine Finset.card_nbij' (fun j ↦ (f.edgePerm e₀).symm j) (fun i ↦ f.edgePerm e₀ i)
    (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ Equiv.apply_symm_apply _ _)
    (fun i _ ↦ Equiv.symm_apply_apply _ _)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
    obtain ⟨hjk, hnd⟩ := hj
    set i := (f.edgePerm e₀).symm j
    have hgi : f.graphEdge ⟨e₀, Quotient.mk _ i⟩ =
        ⟨f.tree.edgeEquiv e₀, Quotient.mk _ j⟩ := by
      rw [Iso.graphEdge_mk, Equiv.apply_symm_apply]
    have hnd₀ : ¬ N.limit.graph.IsDanglingEdge ⟨f.tree.edgeEquiv e₀, Quotient.mk _ j⟩ :=
      fun hd ↦ hnd ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mpr hd)
    have hndM : ¬ M₀.graph.IsDanglingEdge ⟨e₀, Quotient.mk _ i⟩ := fun hd ↦
      hnd₀ (hgi ▸ (f.isDanglingEdge_graphEdge_iff _).mpr hd)
    have hincX : N.datum.graph.Inc
        (N.isLimit.edgeOver ⟨f.tree.edgeEquiv e₀, Quotient.mk _ j⟩) (B k).val := by
      rw [← hjk]
      exact (N.datum.isLink_mk (v := x) (w := ⟨far, hfar.right_mem⟩) hfar j).inc_left
    have hinc₀ := N.isLimit.inc_of_inc_edgeOver hcB hincX
    set z₀ : E(M₀.graph) := ⟨⟨e₀, Quotient.mk _ i⟩, M₀.mem_edgeSet_graph' _⟩
    have hz₀ : M₀.graph.Inc z₀.val A₀.val := by
      refine (f.toGraphIso.map_inc_iff z₀ A₀).mp ?_
      rw [Iso.toGraphIso_edgeEquiv_apply]
      change N.limit.graph.Inc (f.graphEdge ⟨e₀, Quotient.mk _ i⟩) _
      rw [hgi]
      exact hinc₀
    refine ⟨⟨z₀, hz₀, hndM⟩, rfl, hB ?_⟩
    have hat := hatt ⟨z₀, hz₀, hndM⟩ (f.tree.edgeEquiv e₀) j hgi
    have hcA := ((hBr (B (P.attach ⟨z₀, hz₀, hndM⟩))).mp ⟨_, rfl⟩).1
    exact N.eq_of_inc_edgeOver ⟨f.tree.edgeEquiv e₀, Quotient.mk _ j⟩ hcA hcB hat hincX
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    obtain ⟨z, hz, hzk⟩ := hi
    set j := f.edgePerm e₀ i
    have hgz : f.graphEdge z.val.val = ⟨f.tree.edgeEquiv e₀, Quotient.mk _ j⟩ := by
      rw [hz, Iso.graphEdge_mk]
    have hat := hatt z _ _ hgz
    rw [hzk] at hat
    have hlj := N.datum.isLink_mk (v := x) (w := ⟨far, hfar.right_mem⟩) hfar j
    have hnd : ¬ N.datum.graph.IsDanglingEdge
        ⟨ofContractEdge (f.tree.edgeEquiv e₀), Quotient.mk _ j⟩ := by
      intro hd
      have h1 := (N.isLimit.isDanglingEdge_edgeOver_iff hgN
        ⟨f.tree.edgeEquiv e₀, Quotient.mk _ j⟩).mp hd
      change N.limit.graph.IsDanglingEdge ⟨f.tree.edgeEquiv e₀, Quotient.mk _ j⟩ at h1
      rw [← hgz, f.isDanglingEdge_graphEdge_iff] at h1
      exact z.prop.2 h1
    refine ⟨?_, hnd⟩
    rcases hat.eq_or_eq_of_isLink hlj with h1 | h1
    · exact (Subtype.ext h1).symm
    · exact absurd (hkx ▸ (congrArg Sigma.fst h1 : (B k).val.1 = ⟨far, hfar.right_mem⟩) :
        x = ⟨far, hfar.right_mem⟩) fun h ↦ hfx (congrArg Subtype.val h).symm

end Picture'

end CompatibleMember

end GluingDatum

end DV19
