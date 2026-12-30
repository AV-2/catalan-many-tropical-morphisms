/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.Cells

/-!
# Two members with one picture have the same cells (Var26, §5)

Label each sheet `j` of the class of `f(A₀)` by the indices `vx j`, `vy j` of `[x, j]` and `[y, j]`
in the picture (`none` for a dangling vertex). Two members with the same picture at `A₀`, whose
picture vertices lie over corresponding ends, have the same number of sheets with each label
(`DV19.GluingDatum.CompatibleMember.card_label_eq`): the cells of
`DV19.PartII.Cells` are picture data.

The labels are given by their specification (`hvx₁`, `hvx₂`), not defined here: the uniqueness of
members chooses them class by class.

## Main statements

* `DV19.GluingDatum.CompatibleMember.card_label_eq`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace CompatibleMember

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {L : M.Labelling m m} {N : CompatibleMember L M₀}
  {f : M₀.Iso N.limit} {x y : V(N.tree)} {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
  {B : Fin (P.length + 1) → V(N.datum.graph)} {e : Fin P.length → E(N.datum.graph)}
  {vx vy : Fin d → Option ℕ}

open scoped Classical in
/-- Both ends picture vertices: the cell of `B k`, `B k'`. -/
theorem filter_label_some_some
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (hvx₁ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ k : Fin (P.length + 1),
      (vx j = some k.val ↔ B k = ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩))
    (hvy₁ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ k : Fin (P.length + 1),
      (vy j = some k.val ↔ B k = ⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩))
    (k k' : Fin (P.length + 1)) :
    (Finset.univ.filter fun j : Fin d ↦
      N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
        (f.toGraphIso.vertexEquiv A₀) ∧ vx j = some k.val ∧ vy j = some k'.val) =
    Finset.univ.filter fun j : Fin d ↦
      (⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k ∧
      (⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k' := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hc, h1, h2⟩
    exact ⟨((hvx₁ j hc k).mp h1).symm, ((hvy₁ j hc k').mp h2).symm⟩
  · rintro ⟨h1, h2⟩
    have hc : N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
        (f.toGraphIso.vertexEquiv A₀) := by
      rw [h1]; exact ((hBr _).mp ⟨k, rfl⟩).1
    exact ⟨hc, (hvx₁ j hc k).mpr h1.symm, (hvy₁ j hc k').mpr h2.symm⟩

/-- A label `vy` that names only picture vertices is `none` exactly at a dangling `[y, j]`. -/
theorem label_eq_none_iff (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    {z : V(N.tree)} (hz : z = x ∨ z = y)
    (hv₁ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ k : Fin (P.length + 1),
      (vy j = some k.val ↔ B k = ⟨⟨z, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩))
    (hv₂ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ n, vy j = some n → n < P.length + 1)
    {j : Fin d}
    (hc : N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀)) :
    vy j = none ↔ N.datum.graph.IsDanglingVertex ⟨z, Quotient.mk _ j⟩ := by
  have hcz : N.limit.ContractsTo N.datum ⟨⟨z, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) := by
    rcases hz with rfl | rfl
    · exact hc
    · exact (contractsTo_sheet_iff hxy j _).mpr hc
  constructor
  · intro hn
    by_contra hnd
    obtain ⟨k, hk⟩ := (hBr _).mpr ⟨hcz, hnd⟩
    rw [(hv₁ j hc k).mpr hk] at hn
    exact absurd hn (Option.some_ne_none _)
  · intro hd
    by_contra hn
    obtain ⟨n, hn'⟩ := Option.ne_none_iff_exists'.mp hn
    have hk := (hv₁ j hc ⟨n, hv₂ j hc n hn'⟩).mp hn'
    exact ((hBr _).mp ⟨_, hk⟩).2 hd

open scoped Classical in
/-- A picture vertex over `x`, a dangling vertex over `y`. -/
theorem filter_label_some_none (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (hvx₁ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ k : Fin (P.length + 1),
      (vx j = some k.val ↔ B k = ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩))
    (hvy₁ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ k : Fin (P.length + 1),
      (vy j = some k.val ↔ B k = ⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩))
    (hvy₂ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ n, vy j = some n → n < P.length + 1)
    (k : Fin (P.length + 1)) :
    (Finset.univ.filter fun j : Fin d ↦
      N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) ∧
        vx j = some k.val ∧ vy j = none) =
    Finset.univ.filter fun j : Fin d ↦
      (⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k ∧
      N.datum.graph.IsDanglingVertex ⟨y, Quotient.mk _ j⟩ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hc, h1, h2⟩
    exact ⟨((hvx₁ j hc k).mp h1).symm,
      (label_eq_none_iff hxy hBr (.inr rfl) hvy₁ hvy₂ hc).mp h2⟩
  · rintro ⟨h1, hd⟩
    have hc : N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) := by
      rw [h1]; exact ((hBr _).mp ⟨k, rfl⟩).1
    exact ⟨hc, (hvx₁ j hc k).mpr h1.symm,
      (label_eq_none_iff hxy hBr (.inr rfl) hvy₁ hvy₂ hc).mpr hd⟩

open scoped Classical in
/-- A dangling vertex over `x`, a picture vertex over `y`. -/
theorem filter_label_none_some (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (hvx₁ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ k : Fin (P.length + 1),
      (vx j = some k.val ↔ B k = ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩))
    (hvx₂ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ n, vx j = some n → n < P.length + 1)
    (hvy₁ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ k : Fin (P.length + 1),
      (vy j = some k.val ↔ B k = ⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩))
    (k : Fin (P.length + 1)) :
    (Finset.univ.filter fun j : Fin d ↦
      N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) ∧
        vx j = none ∧ vy j = some k.val) =
    Finset.univ.filter fun j : Fin d ↦
      (⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k ∧
      N.datum.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hc, h1, h2⟩
    exact ⟨((hvy₁ j hc k).mp h2).symm,
      (label_eq_none_iff hxy hBr (.inl rfl) hvx₁ hvx₂ hc).mp h1⟩
  · rintro ⟨h1, hd⟩
    have hc : N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) := by
      rw [← contractsTo_sheet_iff hxy, h1]; exact ((hBr _).mp ⟨k, rfl⟩).1
    exact ⟨hc, (label_eq_none_iff hxy hBr (.inl rfl) hvx₁ hvx₂ hc).mpr hd,
      (hvy₁ j hc k).mpr h1.symm⟩

open scoped Classical in
/-- No sheet of a non-dangling vertex of the limit has both ends dangling. -/
theorem filter_label_none_none (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (hdng : N.datum.toDTMorphism.DanglingNoGlue)
    (hA₀ : ¬ N.limit.graph.IsDanglingVertex (f.toGraphIso.vertexEquiv A₀).val)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (hvx₁ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ k : Fin (P.length + 1),
      (vx j = some k.val ↔ B k = ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩))
    (hvx₂ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ n, vx j = some n → n < P.length + 1)
    (hvy₁ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ k : Fin (P.length + 1),
      (vy j = some k.val ↔ B k = ⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩))
    (hvy₂ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ n, vy j = some n → n < P.length + 1) :
    (Finset.univ.filter fun j : Fin d ↦
      N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) ∧
        vx j = none ∧ vy j = none) = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun j _ ⟨hc, h1, h2⟩ ↦ ?_
  exact not_isDanglingVertex_and_isDanglingVertex hxy hgN hdng hA₀ hc
    ((label_eq_none_iff hxy hBr (.inl rfl) hvx₁ hvx₂ hc).mp h1)
    ((label_eq_none_iff hxy hBr (.inr rfl) hvy₁ hvy₂ hc).mp h2)

open scoped Classical in
/-- Two members with the same picture `P` at `A₀`, whose picture vertices lie over corresponding
ends of their contracted edges, have the same number of sheets in each cell: the cells are
picture data (`card_cell_vertex_vertex`, `card_cell_vertex_add`, `filter_label_none_none`). -/
theorem card_label_eq {N' : CompatibleMember L M₀} {f' : M₀.Iso N'.limit} {x' y' : V(N'.tree)}
    {B' : Fin (P.length + 1) → V(N'.datum.graph)} {e' : Fin P.length → E(N'.datum.graph)}
    {vx' vy' : Fin d → Option ℕ}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val)
    (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (hgN' : N'.limit.graph.genus = N'.datum.graph.genus)
    (hdng : N.datum.toDTMorphism.DanglingNoGlue) (hdng' : N'.datum.toDTMorphism.DanglingNoGlue)
    (hA : ¬ N.limit.graph.IsDanglingVertex (f.toGraphIso.vertexEquiv A₀).val)
    (hA' : ¬ N'.limit.graph.IsDanglingVertex (f'.toGraphIso.vertexEquiv A₀).val)
    (hB : Function.Injective B) (he : Function.Injective e)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (her : ∀ z, z ∈ Set.range e ↔ z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge z.val)
    (hl : ∀ i, N.datum.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hsz : ∀ k, N.datum.vertexIndex (B k) = P.vertexSize k)
    (hesz : ∀ i, N.datum.edgeIndex (e i) = P.edgeSize i)
    (hB' : Function.Injective B') (he' : Function.Injective e')
    (hBr' : ∀ A, A ∈ Set.range B' ↔ N'.limit.ContractsTo N'.datum A (f'.toGraphIso.vertexEquiv A₀) ∧
      ¬ N'.datum.graph.IsDanglingVertex A.val)
    (her' : ∀ z, z ∈ Set.range e' ↔ z ∈ N'.edgesAboveInto (f'.toGraphIso.vertexEquiv A₀) ∧
      ¬ N'.datum.graph.IsDanglingEdge z.val)
    (hl' : ∀ i, N'.datum.graph.IsLink (e' i).val (B' i.castSucc).val (B' i.succ).val)
    (hsz' : ∀ k, N'.datum.vertexIndex (B' k) = P.vertexSize k)
    (hesz' : ∀ i, N'.datum.edgeIndex (e' i) = P.edgeSize i)
    (hBxy : ∀ k, (B k).val.1 = x ∨ (B k).val.1 = y)
    (hBxy' : ∀ k, (B' k).val.1 = x' ∨ (B' k).val.1 = y')
    (hside : ∀ k, (B k).val.1 = x ↔ (B' k).val.1 = x')
    (hvx₁ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ k : Fin (P.length + 1),
      (vx j = some k.val ↔ B k = ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩))
    (hvx₂ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ n, vx j = some n → n < P.length + 1)
    (hvy₁ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ k : Fin (P.length + 1),
      (vy j = some k.val ↔ B k = ⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩))
    (hvy₂ : ∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) → ∀ n, vy j = some n → n < P.length + 1)
    (hvx'₁ : ∀ j, N'.limit.ContractsTo N'.datum
      ⟨⟨x', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩ (f'.toGraphIso.vertexEquiv A₀) →
      ∀ k : Fin (P.length + 1),
      (vx' j = some k.val ↔ B' k = ⟨⟨x', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩))
    (hvx'₂ : ∀ j, N'.limit.ContractsTo N'.datum
      ⟨⟨x', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩ (f'.toGraphIso.vertexEquiv A₀) →
      ∀ n, vx' j = some n → n < P.length + 1)
    (hvy'₁ : ∀ j, N'.limit.ContractsTo N'.datum
      ⟨⟨x', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩ (f'.toGraphIso.vertexEquiv A₀) →
      ∀ k : Fin (P.length + 1),
      (vy' j = some k.val ↔ B' k = ⟨⟨y', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩))
    (hvy'₂ : ∀ j, N'.limit.ContractsTo N'.datum
      ⟨⟨x', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩ (f'.toGraphIso.vertexEquiv A₀) →
      ∀ n, vy' j = some n → n < P.length + 1)
    (a b : Option ℕ) :
    (Finset.univ.filter fun j : Fin d ↦
      N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv A₀) ∧ vx j = a ∧ vy j = b).card =
    (Finset.univ.filter fun j : Fin d ↦
      N'.limit.ContractsTo N'.datum ⟨⟨x', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩
      (f'.toGraphIso.vertexEquiv A₀) ∧ vx' j = a ∧ vy' j = b).card := by
  have hxy₀ : x ≠ y := fun h ↦ by
    have : N.tree.Loopless := N.datum.isTree.isForest.loopless
    exact hxy.ne (congrArg Subtype.val h)
  have hxy₀' : x' ≠ y' := fun h ↦ by
    have : N'.tree.Loopless := N'.datum.isTree.isForest.loopless
    exact hxy'.ne (congrArg Subtype.val h)
  have hsidey : ∀ k, (B k).val.1 = y ↔ (B' k).val.1 = y' := fun k ↦ by
    have h1 : (B k).val.1 = y ↔ ¬ (B k).val.1 = x :=
      ⟨fun h h' ↦ hxy₀ (h'.symm.trans h), fun h ↦ (hBxy k).resolve_left h⟩
    have h2 : (B' k).val.1 = y' ↔ ¬ (B' k).val.1 = x' :=
      ⟨fun h h' ↦ hxy₀' (h'.symm.trans h), fun h ↦ (hBxy' k).resolve_left h⟩
    rw [h1, h2, hside]
  -- the edge cells, in both orders of the ends
  have hvv : ∀ k k', (Finset.univ.filter fun j : Fin d ↦
      (⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k ∧
      (⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k').card =
      (Finset.univ.filter fun j : Fin d ↦
      (⟨⟨x', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩ : V(N'.datum.graph)) = B' k ∧
      (⟨⟨y', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩ : V(N'.datum.graph)) = B' k').card :=
    fun k k' ↦ by
      rw [card_cell_vertex_vertex hxy hB he hBr her hl,
        card_cell_vertex_vertex hxy' hB' he' hBr' her' hl']
      simp only [hside, hsidey]
      split_ifs
      · exact Finset.sum_congr rfl fun i _ ↦ (hesz i).trans (hesz' i).symm
      · rfl
  have hvv' : ∀ k k', (Finset.univ.filter fun j : Fin d ↦
      (⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k ∧
      (⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k').card =
      (Finset.univ.filter fun j : Fin d ↦
      (⟨⟨y', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩ : V(N'.datum.graph)) = B' k ∧
      (⟨⟨x', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩ : V(N'.datum.graph)) = B' k').card :=
    fun k k' ↦ by
      rw [card_cell_vertex_vertex hxy.symm hB he hBr her hl,
        card_cell_vertex_vertex hxy'.symm hB' he' hBr' her' hl']
      simp only [hside, hsidey]
      split_ifs
      · exact Finset.sum_congr rfl fun i _ ↦ (hesz i).trans (hesz' i).symm
      · rfl
  have hempty : ∀ {p : Fin d → Prop} [DecidablePred p], (∀ j, ¬ p j) →
      (Finset.univ.filter p).card = 0 := fun hp ↦ by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ ↦ hp j
  rcases a with _ | n <;> rcases b with _ | n'
  · rw [filter_label_none_none hxy hgN hdng hA hBr hvx₁ hvx₂ hvy₁ hvy₂,
      filter_label_none_none hxy' hgN' hdng' hA' hBr' hvx'₁ hvx'₂ hvy'₁ hvy'₂]
  · by_cases hn : n' < P.length + 1
    · have e1 := filter_label_none_some hxy hBr hvx₁ hvx₂ hvy₁ ⟨n', hn⟩
      have e2 := filter_label_none_some hxy' hBr' hvx'₁ hvx'₂ hvy'₁ ⟨n', hn⟩
      simp only at e1 e2
      rw [e1, e2]
      have h1 := card_cell_vertex_add hxy.symm hB hBr ⟨n', hn⟩
      have h2 := card_cell_vertex_add hxy'.symm hB' hBr' ⟨n', hn⟩
      have hS := Finset.sum_congr rfl fun k' (_ : k' ∈ Finset.univ) ↦ hvv' ⟨n', hn⟩ k'
      rw [hsz] at h1
      simp only [hsidey] at h1
      rw [hsz'] at h2
      omega
    · rw [hempty fun j hj ↦ hn (hvy₂ j hj.1 n' hj.2.2),
        hempty fun j hj ↦ hn (hvy'₂ j hj.1 n' hj.2.2)]
  · by_cases hn : n < P.length + 1
    · have e1 := filter_label_some_none hxy hBr hvx₁ hvy₁ hvy₂ ⟨n, hn⟩
      have e2 := filter_label_some_none hxy' hBr' hvx'₁ hvy'₁ hvy'₂ ⟨n, hn⟩
      simp only at e1 e2
      rw [e1, e2]
      have h1 := card_cell_vertex_add hxy hB hBr ⟨n, hn⟩
      have h2 := card_cell_vertex_add hxy' hB' hBr' ⟨n, hn⟩
      have hS := Finset.sum_congr rfl fun k' (_ : k' ∈ Finset.univ) ↦ hvv ⟨n, hn⟩ k'
      rw [hsz] at h1
      simp only [hside] at h1
      rw [hsz'] at h2
      omega
    · rw [hempty fun j hj ↦ hn (hvx₂ j hj.1 n hj.2.1),
        hempty fun j hj ↦ hn (hvx'₂ j hj.1 n hj.2.1)]
  · by_cases hn : n < P.length + 1 ∧ n' < P.length + 1
    · have e1 := filter_label_some_some hBr hvx₁ hvy₁ ⟨n, hn.1⟩ ⟨n', hn.2⟩
      have e2 := filter_label_some_some hBr' hvx'₁ hvy'₁ ⟨n, hn.1⟩ ⟨n', hn.2⟩
      simp only at e1 e2
      rw [e1, e2]
      exact hvv _ _
    · rw [hempty fun j hj ↦ hn ⟨hvx₂ j hj.1 n hj.2.1, hvy₂ j hj.1 n' hj.2.2⟩,
        hempty fun j hj ↦ hn ⟨hvx'₂ j hj.1 n hj.2.1, hvy'₂ j hj.1 n' hj.2.2⟩]

section Sides

variable [T.Loopless] [(T.contract {t.val}).Loopless]

/-- A picture vertex above a vertex `A₀` over `w₀` lies over an end of the contracted edge. -/
theorem fst_eq_or_eq_of_mem_range (h : M₀.IsLimit M) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hg : M₀.graph.genus = M.graph.genus)
    (hcm : M.toDTMorphism.IsChangeMinimal) (hcmN : N.datum.toDTMorphism.IsChangeMinimal)
    (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val) (k : Fin (P.length + 1)) :
    (B k).val.1 = x ∨ (B k).val.1 = y := by
  have hA' : N.limit.toDTMorphism.vertexMap (f.toGraphIso.vertexEquiv A₀) =
      contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, N.vertexEquiv_eq_contractVertex h huv hg hcm hcmN f hxy]
  exact IsLimit.fst_eq_or_eq_of_contractsTo (M₀ := N.limit) (M := N.datum) hxy hA'
    ((hBr _).mp ⟨k, rfl⟩).1

/-- Two members with the same side at `w₀` and the same picture at `A₀` above `w₀` have their
picture vertices over corresponding ends: the ends alternate along the path
(`fst_succ_eq_iff`), and a vertex with an attached edge lies over the end of its side
(`DV19.GluingDatum.W4.fst_eq_iff_mem_side`). -/
theorem fst_eq_iff_of_side_eq (h : M₀.IsLimit M) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hg : M₀.graph.genus = M.graph.genus)
    (hcm : M.toDTMorphism.IsChangeMinimal) {N' : CompatibleMember L M₀} {f' : M₀.Iso N'.limit}
    {x' y' : V(N'.tree)} {B' : Fin (P.length + 1) → V(N'.datum.graph)}
    {e' : Fin P.length → E(N'.datum.graph)}
    (hcmN : N.datum.toDTMorphism.IsChangeMinimal) (hcmN' : N'.datum.toDTMorphism.IsChangeMinimal)
    (hxy : N.tree.IsLink N.edge.val x.val y.val) (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val)
    (hS : N.side f x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u)
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hnd : ¬ M₀.graph.IsDanglingVertex A₀.val)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (her : ∀ z, z ∈ Set.range e ↔ z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingEdge z.val)
    (hl : ∀ i, N.datum.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hatt : ∀ (z : M₀.graph.ndEdges A₀.val) (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
      f.graphEdge z.val.val = ⟨s, Quotient.mk _ j⟩ →
      N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ (B (P.attach z)).val)
    (hBr' : ∀ A, A ∈ Set.range B' ↔
      N'.limit.ContractsTo N'.datum A (f'.toGraphIso.vertexEquiv A₀) ∧
      ¬ N'.datum.graph.IsDanglingVertex A.val)
    (her' : ∀ z, z ∈ Set.range e' ↔ z ∈ N'.edgesAboveInto (f'.toGraphIso.vertexEquiv A₀) ∧
      ¬ N'.datum.graph.IsDanglingEdge z.val)
    (hl' : ∀ i, N'.datum.graph.IsLink (e' i).val (B' i.castSucc).val (B' i.succ).val)
    (hatt' : ∀ (z : M₀.graph.ndEdges A₀.val) (s : E(N'.tree.contract {N'.edge.val})) (j : Fin d),
      f'.graphEdge z.val.val = ⟨s, Quotient.mk _ j⟩ →
      N'.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ (B' (P.attach z)).val)
    (k : Fin (P.length + 1)) : (B k).val.1 = x ↔ (B' k).val.1 = x' := by
  obtain ⟨z, hz⟩ : (M₀.graph.ndEdges A₀.val).Nonempty := by
    have := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph A₀.prop hnd
    rw [ndDegree_eq_ncard_ndEdges] at this
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  have h1 := W4.fst_eq_iff_mem_side h huv hg hcm N hcmN f hxy hA₀
    ((hBr _).mp ⟨P.attach ⟨z, hz⟩, rfl⟩).1 hz.1 (hatt ⟨z, hz⟩)
  have h2 := W4.fst_eq_iff_mem_side h huv hg hcm N' hcmN' f' hxy' hA₀
    ((hBr' _).mp ⟨P.attach ⟨z, hz⟩, rfl⟩).1 hz.1 (hatt' ⟨z, hz⟩)
  have hW : M₀.toDTMorphism.edgeMap z ∈ W4.edgesAt t u := by
    have := M₀.toDTMorphism.map_inc (x := A₀) hz.1
    rw [hA₀] at this
    exact this
  have h3 : M₀.toDTMorphism.edgeMap z ∈ N.side f x ↔ M₀.toDTMorphism.edgeMap z ∈ N'.side f' x' :=
    ⟨fun hm ↦ (show _ ∈ N'.side f' x' ∩ W4.edgesAt t u from hS ▸ ⟨hm, hW⟩).1,
      fun hm ↦ (show _ ∈ N.side f x ∩ W4.edgesAt t u from hS.symm ▸ ⟨hm, hW⟩).1⟩
  exact iff_of_alternate (s := fun k ↦ (B k).val.1 = x) (s' := fun k ↦ (B' k).val.1 = x')
    (fst_succ_eq_iff hxy her hl) (fst_succ_eq_iff hxy' her' hl')
    (k₀ := P.attach ⟨z, hz⟩) (h1.trans (h3.trans h2.symm)) k

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- A sheet `j` of a picture vertex `B k` over `x` whose edge `[e₀, j]` is non-dangling lies on an
edge `z` of `G₀` above `e₀`, the sheet `π_{e₀}⁻¹(j)` of it, attached by the picture to `B k`. -/
theorem exists_attach_of_not_isDanglingEdge (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (hB : Function.Injective B)
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv A₀) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    (hatt : ∀ (z : M₀.graph.ndEdges A₀.val) (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
      f.graphEdge z.val.val = ⟨s, Quotient.mk _ j⟩ →
      N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ (B (P.attach z)).val)
    {e₀ : E(T.contract {t.val})}
    (he₀ : N.tree.Inc (ofContractEdge (f.tree.edgeEquiv e₀)).val x.val)
    {j : Fin d} {k : Fin (P.length + 1)}
    (hjk : (⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) = B k)
    (hnd : ¬ N.datum.graph.IsDanglingEdge
      ⟨ofContractEdge (f.tree.edgeEquiv e₀), Quotient.mk _ j⟩) :
    ∃ z : M₀.graph.ndEdges A₀.val,
      z.val.val = ⟨e₀, Quotient.mk _ ((f.edgePerm e₀).symm j)⟩ ∧ P.attach z = k := by
  obtain ⟨far, hfar⟩ := he₀
  have hcB := ((hBr (B k)).mp ⟨k, rfl⟩).1
  set i := (f.edgePerm e₀).symm j
  have hgi : f.graphEdge ⟨e₀, Quotient.mk _ i⟩ = ⟨f.tree.edgeEquiv e₀, Quotient.mk _ j⟩ := by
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

end Sides

end CompatibleMember

end GluingDatum

end DV19
