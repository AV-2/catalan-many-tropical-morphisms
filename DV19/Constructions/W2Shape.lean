/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W2Force
public import DV19.Constructions.MembersUnique

/-!
# Case {w2}: the shapes of a member at a vertex with `r₀ ≥ 1`

DV19, §6.7, Case {w2}, uniqueness of members: the relations of a member over the two ends `x`,
`y` of its new edge, on the class `A` of `f(A₀)` (in the coordinates of the limit), read off the
vertices of its picture at `A₀` (§Shapes). A vertex `B κ` of the picture met by the edge above
`f(e)`, with `|B κ| = |e|`, has the sheets of `f(e)`; one with `|B κ| = |A₀|` has the sheets of
`A`; the other vertices over the ends in `A` are dangling, so single sheets.

## Main statements

* `DV19.GluingDatum.W2.vertexRel_iff_exists`: `j ∼z k` on `A` iff `j = k` or both are sheets of
  one vertex of the picture over `z`.
* `DV19.GluingDatum.W2.R1.Nd3.shape_a`, `.R1.Nd3.shape_b`, `.R1.Nd2.shape_i`,
  `.vertexRel_of_index_eq_of_index_eq`: Cases {w2-r1-nd3} and {w2-r1-nd2}.
* `DV19.GluingDatum.W2.R2.baseI_rel`, `.R2.ii1_rel`, `.R2.ii2_rel`: Case {w2-r2-nd3}, Base I,
  II.1, II.2 and II.2'.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace W2

open W3

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

/-- The vertex relations of a member over the two ends `x`, `y` of its new edge lie below the
relation of its limit at the contracted vertex `f(w₀)`. -/
theorem vertexRel_le_of_end (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) {z : V(N.tree)}
    (hz : z = x ∨ z = y) {j k : Fin d} (hjk : N.datum.vertexRel z j k) :
    N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) j k := by
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hM.isChangeMinimal hN.1.2.2.1 f hxy
  rw [hfw, N.isLimit.vertexRel_eq, iSup_contractVertex_eq_sup _ hxy]
  rcases hz with rfl | rfl
  exacts [le_sup_left (a := N.datum.vertexRel z) hjk, le_sup_right (b := N.datum.vertexRel z) hjk]

/-- A vertex `[z, l]` over an end of the new edge contracts to `f(A₀)`, `A₀ = [w₀, i₀]`, iff `l`
lies in the class of `f(i₀)` at `f(w₀)`. -/
theorem contractsTo_mk_iff (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d)
    {z : V(N.tree)} (hz : z = x ∨ z = y) (l : Fin d) :
    N.limit.ContractsTo N.datum ⟨⟨z, Quotient.mk _ l⟩, N.datum.mem_vertexSet_graph _⟩
        (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
          M₀.mem_vertexSet_graph _⟩) ↔
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) l := by
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hM.isChangeMinimal hN.1.2.2.1 f hxy
  set R := N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
  have hyx : contractVertex {N.edge.val} y = contractVertex {N.edge.val} x :=
    Subtype.ext ((mk_eq_mk_iff_of_isLink hxy).mpr (.inr rfl))
  have hz' : contractVertex {N.edge.val} z = f.tree.vertexEquiv (contractVertex {t.val} u) := by
    rcases hz with rfl | rfl
    · exact hfw.symm
    · rw [hyx, hfw]
  constructor
  · rintro ⟨-, h2⟩
    exact R.iseqv.symm (Quotient.exact (h2 l rfl))
  · intro hl
    exact ⟨hz', fun i hi ↦ Quotient.sound (R.iseqv.trans
      (vertexRel_le_of_end h huv hM hg N hN f hxy hz (Quotient.exact hi)) (R.iseqv.symm hl))⟩

/-- DV19, §6.7 (the vertices of a picture). With `B` onto the non-dangling vertices of the member
that contract to `f(A₀)`, two sheets `j`, `k` of the class of `f(A₀)` are related over an end `z`
iff they are equal (a dangling vertex is a single sheet) or name one vertex `B κ`. -/
theorem vertexRel_iff_of_range (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin n → V(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    {z : V(N.tree)} (hz : z = x ∨ z = y) {j k : Fin d}
    (hj : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j) :
    N.datum.vertexRel z j k ↔ j = k ∨
      ∃ κ, B κ = ⟨⟨z, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ ∧
        B κ = ⟨⟨z, Quotient.mk _ k⟩, N.datum.mem_vertexSet_graph _⟩ := by
  constructor
  · intro hjk
    by_cases hd : N.datum.graph.IsDanglingVertex ⟨z, Quotient.mk _ j⟩
    · exact .inl (eq_of_vertexRel_of_isDanglingVertex N.datum hN.1.2.2.2.1 hd hjk).symm
    · obtain ⟨κ, hκ⟩ := (hBr _).mpr ⟨(contractsTo_mk_iff h huv hM hg N hN f hxy i₀ hz j).mpr hj, hd⟩
      exact .inr ⟨κ, hκ, hκ.trans (Subtype.ext (congrArg (Sigma.mk z) (Quotient.sound hjk)))⟩
  · rintro (rfl | ⟨κ, h₁, h₂⟩)
    · exact (N.datum.vertexRel z).iseqv.refl j
    · have h' := congrArg Subtype.val (h₁.symm.trans h₂)
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
      exact Quotient.exact h'

/-- The sheets of a vertex `B κ = [z, q]` of a picture lie in the class of `f(A₀)`. -/
theorem vertexRel_of_mem_range (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin n → V(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    {z : V(N.tree)} (hz : z = x ∨ z = y) {κ : Fin n} {q : Fin d}
    (hB : B κ = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩) {l : Fin d}
    (hl : N.datum.vertexRel z q l) :
    N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l := by
  have hc := ((hBr (B κ)).mp ⟨κ, rfl⟩).1
  rw [hB, contractsTo_mk_iff h huv hM hg N hN f hxy i₀ hz q] at hc
  exact (N.limit.vertexRel _).iseqv.trans hc (vertexRel_le_of_end h huv hM hg N hN f hxy hz hl)

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The sheets of an edge `[s, j]` of the limit lie in each vertex `[z, q]` of the member that the
edge above it meets. -/
theorem vertexRel_of_inc_edgeOver {L : M.Labelling m m} (N : CompatibleMember L M₀)
    {s : E(N.tree.contract {N.edge.val})} {z : V(N.tree)} {p q l : Fin d}
    (hinc : N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ p⟩ ⟨z, Quotient.mk _ q⟩)
    (hl : N.limit.edgeRel s p l) : N.datum.vertexRel z q l := by
  rw [N.isLimit.edgeRel_eq] at hl
  exact vertexRel_of_inc_mk hinc hl

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A vertex `[z, q]` of a picture met by the edge above `f([s, js])`, with `|[z, q]| = |[s, js]|`,
has exactly the sheets of `f([s, js])`. -/
theorem vertexRel_iff_edgeRel_of_index_eq {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (f : M₀.Iso N.limit) {s : E(T.contract {t.val})} {js : Fin d}
    (hs : (⟨s, Quotient.mk _ js⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph)) {z : V(N.tree)} {q : Fin d}
    (hinc : N.datum.graph.Inc ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s js)⟩
      ⟨z, Quotient.mk _ q⟩)
    (hsz : N.datum.vertexIndex ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ =
      M₀.edgeIndex ⟨_, hs⟩) (l : Fin d) :
    N.datum.vertexRel z q l ↔ N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) l := by
  have hsub : {l | N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) l} ⊆
      {l | N.datum.vertexRel z q l} := fun l hl ↦ vertexRel_of_inc_edgeOver N hinc hl
  have hE : M₀.edgeIndex ⟨_, hs⟩ =
      {l | N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) l}.ncard := by
    rw [← f.edgeIndex_toGraphIso]
    exact edgeIndex_mk _ _ _
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [← vertexIndex_mk _ _ _ (N.datum.mem_vertexSet_graph _), hsz, hE]) (Set.toFinite _)
  exact (Set.ext_iff.mp heq l).symm

/-- A vertex `B κ = [z, q]` of a picture at `A₀ = [w₀, i₀]` with `|B κ| = |A₀|` has exactly the
sheets of the class of `f(A₀)`. -/
theorem vertexRel_iff_of_index_eq (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin n → V(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    {z : V(N.tree)} (hz : z = x ∨ z = y) {κ : Fin n} {q : Fin d}
    (hB : B κ = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩)
    (hsz : N.datum.vertexIndex (B κ) = M₀.vertexIndex ⟨⟨contractVertex {t.val} u,
      Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩) (l : Fin d) :
    N.datum.vertexRel z q l ↔ N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l := by
  have hsub : {l | N.datum.vertexRel z q l} ⊆ {l | N.limit.vertexRel
      (f.tree.vertexEquiv (contractVertex {t.val} u)) (f.vertexPerm (contractVertex {t.val} u) i₀)
        l} := fun l hl ↦ vertexRel_of_mem_range h huv hM hg N hN f hxy i₀ hBr hz hB hl
  have hA : M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = {l | N.limit.vertexRel
        (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) l}.ncard := by
    rw [← f.vertexIndex_toGraphIso]
    exact vertexIndex_mk _ _ _ _
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [← hA, ← hsz, hB, vertexIndex_mk]) (Set.toFinite _)
  exact Set.ext_iff.mp heq l

/-- The relation over an end `z` on the class of `f(A₀)`, read off the vertices of a picture:
`j ∼z k` iff `j = k` or both are sheets of one vertex `B κ` over `z`. -/
theorem vertexRel_iff_exists (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin n → V(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    {z : V(N.tree)} (hz : z = x ∨ z = y) {j k : Fin d}
    (hj : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j) :
    N.datum.vertexRel z j k ↔ j = k ∨ ∃ κ, (B κ).val.1 = z ∧ (B κ).val.2 = Quotient.mk _ j ∧
      (B κ).val.2 = Quotient.mk _ k := by
  rw [vertexRel_iff_of_range h huv hM hg N hN f hxy i₀ hBr hz hj]
  refine or_congr_right (exists_congr fun κ ↦ ?_)
  rcases hB : B κ with ⟨⟨z', c⟩, hm⟩
  simp only [Subtype.mk.injEq, Sigma.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, h₁⟩, -, h₂⟩
    exact ⟨rfl, eq_of_heq h₁, eq_of_heq h₂⟩
  · rintro ⟨rfl, h₁, h₂⟩
    exact ⟨⟨rfl, heq_of_eq h₁⟩, rfl, heq_of_eq h₂⟩

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The sheets of a vertex `B κ = [z, q]`. -/
theorem snd_eq_mk_iff {L : M.Labelling m m} {N : CompatibleMember L M₀} {B : V(N.datum.graph)}
    {z : V(N.tree)} {q : Fin d} (hB : B = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩)
    (l : Fin d) : B.val.2 = Quotient.mk _ l ↔ (B.val.1 = z ∧ N.datum.vertexRel z q l) := by
  subst hB
  exact ⟨fun h' ↦ ⟨rfl, Quotient.exact h'⟩, fun h' ↦ Quotient.sound h'.2⟩

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Distinct edges `[s, j₁] ≠ [s, j₂]` of `G₀` have disjoint images in the limit. -/
theorem not_edgeRel_and {L : M.Labelling m m} {N : CompatibleMember L M₀} (f : M₀.Iso N.limit)
    {s : E(T.contract {t.val})} {j₁ j₂ : Fin d} (h12 : ¬ M₀.edgeRel s j₁ j₂) (l : Fin d) :
    ¬ (N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s j₁) l ∧
      N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s j₂) l) := by
  rintro ⟨h₁, h₂⟩
  refine h12 ((f.edgeRel_iff s j₁ j₂).mpr ?_)
  exact (N.limit.edgeRel _).iseqv.trans h₁ ((N.limit.edgeRel _).iseqv.symm h₂)

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A vertex of a member as `[z, q]`. -/
theorem exists_eq_mk {L : M.Labelling m m} {N : CompatibleMember L M₀} (A : V(N.datum.graph)) :
    ∃ (z : V(N.tree)) (q : Fin d), A = ⟨⟨z, Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩ := by
  obtain ⟨⟨z, c⟩, hm⟩ := A
  obtain ⟨q, rfl⟩ := Quotient.exists_rep c
  exact ⟨z, q, rfl⟩

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Two edges `[p, j₁] ≠ [p, j₂]` at `A₀` with `|e₁| + |e₂| = |A₀|` cover the class of `f(A₀)`. -/
theorem edgeRel_or_of_index_add {L : M.Labelling m m} {N : CompatibleMember L M₀}
    (f : M₀.Iso N.limit) {w : V(T.contract {t.val})} (i₀ : Fin d) {p : E(T.contract {t.val})}
    {j₁ j₂ : Fin d}
    (hs₁ : (⟨p, Quotient.mk _ j₁⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph))
    (hs₂ : (⟨p, Quotient.mk _ j₂⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph)) (h12 : ¬ M₀.edgeRel p j₁ j₂)
    (h₁ : ∀ l, N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) l →
      N.limit.vertexRel (f.tree.vertexEquiv w) (f.vertexPerm w i₀) l)
    (h₂ : ∀ l, N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l →
      N.limit.vertexRel (f.tree.vertexEquiv w) (f.vertexPerm w i₀) l)
    (hA : M₀.edgeIndex ⟨_, hs₁⟩ + M₀.edgeIndex ⟨_, hs₂⟩ =
      M₀.vertexIndex ⟨⟨w, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩) {l : Fin d}
    (hl : N.limit.vertexRel (f.tree.vertexEquiv w) (f.vertexPerm w i₀) l) :
    N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) l ∨
      N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l := by
  have hE : ∀ (j : Fin d) (hs : (⟨p, Quotient.mk _ j⟩ : Σ e : E(T.contract {t.val}),
      Quotient (M₀.edgeRel e)) ∈ E(M₀.graph)), M₀.edgeIndex ⟨_, hs⟩ =
        {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j) l}.ncard := fun j hs ↦ by
    rw [← f.edgeIndex_toGraphIso]
    exact edgeIndex_mk _ _ _
  have hV : M₀.vertexIndex ⟨⟨w, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ =
      {l | N.limit.vertexRel (f.tree.vertexEquiv w) (f.vertexPerm w i₀) l}.ncard := by
    rw [← f.vertexIndex_toGraphIso]
    exact vertexIndex_mk _ _ _ _
  have hsub : {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) l} ∪
      {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l} ⊆
        {l | N.limit.vertexRel (f.tree.vertexEquiv w) (f.vertexPerm w i₀) l} :=
    Set.union_subset (fun l hl ↦ h₁ l hl) (fun l hl ↦ h₂ l hl)
  have hdisj : Disjoint {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) l}
      {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l} :=
    Set.disjoint_left.mpr fun l hl₁ hl₂ ↦ not_edgeRel_and f h12 l ⟨hl₁, hl₂⟩
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← hE j₁ hs₁, ← hE j₂ hs₂,
      hA, hV])
    (Set.toFinite _)
  exact (Set.ext_iff.mp heq l).mpr hl

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The two conditions "`B = [z', q]` lies over `z` and has the sheets `j` and `k`". -/
theorem fst_eq_and_snd_eq_mk_iff {L : M.Labelling m m} {N : CompatibleMember L M₀}
    {B : V(N.datum.graph)} {z' : V(N.tree)} {q : Fin d}
    (hB : B = ⟨⟨z', Quotient.mk _ q⟩, N.datum.mem_vertexSet_graph _⟩) (z : V(N.tree))
    (j k : Fin d) :
    (B.val.1 = z ∧ B.val.2 = Quotient.mk _ j ∧ B.val.2 = Quotient.mk _ k) ↔
      (z' = z ∧ N.datum.vertexRel z' q j ∧ N.datum.vertexRel z' q k) := by
  subst hB
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, Quotient.exact h₂, Quotient.exact h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, Quotient.sound h₂, Quotient.sound h₃⟩⟩

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- If the vertices `[z₁, q₁]`, `[z₃, q₃]` over the two ends of the new edge both hold a set `A` of
sheets, the relations over both ends are whole on `A`. -/
theorem vertexRel_of_ends {L : M.Labelling m m} {N : CompatibleMember L M₀} {x y : V(N.tree)}
    {z₁ z₃ : V(N.tree)} {q₁ q₃ : Fin d} (he₁ : z₁ = x ∨ z₁ = y) (he₃ : z₃ = x ∨ z₃ = y)
    (h13 : z₁ ≠ z₃) {A : Fin d → Prop} (hA₁ : ∀ l, A l → N.datum.vertexRel z₁ q₁ l)
    (hA₃ : ∀ l, A l → N.datum.vertexRel z₃ q₃ l) {z : V(N.tree)} (hz : z = x ∨ z = y)
    {j k : Fin d} (hj : A j) (hk : A k) : N.datum.vertexRel z j k := by
  have hz' : z = z₁ ∨ z = z₃ := by
    rcases hz with rfl | rfl <;> rcases he₁ with rfl | rfl <;> rcases he₃ with rfl | rfl <;>
      first | exact .inl rfl | exact .inr rfl | exact absurd rfl h13
  rcases hz' with rfl | rfl
  · exact (N.datum.vertexRel z).iseqv.trans ((N.datum.vertexRel z).iseqv.symm (hA₁ j hj)) (hA₁ k hk)
  · exact (N.datum.vertexRel z).iseqv.trans ((N.datum.vertexRel z).iseqv.symm (hA₃ j hj)) (hA₃ k hk)

/-- DV19, §6.7, Case {w2-r1-nd3}, Position (a) (L4087–4155): one picture edge from
`B κ₁ ∋ e₁, e₂` to `B κ₃` (`|B κ₃| = |A₀|`) over the other end. Both relations are whole on the
class `A` of `f(A₀)`. -/
theorem R1.Nd3.shape_a (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin n → V(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    (hends : ∀ κ, (B κ).val.1 = x ∨ (B κ).val.1 = y)
    {p : E(T.contract {t.val})} {j₁ j₂ : Fin d}
    (hs₁ : (⟨p, Quotient.mk _ j₁⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph))
    (hs₂ : (⟨p, Quotient.mk _ j₂⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph)) (h12 : ¬ M₀.edgeRel p j₁ j₂) {κ₁ κ₃ : Fin n}
    (hi₁ : N.datum.graph.Inc
      ⟨ofContractEdge (f.tree.edgeEquiv p), Quotient.mk _ (f.edgePerm p j₁)⟩ (B κ₁).val)
    (hi₂ : N.datum.graph.Inc
      ⟨ofContractEdge (f.tree.edgeEquiv p), Quotient.mk _ (f.edgePerm p j₂)⟩ (B κ₁).val)
    (hz₁₃ : (B κ₁).val.1 ≠ (B κ₃).val.1)
    (hk₃ : N.datum.vertexIndex (B κ₃) =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩)
    (hA : M₀.edgeIndex ⟨_, hs₁⟩ + M₀.edgeIndex ⟨_, hs₂⟩ =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩)
    {z : V(N.tree)} (hz : z = x ∨ z = y) {j k : Fin d}
    (hj : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j)
    (hk : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) k) :
    N.datum.vertexRel z j k := by
  obtain ⟨z₁, q₁, hB₁⟩ := exists_eq_mk (B κ₁)
  obtain ⟨z₃, q₃, hB₃⟩ := exists_eq_mk (B κ₃)
  have he₁ : z₁ = x ∨ z₁ = y := by have := hends κ₁; rwa [hB₁] at this
  have he₃ : z₃ = x ∨ z₃ = y := by have := hends κ₃; rwa [hB₃] at this
  have h13 : z₁ ≠ z₃ := by rwa [hB₁, hB₃] at hz₁₃
  rw [hB₁] at hi₁ hi₂
  have hS₃ := vertexRel_iff_of_index_eq h huv hM hg N hN f hxy i₀ hBr he₃ hB₃ hk₃
  have hA₁ : ∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l →
      N.datum.vertexRel z₁ q₁ l := fun l hl ↦ by
    rcases edgeRel_or_of_index_add f i₀ hs₁ hs₂ h12
      (fun l hl ↦ vertexRel_of_mem_range h huv hM hg N hN f hxy i₀ hBr he₁ hB₁
        (vertexRel_of_inc_edgeOver N hi₁ hl))
      (fun l hl ↦ vertexRel_of_mem_range h huv hM hg N hN f hxy i₀ hBr he₁ hB₁
        (vertexRel_of_inc_edgeOver N hi₂ hl)) hA hl with hl' | hl'
    exacts [vertexRel_of_inc_edgeOver N hi₁ hl', vertexRel_of_inc_edgeOver N hi₂ hl']
  exact vertexRel_of_ends he₁ he₃ h13 hA₁ (fun l hl ↦ (hS₃ l).mpr hl) hz hj hk

/-- Two vertices `B κ₁`, `B κ₃` of a picture over different ends, both of size `|A₀|`: both
relations are whole on the class `A` of `f(A₀)`. -/
theorem vertexRel_of_index_eq_of_index_eq (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin n → V(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    (hends : ∀ κ, (B κ).val.1 = x ∨ (B κ).val.1 = y) {κ₁ κ₃ : Fin n}
    (hz₁₃ : (B κ₁).val.1 ≠ (B κ₃).val.1)
    (hk₁ : N.datum.vertexIndex (B κ₁) =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩)
    (hk₃ : N.datum.vertexIndex (B κ₃) =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩)
    {z : V(N.tree)} (hz : z = x ∨ z = y) {j k : Fin d}
    (hj : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j)
    (hk : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) k) :
    N.datum.vertexRel z j k := by
  obtain ⟨z₁, q₁, hB₁⟩ := exists_eq_mk (B κ₁)
  obtain ⟨z₃, q₃, hB₃⟩ := exists_eq_mk (B κ₃)
  have he₁ : z₁ = x ∨ z₁ = y := by have := hends κ₁; rwa [hB₁] at this
  have he₃ : z₃ = x ∨ z₃ = y := by have := hends κ₃; rwa [hB₃] at this
  have h13 : z₁ ≠ z₃ := by rwa [hB₁, hB₃] at hz₁₃
  have hS₁ := vertexRel_iff_of_index_eq h huv hM hg N hN f hxy i₀ hBr he₁ hB₁ hk₁
  have hS₃ := vertexRel_iff_of_index_eq h huv hM hg N hN f hxy i₀ hBr he₃ hB₃ hk₃
  exact vertexRel_of_ends he₁ he₃ h13 (fun l hl ↦ (hS₁ l).mpr hl) (fun l hl ↦ (hS₃ l).mpr hl) hz
    hj hk

/-- DV19, §6.7, Case {w2-r1-nd3}, Position (b) (L4087–4155): `B κ₃` (`|B κ₃| = |A₀|`) in the
middle, the leaves `B κ₁ ∋ e₁`, `B κ₂ ∋ e₂` (sizes `k₁`, `k₂`, `k₁ + k₂ = |A₀|`) over the other
end. On the class `A` of `f(A₀)` the relation over that end has the classes `E₁`, `E₂`; the other
is whole. -/
theorem R1.Nd3.shape_b (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin n → V(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    (hends : ∀ κ, (B κ).val.1 = x ∨ (B κ).val.1 = y)
    {p : E(T.contract {t.val})} {j₁ j₂ : Fin d}
    (hs₁ : (⟨p, Quotient.mk _ j₁⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph))
    (hs₂ : (⟨p, Quotient.mk _ j₂⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph)) (h12 : ¬ M₀.edgeRel p j₁ j₂) {κ₁ κ₂ κ₃ : Fin n}
    (hcov : ∀ κ, κ = κ₁ ∨ κ = κ₂ ∨ κ = κ₃)
    (hi₁ : N.datum.graph.Inc
      ⟨ofContractEdge (f.tree.edgeEquiv p), Quotient.mk _ (f.edgePerm p j₁)⟩ (B κ₁).val)
    (hi₂ : N.datum.graph.Inc
      ⟨ofContractEdge (f.tree.edgeEquiv p), Quotient.mk _ (f.edgePerm p j₂)⟩ (B κ₂).val)
    (hz₁₂ : (B κ₁).val.1 = (B κ₂).val.1) (hz₁₃ : (B κ₁).val.1 ≠ (B κ₃).val.1)
    (hk₁ : N.datum.vertexIndex (B κ₁) = M₀.edgeIndex ⟨_, hs₁⟩)
    (hk₂ : N.datum.vertexIndex (B κ₂) = M₀.edgeIndex ⟨_, hs₂⟩)
    (hk₃ : N.datum.vertexIndex (B κ₃) =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩)
    (hA : M₀.edgeIndex ⟨_, hs₁⟩ + M₀.edgeIndex ⟨_, hs₂⟩ =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩)
    {z : V(N.tree)} (hz : z = x ∨ z = y) {j k : Fin d}
    (hj : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j)
    (hk : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) k) :
    N.datum.vertexRel z j k ↔ ((B κ₁).val.1 = z →
      (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) j ↔
        N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) k)) := by
  obtain ⟨z₁, q₁, hB₁⟩ := exists_eq_mk (B κ₁)
  obtain ⟨z₂, q₂, hB₂⟩ := exists_eq_mk (B κ₂)
  obtain ⟨z₃, q₃, hB₃⟩ := exists_eq_mk (B κ₃)
  have hz₁ : (B κ₁).val.1 = z₁ := by rw [hB₁]
  have he₁ : z₁ = x ∨ z₁ = y := hz₁ ▸ hends κ₁
  have he₂ : z₂ = x ∨ z₂ = y := by have := hends κ₂; rwa [hB₂] at this
  have he₃ : z₃ = x ∨ z₃ = y := by have := hends κ₃; rwa [hB₃] at this
  have h13 : z₁ ≠ z₃ := by rwa [hB₁, hB₃] at hz₁₃
  have h12' : z₂ = z₁ := by rw [hB₁, hB₂] at hz₁₂; exact hz₁₂.symm
  rw [hB₁] at hi₁
  rw [hB₂] at hi₂
  have hS₁ := vertexRel_iff_edgeRel_of_index_eq N f hs₁ hi₁ (by rw [← hB₁]; exact hk₁)
  have hS₂ := vertexRel_iff_edgeRel_of_index_eq N f hs₂ hi₂ (by rw [← hB₂]; exact hk₂)
  have hS₃ := vertexRel_iff_of_index_eq h huv hM hg N hN f hxy i₀ hBr he₃ hB₃ hk₃
  have hcovA : ∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l →
      N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) l ∨
        N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l := fun l hl ↦
    edgeRel_or_of_index_add f i₀ hs₁ hs₂ h12
      (fun l hl ↦ vertexRel_of_mem_range h huv hM hg N hN f hxy i₀ hBr he₁ hB₁ ((hS₁ l).mpr hl))
      (fun l hl ↦ vertexRel_of_mem_range h huv hM hg N hN f hxy i₀ hBr he₂ hB₂ ((hS₂ l).mpr hl))
      hA hl
  have hdisj := not_edgeRel_and f h12
  rw [vertexRel_iff_exists h huv hM hg N hN f hxy i₀ hBr hz hj, hz₁]
  have hex : (∃ κ, (B κ).val.1 = z ∧ (B κ).val.2 = Quotient.mk _ j ∧
      (B κ).val.2 = Quotient.mk _ k) ↔
      (z₁ = z ∧ N.datum.vertexRel z₁ q₁ j ∧ N.datum.vertexRel z₁ q₁ k) ∨
      (z₂ = z ∧ N.datum.vertexRel z₂ q₂ j ∧ N.datum.vertexRel z₂ q₂ k) ∨
      (z₃ = z ∧ N.datum.vertexRel z₃ q₃ j ∧ N.datum.vertexRel z₃ q₃ k) := by
    rw [← fst_eq_and_snd_eq_mk_iff hB₁, ← fst_eq_and_snd_eq_mk_iff hB₂,
      ← fst_eq_and_snd_eq_mk_iff hB₃]
    constructor
    · rintro ⟨κ, hκ⟩
      rcases hcov κ with rfl | rfl | rfl
      exacts [.inl hκ, .inr (.inl hκ), .inr (.inr hκ)]
    · rintro (hκ | hκ | hκ)
      exacts [⟨_, hκ⟩, ⟨_, hκ⟩, ⟨_, hκ⟩]
  rw [hex]
  subst h12'
  simp only [hS₁, hS₂, hS₃]
  by_cases hzz : z₂ = z
  · subst hzz
    have h3 : ¬ z₃ = z₂ := fun h' ↦ h13 h'.symm
    constructor
    · rintro (rfl | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨h3', -⟩) -
      · exact Iff.rfl
      · exact iff_of_true h1 h2
      · exact iff_of_false (fun h' ↦ hdisj j ⟨h', h1⟩) (fun h' ↦ hdisj k ⟨h', h2⟩)
      · exact absurd h3' h3
    · intro H
      have H' := H rfl
      rcases hcovA j hj with hj1 | hj2
      · exact .inr (.inl ⟨rfl, hj1, H'.mp hj1⟩)
      · rcases hcovA k hk with hk1 | hk2
        · exact absurd (H'.mpr hk1) (fun h' ↦ hdisj j ⟨h', hj2⟩)
        · exact .inr (.inr (.inl ⟨rfl, hj2, hk2⟩))
  · have hz3 : z₃ = z := by
      rcases hz with rfl | rfl <;> rcases he₂ with rfl | rfl <;> rcases he₃ with rfl | rfl <;>
        first | rfl | exact absurd rfl hzz | exact absurd rfl h13
    exact iff_of_true (.inr (.inr (.inr ⟨hz3, hj, hk⟩))) (fun h' ↦ absurd h' hzz)

/-- DV19, §6.7, Case {w2-r1-nd2}, Position (i) (L4159–4226): one picture edge from `B κ₂ ∋ e₂`
(size `k₂`) to `B κ₃` (`|B κ₃| = |A₀| = k₂ + 1`) over the other end. On the class `A` of `f(A₀)`
the relation over the end of `B κ₂` has the classes `E₂` and the one sheet of `A ∖ E₂`; the other
is whole. -/
theorem R1.Nd2.shape_i (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin n → V(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    (hends : ∀ κ, (B κ).val.1 = x ∨ (B κ).val.1 = y)
    {p : E(T.contract {t.val})} {j₂ : Fin d}
    (hs₂ : (⟨p, Quotient.mk _ j₂⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph)) {κ₂ κ₃ : Fin n}
    (hcov : ∀ κ, κ = κ₂ ∨ κ = κ₃)
    (hi₂ : N.datum.graph.Inc
      ⟨ofContractEdge (f.tree.edgeEquiv p), Quotient.mk _ (f.edgePerm p j₂)⟩ (B κ₂).val)
    (hz₂₃ : (B κ₂).val.1 ≠ (B κ₃).val.1)
    (hk₂ : N.datum.vertexIndex (B κ₂) = M₀.edgeIndex ⟨_, hs₂⟩)
    (hk₃ : N.datum.vertexIndex (B κ₃) =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩)
    (hA : M₀.edgeIndex ⟨_, hs₂⟩ + 1 =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩)
    {z : V(N.tree)} (hz : z = x ∨ z = y) {j k : Fin d}
    (hj : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j)
    (hk : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) k) :
    N.datum.vertexRel z j k ↔ ((B κ₂).val.1 = z →
      (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j ↔
        N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k)) := by
  obtain ⟨z₂, q₂, hB₂⟩ := exists_eq_mk (B κ₂)
  obtain ⟨z₃, q₃, hB₃⟩ := exists_eq_mk (B κ₃)
  have hz₂ : (B κ₂).val.1 = z₂ := by rw [hB₂]
  have he₂ : z₂ = x ∨ z₂ = y := hz₂ ▸ hends κ₂
  have he₃ : z₃ = x ∨ z₃ = y := by have := hends κ₃; rwa [hB₃] at this
  have h23 : z₂ ≠ z₃ := by rwa [hB₂, hB₃] at hz₂₃
  rw [hB₂] at hi₂
  have hS₂ := vertexRel_iff_edgeRel_of_index_eq N f hs₂ hi₂ (by rw [← hB₂]; exact hk₂)
  have hS₃ := vertexRel_iff_of_index_eq h huv hM hg N hN f hxy i₀ hBr he₃ hB₃ hk₃
  -- `A ∖ E₂` is one sheet
  have hsub : {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l} ⊆
      {l | N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l} := fun l hl ↦
    vertexRel_of_mem_range h huv hM hg N hN f hxy i₀ hBr he₂ hB₂ ((hS₂ l).mpr hl)
  have hE : M₀.edgeIndex ⟨_, hs₂⟩ =
      {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l}.ncard := by
    rw [← f.edgeIndex_toGraphIso]
    exact edgeIndex_mk _ _ _
  have hV : M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ =
      {l | N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l}.ncard := by
    rw [← f.vertexIndex_toGraphIso]
    exact vertexIndex_mk _ _ _ _
  have hone : ({l | N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l} \
      {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l}).ncard ≤ 1 := by
    rw [Set.ncard_sdiff hsub (Set.toFinite _)]
    omega
  have hsame : ∀ {a b : Fin d}, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) a →
      ¬ N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) a →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) b →
      ¬ N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) b → a = b := fun ha ha' hb hb' ↦
    (Set.ncard_le_one_iff (Set.toFinite _)).mp hone ⟨ha, ha'⟩ ⟨hb, hb'⟩
  rw [vertexRel_iff_exists h huv hM hg N hN f hxy i₀ hBr hz hj, hz₂]
  have hex : (∃ κ, (B κ).val.1 = z ∧ (B κ).val.2 = Quotient.mk _ j ∧
      (B κ).val.2 = Quotient.mk _ k) ↔
      (z₂ = z ∧ N.datum.vertexRel z₂ q₂ j ∧ N.datum.vertexRel z₂ q₂ k) ∨
      (z₃ = z ∧ N.datum.vertexRel z₃ q₃ j ∧ N.datum.vertexRel z₃ q₃ k) := by
    rw [← fst_eq_and_snd_eq_mk_iff hB₂, ← fst_eq_and_snd_eq_mk_iff hB₃]
    constructor
    · rintro ⟨κ, hκ⟩
      rcases hcov κ with rfl | rfl
      exacts [.inl hκ, .inr hκ]
    · rintro (hκ | hκ)
      exacts [⟨_, hκ⟩, ⟨_, hκ⟩]
  rw [hex]
  simp only [hS₂, hS₃]
  by_cases hzz : z₂ = z
  · subst hzz
    have h3 : ¬ z₃ = z₂ := fun h' ↦ h23 h'.symm
    constructor
    · rintro (rfl | ⟨-, h1, h2⟩ | ⟨h3', -⟩) -
      · exact Iff.rfl
      · exact iff_of_true h1 h2
      · exact absurd h3' h3
    · intro H
      have H' := H rfl
      by_cases hj2 : N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j
      · exact .inr (.inl ⟨rfl, hj2, H'.mp hj2⟩)
      · exact .inl (hsame hj hj2 hk fun h' ↦ hj2 (H'.mpr h'))
  · have hz3 : z₃ = z := by
      rcases hz with rfl | rfl <;> rcases he₂ with rfl | rfl <;> rcases he₃ with rfl | rfl <;>
        first | rfl | exact absurd rfl hzz | exact absurd rfl h23
    exact iff_of_true (.inr (.inr ⟨hz3, hj, hk⟩)) (fun h' ↦ absurd h' hzz)

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A sheet of the edge above `[s, p]` is a sheet of each vertex it meets. -/
theorem snd_eq_mk_of_inc {L : M.Labelling m m} (N : CompatibleMember L M₀)
    {V : V(N.datum.graph)} {s : E(N.tree.contract {N.edge.val})} {p l : Fin d}
    (hinc : N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ p⟩ V.val)
    (hl : N.limit.edgeRel s p l) : V.val.2 = Quotient.mk _ l := by
  obtain ⟨z, q, rfl⟩ := exists_eq_mk V
  exact Quotient.sound (vertexRel_of_inc_edgeOver N hinc hl)

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A vertex met by the edge above `f([s, js])`, of size `|[s, js]|`, has exactly its sheets. -/
theorem snd_eq_mk_iff_of_index_eq_edgeIndex {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (f : M₀.Iso N.limit) {s : E(T.contract {t.val})} {js : Fin d}
    (hs : (⟨s, Quotient.mk _ js⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph)) {V : V(N.datum.graph)}
    (hinc : N.datum.graph.Inc
      ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s js)⟩ V.val)
    (hsz : N.datum.vertexIndex V = M₀.edgeIndex ⟨_, hs⟩) (l : Fin d) :
    V.val.2 = Quotient.mk _ l ↔ N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) l := by
  obtain ⟨z, q, rfl⟩ := exists_eq_mk V
  rw [← vertexRel_iff_edgeRel_of_index_eq N f hs hinc hsz l]
  exact ⟨Quotient.exact, Quotient.sound⟩

/-- A vertex `B κ` of a picture of size `|A₀|` has exactly the sheets of the class of `f(A₀)`. -/
theorem snd_eq_mk_iff_of_index_eq_vertexIndex (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin n → V(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    {κ : Fin n} (hz : (B κ).val.1 = x ∨ (B κ).val.1 = y)
    (hsz : N.datum.vertexIndex (B κ) = M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩) (l : Fin d) :
    (B κ).val.2 = Quotient.mk _ l ↔
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l := by
  obtain ⟨z, q, hB⟩ := exists_eq_mk (B κ)
  rw [hB] at hz
  rw [← vertexRel_iff_of_index_eq h huv hM hg N hN f hxy i₀ hBr hz hB hsz l, hB]
  exact ⟨Quotient.exact, Quotient.sound⟩

/-- The sheets of a vertex `B κ` of a picture lie in the class of `f(A₀)`. -/
theorem vertexRel_of_snd_eq_mk (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin n → V(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    {κ : Fin n} (hz : (B κ).val.1 = x ∨ (B κ).val.1 = y) {l : Fin d}
    (hl : (B κ).val.2 =
      Quotient.mk _ l) : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l := by
  obtain ⟨z, q, hB⟩ := exists_eq_mk (B κ)
  rw [hB] at hz hl
  exact vertexRel_of_mem_range h huv hM hg N hN f hxy i₀ hBr hz hB (Quotient.exact hl)

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- An edge `e` of a member between `V₁` and `V₂` whose index is the number of sheets of `V₁`
carries all of them into `V₂`. -/
theorem snd_eq_mk_of_isLink {L : M.Labelling m m} {N : CompatibleMember L M₀}
    {e : E(N.datum.graph)} {V₁ V₂ : V(N.datum.graph)} (he : N.datum.graph.IsLink e.val V₁.val
      V₂.val)
    {S : Fin d → Prop} (hS : ∀ l, V₁.val.2 = Quotient.mk _ l ↔ S l)
    (hsz : N.datum.edgeIndex e = {l | S l}.ncard) {l : Fin d} (hl : S l) :
    V₂.val.2 = Quotient.mk _ l := by
  obtain ⟨⟨s, c⟩, hm⟩ := e
  obtain ⟨σ, rfl⟩ := Quotient.exists_rep c
  obtain ⟨z₁, q₁, rfl⟩ := exists_eq_mk V₁
  obtain ⟨z₂, q₂, rfl⟩ := exists_eq_mk V₂
  have h₁ : ∀ l, N.datum.edgeRel s σ l → S l := fun l hl ↦
    (hS l).mp (Quotient.sound (vertexRel_of_inc_mk he.inc_left hl))
  have hsub : {l | N.datum.edgeRel s σ l} ⊆ {l | S l} := fun l hl ↦ h₁ l hl
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [← hsz, edgeIndex_mk']) (Set.toFinite _)
  have hl' : N.datum.edgeRel s σ l := (Set.ext_iff.mp heq l).mpr hl
  exact Quotient.sound (vertexRel_of_inc_mk he.inc_right hl')

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- An edge of a member between `V₁` and `V₂` has a sheet of both. -/
theorem exists_snd_eq_mk_of_isLink {L : M.Labelling m m} {N : CompatibleMember L M₀}
    {e : E(N.datum.graph)} {V₁ V₂ : V(N.datum.graph)}
    (he : N.datum.graph.IsLink e.val V₁.val V₂.val) :
    ∃ σ, V₁.val.2 = Quotient.mk _ σ ∧ V₂.val.2 = Quotient.mk _ σ := by
  obtain ⟨⟨s, c⟩, hm⟩ := e
  obtain ⟨σ, rfl⟩ := Quotient.exists_rep c
  obtain ⟨z₁, q₁, rfl⟩ := exists_eq_mk V₁
  obtain ⟨z₂, q₂, rfl⟩ := exists_eq_mk V₂
  exact ⟨σ, Quotient.sound (vertexRel_of_inc_mk he.inc_left ((N.datum.edgeRel s).iseqv.refl σ)),
    Quotient.sound (vertexRel_of_inc_mk he.inc_right ((N.datum.edgeRel s).iseqv.refl σ))⟩

/-- The relation over an end `z` on the class of `f(A₀)` for a picture with at most three
vertices `B κ₁`, `B κ₂`, `B κ₃`. -/
theorem vertexRel_iff_of_cover3 (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin n → V(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    {κ₁ κ₂ κ₃ : Fin n} (hcov : ∀ κ, κ = κ₁ ∨ κ = κ₂ ∨ κ = κ₃)
    {z : V(N.tree)} (hz : z = x ∨ z =
      y) {j k : Fin d} (hj : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j) :
    N.datum.vertexRel z j k ↔ j = k ∨
      ((B κ₁).val.1 = z ∧ (B κ₁).val.2 = Quotient.mk _ j ∧ (B κ₁).val.2 = Quotient.mk _ k) ∨
      ((B κ₂).val.1 = z ∧ (B κ₂).val.2 = Quotient.mk _ j ∧ (B κ₂).val.2 = Quotient.mk _ k) ∨
      ((B κ₃).val.1 = z ∧ (B κ₃).val.2 = Quotient.mk _ j ∧ (B κ₃).val.2 = Quotient.mk _ k) := by
  rw [vertexRel_iff_exists h huv hM hg N hN f hxy i₀ hBr hz hj]
  refine or_congr_right ⟨fun ⟨κ, hκ⟩ ↦ ?_, fun h' ↦ ?_⟩
  · rcases hcov κ with rfl | rfl | rfl
    exacts [.inl hκ, .inr (.inl hκ), .inr (.inr hκ)]
  · rcases h' with h' | h' | h'
    exacts [⟨_, h'⟩, ⟨_, h'⟩, ⟨_, h'⟩]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Two vertices over one vertex of the tree sharing a sheet are equal. -/
theorem eq_of_fst_eq_of_snd_eq_mk {L : M.Labelling m m} {N : CompatibleMember L M₀}
    {V₁ V₂ : V(N.datum.graph)} (h₀ : V₁.val.1 = V₂.val.1) {l : Fin d}
    (h₁ : V₁.val.2 = Quotient.mk _ l) (h₂ : V₂.val.2 = Quotient.mk _ l) : V₁ = V₂ := by
  obtain ⟨z₁, q₁, rfl⟩ := exists_eq_mk V₁
  obtain ⟨z₂, q₂, rfl⟩ := exists_eq_mk V₂
  change z₁ = z₂ at h₀
  subst h₀
  change Quotient.mk _ q₁ = Quotient.mk _ l at h₁
  change Quotient.mk _ q₂ = Quotient.mk _ l at h₂
  exact Subtype.ext (congrArg (Sigma.mk z₁) (h₁.trans h₂.symm))

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- In a picture with two edges, a leaf `B κ` and the middle vertex `B κm` are joined by an edge. -/
theorem exists_isLink_middle {L : M.Labelling m m} {N : CompatibleMember L M₀} {n : ℕ}
    {B : Fin (n + 1) → V(N.datum.graph)} {e₀ : Fin n → E(N.datum.graph)}
    (hlink : ∀ i, N.datum.graph.IsLink (e₀ i).val (B i.castSucc).val (B i.succ).val)
    (hn : n = 2) {κ κm : Fin (n + 1)} (hκm : κm.val = 1) (hκ : κ ≠ κm) :
    ∃ i, N.datum.graph.IsLink (e₀ i).val (B κ).val (B κm).val := by
  have h1 : κ.val ≠ 1 := fun h' ↦ hκ (Fin.ext (h'.trans hκm.symm))
  have h2 := κ.isLt
  rcases (by omega : κ.val = 0 ∨ κ.val = 2) with h0 | h0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    have := hlink ⟨0, by omega⟩
    rwa [show (⟨0, by omega⟩ : Fin n).castSucc = κ from Fin.ext h0.symm,
      show (⟨0, by omega⟩ : Fin n).succ = κm from Fin.ext hκm.symm] at this
  · refine ⟨⟨1, by omega⟩, ?_⟩
    have := hlink ⟨1, by omega⟩
    rw [show (⟨1, by omega⟩ : Fin n).castSucc = κm from Fin.ext hκm.symm,
      show (⟨1, by omega⟩ : Fin n).succ = κ from Fin.ext (by simp [h0])] at this
    exact this.symm

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- In a picture with two edges, an edge at a leaf `B κ` joins it to the middle vertex `B κm`. -/
theorem isLink_middle_of_inc {L : M.Labelling m m} {N : CompatibleMember L M₀} {n : ℕ}
    {B : Fin (n + 1) → V(N.datum.graph)} {e₀ : Fin n → E(N.datum.graph)}
    (hBi : Function.Injective B)
    (hlink : ∀ i, N.datum.graph.IsLink (e₀ i).val (B i.castSucc).val (B i.succ).val)
    (hn : n = 2) {κ κm : Fin (n + 1)} (hκm : κm.val = 1) (hκ : κ ≠ κm) {i : Fin n}
    (hi : N.datum.graph.Inc (e₀ i).val (B κ).val) :
    N.datum.graph.IsLink (e₀ i).val (B κ).val (B κm).val := by
  have h1 : κ.val ≠ 1 := fun h' ↦ hκ (Fin.ext (h'.trans hκm.symm))
  have h2 := i.isLt
  rcases hi.eq_or_eq_of_isLink (hlink i) with h' | h'
  · have hκi : κ = i.castSucc := hBi (Subtype.ext h')
    have hi0 : i.val = 0 := by
      have := congrArg Fin.val hκi
      simp only [Fin.val_castSucc] at this
      omega
    have := hlink i
    rwa [← hκi, show i.succ = κm from Fin.ext (by simp [hi0, hκm])] at this
  · have hκi : κ = i.succ := hBi (Subtype.ext h')
    have hi1 : i.val = 1 := by
      have := congrArg Fin.val hκi
      simp only [Fin.val_succ] at this
      omega
    have := hlink i
    rw [← hκi, show i.castSucc = κm from Fin.ext (by simp [hi1, hκm])] at this
    exact this.symm

/-- DV19, §6.7, Case {w2-r2-nd3}, Base I (L3611–3640), the relations on the class `A` of
`f(A₀)`: the leaves `B κε = E_ε` (one sheet) and `B κ₃ = E₃` lie over one end, where the classes
are `E₃` and `A ∖ E₃ = E_ε`; the middle vertex `B km` (two sheets) over the other end holds `E_ε`
and one sheet `α ∈ E₃`. -/
theorem R2.baseI_rel (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin (n + 1) → V(N.datum.graph)} {e₀ : Fin n → E(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    (hBi : Function.Injective B) (hends : ∀ κ, (B κ).val.1 = x ∨ (B κ).val.1 = y)
    (hlink : ∀ i, N.datum.graph.IsLink (e₀ i).val (B i.castSucc).val (B i.succ).val)
    (hn : n = 2)
    {p q : E(T.contract {t.val})} {jε j₃ : Fin d}
    (hsε : (⟨p, Quotient.mk _ jε⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph))
    (hs₃ : (⟨q, Quotient.mk _ j₃⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph))
    {κε κ₃ km : Fin (n + 1)} (hkm : km.val = 1) (hεm : κε ≠ km) (h3m : κ₃ ≠ km)
    (hε3 : κε ≠ κ₃)
    (hiε : N.datum.graph.Inc
      ⟨ofContractEdge (f.tree.edgeEquiv p), Quotient.mk _ (f.edgePerm p jε)⟩ (B κε).val)
    (hi₃ : N.datum.graph.Inc
      ⟨ofContractEdge (f.tree.edgeEquiv q), Quotient.mk _ (f.edgePerm q j₃)⟩ (B κ₃).val)
    (hzo : (B κε).val.1 = (B κ₃).val.1) (hzℓ : (B km).val.1 ≠ (B κ₃).val.1)
    (hkm2 : N.datum.vertexIndex (B km) = 2)
    (hkε : N.datum.vertexIndex (B κε) = M₀.edgeIndex ⟨_, hsε⟩)
    (hk3 : N.datum.vertexIndex (B κ₃) = M₀.edgeIndex ⟨_, hs₃⟩)
    (hε1 : M₀.edgeIndex ⟨_, hsε⟩ = 1) (hA : M₀.edgeIndex ⟨_, hs₃⟩ + 1 =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩) :
    (∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l →
        (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jε) l ↔
          ¬ N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l)) ∧
    (∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j →
        N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel (B κ₃).val.1 j k ↔
        (N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j ↔
          N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) k))) ∧
    ∃ α, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) α ∧
        N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) α ∧
      ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j →
        N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel (B km).val.1 j k ↔ j = k ∨
        ((N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jε) j ∨ j = α) ∧
          (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jε) k ∨ k = α))) := by
  classical
  have hcov : ∀ κ, κ = κε ∨ κ = κ₃ ∨ κ = km := fun κ ↦ by
    have h1 : κε.val ≠ κ₃.val := fun h' ↦ hε3 (Fin.ext h')
    have h2 : κε.val ≠ km.val := fun h' ↦ hεm (Fin.ext h')
    have h3 : κ₃.val ≠ km.val := fun h' ↦ h3m (Fin.ext h')
    have := κ.isLt; have := κε.isLt; have := κ₃.isLt
    rcases (by omega : κ.val = κε.val ∨ κ.val = κ₃.val ∨ κ.val = km.val) with h' | h' | h'
    exacts [.inl (Fin.ext h'), .inr (.inl (Fin.ext h')), .inr (.inr (Fin.ext h'))]
  have hSε := snd_eq_mk_iff_of_index_eq_edgeIndex N f hsε hiε hkε
  have hS₃ := snd_eq_mk_iff_of_index_eq_edgeIndex N f hs₃ hi₃ hk3
  have hεA : ∀ l, N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jε) l →
    N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l := fun l hl ↦
    vertexRel_of_snd_eq_mk h huv hM hg N hN f hxy i₀ hBr (hends κε) ((hSε l).mpr hl)
  have h3A : ∀ l, N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l →
    N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l := fun l hl ↦
    vertexRel_of_snd_eq_mk h huv hM hg N hN f hxy i₀ hBr (hends κ₃) ((hS₃ l).mpr hl)
  have hdisj : ∀ l, ¬ (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jε) l ∧
    N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l) := fun l ⟨h₁, h₂⟩ ↦
    hε3 (hBi (eq_of_fst_eq_of_snd_eq_mk hzo ((hSε l).mpr h₁) ((hS₃ l).mpr h₂)))
  have hEε : M₀.edgeIndex ⟨_, hsε⟩ =
    {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jε) l}.ncard := by
    rw [← f.edgeIndex_toGraphIso]; exact edgeIndex_mk _ _ _
  have hE₃ : M₀.edgeIndex ⟨_, hs₃⟩ =
    {l | N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l}.ncard := by
    rw [← f.edgeIndex_toGraphIso]; exact edgeIndex_mk _ _ _
  have hV : M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ =
        {l | N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l}.ncard := by
    rw [← f.vertexIndex_toGraphIso]; exact vertexIndex_mk _ _ _ _
  obtain ⟨jε', hjε'⟩ := Set.ncard_eq_one.mp (hEε ▸ hε1)
  have hone : ∀ l, N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jε) l ↔ l = jε' := fun l ↦ by
    have := Set.ext_iff.mp hjε' l
    simpa using this
  have hcovA : ∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l →
        N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jε) l ∨
          N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l := by
    have hsub : {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jε) l} ∪ {l |
      N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l} ⊆ {l | N.limit.vertexRel
        (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l} :=
      Set.union_subset (fun l hl ↦ hεA l hl) (fun l hl ↦ h3A l hl)
    have heq := Set.eq_of_subset_of_ncard_le hsub (by
      rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun l h₁ h₂ ↦ hdisj l ⟨h₁, h₂⟩)
        (Set.toFinite _) (Set.toFinite _), ← hEε, ← hE₃, ← hV, ← hA, hε1, add_comm])
      (Set.toFinite _)
    exact fun l hl ↦ (Set.ext_iff.mp heq l).mpr hl
  have hε : ∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l →
        (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jε) l ↔
          ¬ N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l) := fun l hl ↦
    ⟨fun h₁ h₂ ↦ hdisj l ⟨h₁, h₂⟩, fun h₂ ↦ (hcovA l hl).resolve_right h₂⟩
  -- the middle vertex: `E_ε` and one sheet `α` of `E₃`
  obtain ⟨i₁, hl₁⟩ := exists_isLink_middle hlink hn hkm hεm
  obtain ⟨i₃, hl₃⟩ := exists_isLink_middle hlink hn hkm h3m
  obtain ⟨σε, hσε, hσεm⟩ := exists_snd_eq_mk_of_isLink hl₁
  obtain ⟨α, hα, hαm⟩ := exists_snd_eq_mk_of_isLink hl₃
  have hσε' := (hSε σε).mp hσε
  have hα' := (hS₃ α).mp hα
  have hne : σε ≠ α := fun h' ↦ hdisj σε ⟨hσε', h' ▸ hα'⟩
  have hσj : σε = jε' := (hone σε).mp hσε'
  subst hσj
  have hSm : ∀ l, (B km).val.2 = Quotient.mk _ l ↔ l = σε ∨ l = α := by
    obtain ⟨zm, qm, hBm⟩ := exists_eq_mk (B km)
    have hc : {l | (B km).val.2 = Quotient.mk _ l} = {σε, α} := by
      refine (Set.eq_of_subset_of_ncard_le (by rintro l (rfl | rfl); exacts [hσεm, hαm]) ?_
        (Set.toFinite _)).symm
      rw [Set.ncard_pair hne, ← hkm2, hBm, vertexIndex_mk]
      apply le_of_eq
      congr 1
      ext l
      exact ⟨fun h' ↦ Quotient.exact h', fun h' ↦ Quotient.sound h'⟩
    intro l
    have := Set.ext_iff.mp hc l
    simpa using this
  have hzε := hends κε
  refine ⟨hε, fun j k hj hk ↦ ?_, α, h3A α hα', hα', fun j k hj hk ↦ ?_⟩
  · rw [vertexRel_iff_of_cover3 h huv hM hg N hN f hxy i₀ hBr hcov (hends κ₃) hj]
    simp only [hSε, hS₃, hzo, true_and, hzℓ, false_and, or_false]
    constructor
    · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Iff.rfl
      · exact iff_of_false (fun h' ↦ hdisj j ⟨h1, h'⟩) (fun h' ↦ hdisj k ⟨h2, h'⟩)
      · exact iff_of_true h1 h2
    · intro H
      by_cases h3 : N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j
      · exact .inr (.inr ⟨h3, H.mp h3⟩)
      · have h1 := (hcovA j hj).resolve_right h3
        have h2 := (hcovA k hk).resolve_right fun h' ↦ h3 (H.mpr h')
        exact .inl (((hone j).mp h1).trans ((hone k).mp h2).symm)
  · rw [vertexRel_iff_of_cover3 h huv hM hg N hN f hxy i₀ hBr hcov (hends km) hj]
    have hεm' : (B κε).val.1 ≠ (B km).val.1 := fun h' ↦ hzℓ (h'.symm.trans hzo)
    simp only [hSm, hεm', Ne.symm hzℓ, false_and, true_and, false_or, hone]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- On a set `A` with one sheet off `S`, `j = k ∨ (S j ∧ S k)` is `S j ↔ S k`. -/
theorem eq_or_and_iff_iff {A S : Fin d → Prop}
    (hsame : ∀ a b, A a → ¬ S a → A b → ¬ S b → a = b) {j k : Fin d} (hj : A j) (hk : A k) :
    (j = k ∨ (S j ∧ S k)) ↔ (S j ↔ S k) := by
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    exacts [Iff.rfl, iff_of_true h1 h2]
  · intro H
    by_cases hS : S j
    · exact .inr ⟨hS, H.mp hS⟩
    · exact .inl (hsame j k hj hS hk fun h' ↦ hS (H.mpr h'))

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A set `A` of sheets with `|A| = |S| + 1`, `S ⊆ A`, has one sheet off `S`. -/
theorem eq_of_ncard_eq_add_one {A S : Fin d → Prop} (hSA : ∀ l, S l → A l)
    (hc : {l | A l}.ncard = {l | S l}.ncard + 1) :
    ∀ a b, A a → ¬ S a → A b → ¬ S b → a = b := by
  have hone : ({l | A l} \ {l | S l}).ncard ≤ 1 := by
    rw [Set.ncard_sdiff (s := {l | S l}) (t := {l | A l}) (fun l hl ↦ hSA l hl)
      (Set.toFinite _)]
    omega
  exact fun a b ha ha' hb hb' ↦
    (Set.ncard_le_one_iff (Set.toFinite _)).mp hone ⟨ha, ha'⟩ ⟨hb, hb'⟩

/-- DV19, §6.7, Case {w2-r2-nd3}, Position II.1 (L3640–3700), the relations on the class `A` of
`f(A₀)`: one picture edge from `B κ₁ ∋ e₁, e₂` (size `k₁ + k₂`) to `B κ₃` (`|B κ₃| = |A₀|`). With
Cardinality M both relations are whole; with Cardinality P the one over the end of `B κ₁` has the
classes `E₁ ∪ E₂` and the one sheet of `A` off it. -/
theorem R2.ii1_rel (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin (n + 1) → V(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    (hends : ∀ κ, (B κ).val.1 = x ∨ (B κ).val.1 = y)
    {p : E(T.contract {t.val})} {j₁ j₂ : Fin d}
    (hs₁ : (⟨p, Quotient.mk _ j₁⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph))
    (hs₂ : (⟨p, Quotient.mk _ j₂⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph)) (h12 : ¬ M₀.edgeRel p j₁ j₂) {κ₁ κ₃ : Fin (n + 1)}
    (hcov : ∀ κ, κ = κ₁ ∨ κ = κ₃)
    (hi₁ : N.datum.graph.Inc
      ⟨ofContractEdge (f.tree.edgeEquiv p), Quotient.mk _ (f.edgePerm p j₁)⟩ (B κ₁).val)
    (hi₂ : N.datum.graph.Inc
      ⟨ofContractEdge (f.tree.edgeEquiv p), Quotient.mk _ (f.edgePerm p j₂)⟩ (B κ₁).val)
    (hz₁₃ : (B κ₁).val.1 ≠ (B κ₃).val.1)
    (hk₁ : N.datum.vertexIndex (B κ₁) = M₀.edgeIndex ⟨_, hs₁⟩ + M₀.edgeIndex ⟨_, hs₂⟩)
    (hk₃ : N.datum.vertexIndex (B κ₃) =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩)
    {z : V(N.tree)} (hz : z = x ∨ z = y) {j k : Fin d}
    (hj : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j) (hk : N.limit.vertexRel (f.tree.vertexEquiv
        (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) k) :
    (M₀.edgeIndex ⟨_, hs₁⟩ + M₀.edgeIndex ⟨_, hs₂⟩ =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ → N.datum.vertexRel z j k) ∧
    (M₀.edgeIndex ⟨_, hs₁⟩ + M₀.edgeIndex ⟨_, hs₂⟩ + 1 =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ →
      (N.datum.vertexRel z j k ↔ ((B κ₁).val.1 = z →
        ((N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) j ∨
          N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j) ↔
          (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) k ∨
            N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k))))) := by
  classical
  refine ⟨fun hA ↦ vertexRel_of_index_eq_of_index_eq h huv hM hg N hN f hxy i₀ hBr hends hz₁₃
    (hk₁.trans hA) hk₃ hz hj hk, fun hA ↦ ?_⟩
  have hS₃ := snd_eq_mk_iff_of_index_eq_vertexIndex h huv hM hg N hN f hxy i₀ hBr (hends κ₃) hk₃
  have hE : ∀ (js : Fin d) (hs : (⟨p, Quotient.mk _ js⟩ : Σ e : E(T.contract {t.val}), Quotient
    (M₀.edgeRel e)) ∈
      E(M₀.graph)), M₀.edgeIndex ⟨_, hs⟩ =
      {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p js) l}.ncard := fun js hs ↦ by
    rw [← f.edgeIndex_toGraphIso]; exact edgeIndex_mk _ _ _
  have hV : M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ =
        {l | N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l}.ncard := by
    rw [← f.vertexIndex_toGraphIso]; exact vertexIndex_mk _ _ _ _
  -- `B κ₁` has the sheets `E₁ ∪ E₂`
  have hS₁ : ∀ l, (B κ₁).val.2 = Quotient.mk _ l ↔
    (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) l ∨
      N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l) := by
    have hsub : {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) l} ∪ {l |
      N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l} ⊆
        {l | (B κ₁).val.2 = Quotient.mk _ l} := Set.union_subset
      (fun l hl ↦ snd_eq_mk_of_inc N hi₁ hl) (fun l hl ↦ snd_eq_mk_of_inc N hi₂ hl)
    obtain ⟨z₁, q₁, hB₁⟩ := exists_eq_mk (B κ₁)
    have heq := Set.eq_of_subset_of_ncard_le hsub (by
      rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun l h₁ h₂ ↦ not_edgeRel_and f h12 l ⟨h₁, h₂⟩)
        (Set.toFinite _) (Set.toFinite _), ← hE j₁ hs₁, ← hE j₂ hs₂, ← hk₁, hB₁, vertexIndex_mk]
      apply le_of_eq
      congr 1
      ext l
      exact ⟨fun h' ↦ Quotient.exact h', fun h' ↦ Quotient.sound h'⟩) (Set.toFinite _)
    intro l
    exact (Set.ext_iff.mp heq l).symm
  have hsame := eq_of_ncard_eq_add_one (A := N.limit.vertexRel (f.tree.vertexEquiv (contractVertex
    {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀))
    (S := fun l ↦ N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) l ∨
      N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l)
    (fun l hl ↦ vertexRel_of_snd_eq_mk h huv hM hg N hN f hxy i₀ hBr (hends κ₁) ((hS₁ l).mpr hl))
    (by
      rw [← hV, ← hA, Set.ofPred_or, Set.ncard_union_eq (Set.disjoint_left.mpr fun l h₁ h₂ ↦
        not_edgeRel_and f h12 l ⟨h₁, h₂⟩) (Set.toFinite _) (Set.toFinite _), ← hE j₁ hs₁,
        ← hE j₂ hs₂])
  rw [vertexRel_iff_of_cover3 h huv hM hg N hN f hxy i₀ hBr (κ₁ := κ₁) (κ₂ := κ₃) (κ₃ := κ₃)
    (fun κ ↦ (hcov κ).elim .inl fun h' ↦ .inr (.inl h')) hz hj]
  simp only [hS₁, hS₃]
  by_cases hzz : (B κ₁).val.1 = z
  · have h3 : (B κ₃).val.1 ≠ z := fun h' ↦ hz₁₃ (hzz.trans h'.symm)
    simp only [hzz, h3, true_and, false_and, or_false, forall_const]
    exact eq_or_and_iff_iff hsame hj hk
  · have h3 : (B κ₃).val.1 = z := by
      rcases hz with rfl | rfl <;> rcases hends κ₁ with h1 | h1 <;> rcases hends κ₃ with h2 | h2 <;>
        first | exact h2 | exact absurd h1 hzz | exact absurd (h1.trans h2.symm) hz₁₃
    exact iff_of_true (.inr (.inr (.inl ⟨h3, hj, hk⟩))) fun h' ↦ absurd h' hzz

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The number of sheets of a vertex is its index. -/
theorem ncard_snd_eq_mk {L : M.Labelling m m} {N : CompatibleMember L M₀} (V : V(N.datum.graph)) :
    {l | V.val.2 = Quotient.mk _ l}.ncard = N.datum.vertexIndex V := by
  obtain ⟨z, q, rfl⟩ := exists_eq_mk V
  rw [vertexIndex_mk]
  congr 1
  ext l
  exact ⟨fun h' ↦ Quotient.exact h', fun h' ↦ Quotient.sound h'⟩

/-- DV19, §6.7, Case {w2-r2-nd3}, Positions II.2 and II.2' (L3700–3760), the relations on the
class `A` of `f(A₀)`: `B κ₃ ∋ e₃` in the middle, the leaves `B κo ∋ eo` and `B κl ∋ el` (`eo`, `el`
above `p`, `|B κl| = kl`, the picture edge at `B κl` of size `kl`) over the other end. With
Cardinality M: `B κo = Eo`, `B κl = El ⊆ E₃ = B κ₃`, so the classes are `Eo`, `El` over the leaf
end and `E₃`, `{j'}` over the other, with `j' ∈ Eo`. With Cardinality P: `B κ₃ = A`, and the
classes over the leaf end are `El` and its complement. -/
theorem R2.ii2_rel (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus) {L : M.Labelling m m}
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) (i₀ : Fin d) {n : ℕ}
    {B : Fin (n + 1) → V(N.datum.graph)} {e₀ : Fin n → E(N.datum.graph)}
    (hBr : ∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩) ∧ ¬ N.datum.graph.IsDanglingVertex A.val)
    (hBi : Function.Injective B) (hends : ∀ κ, (B κ).val.1 = x ∨ (B κ).val.1 = y)
    (hlink : ∀ i, N.datum.graph.IsLink (e₀ i).val (B i.castSucc).val (B i.succ).val)
    (hn : n = 2) {p q : E(T.contract {t.val})} {jo jl j₃ : Fin d}
    (hso : (⟨p, Quotient.mk _ jo⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph))
    (hsl : (⟨p, Quotient.mk _ jl⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph))
    (hs₃ : (⟨q, Quotient.mk _ j₃⟩ : Σ e : E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph)) (hol : ¬ M₀.edgeRel p jo jl)
    {κo κl κ₃ : Fin (n + 1)} (hk3m : κ₃.val = 1) (hol' : κo ≠ κl) (hl3 : κl ≠ κ₃)
    (hio : N.datum.graph.Inc
      ⟨ofContractEdge (f.tree.edgeEquiv p), Quotient.mk _ (f.edgePerm p jo)⟩ (B κo).val)
    (hil : N.datum.graph.Inc
      ⟨ofContractEdge (f.tree.edgeEquiv p), Quotient.mk _ (f.edgePerm p jl)⟩ (B κl).val)
    (hi₃ : N.datum.graph.Inc
      ⟨ofContractEdge (f.tree.edgeEquiv q), Quotient.mk _ (f.edgePerm q j₃)⟩ (B κ₃).val)
    (hcov : ∀ κ, κ = κo ∨ κ = κl ∨ κ = κ₃)
    (hzol : (B κo).val.1 = (B κl).val.1) (hzo3 : (B κo).val.1 ≠ (B κ₃).val.1)
    (hk₃ : N.datum.vertexIndex (B κ₃) = M₀.edgeIndex ⟨_, hs₃⟩) {s : ℕ} {il : Fin n}
    (hilB : N.datum.graph.Inc (e₀ il).val (B κl).val) (hesl : N.datum.edgeIndex (e₀ il) =
      M₀.edgeIndex ⟨_, hsl⟩)
    (hkl : N.datum.vertexIndex (B κl) = M₀.edgeIndex ⟨_, hsl⟩)
    (hko : (N.datum.vertexIndex (B κo) = M₀.edgeIndex ⟨_, hso⟩ ∧ s + 1 = M₀.edgeIndex ⟨_, hso⟩) ∨
      (N.datum.vertexIndex (B κo) = s ∧ M₀.edgeIndex ⟨_, hso⟩ + 1 = s))
    (hs : s + M₀.edgeIndex ⟨_, hsl⟩ = M₀.edgeIndex ⟨_, hs₃⟩) {z : V(N.tree)} (hz : z = x ∨ z =
      y) {j k : Fin d}
    (hj : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j) (hk : N.limit.vertexRel (f.tree.vertexEquiv
        (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) k) :
    (M₀.edgeIndex ⟨_, hs₃⟩ + 1 = M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ → M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = M₀.edgeIndex ⟨_, hso⟩ + M₀.edgeIndex ⟨_, hsl⟩ →
      (N.datum.vertexRel z j k ↔ ((B κo).val.1 = z →
        (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jo) j ↔
          N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jo) k)) ∧
        ((B κ₃).val.1 = z → (N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j ↔
          N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) k))) ∧
      ∃ j', N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j' ∧
        ¬ N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j' ∧
          N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jo) j' ∧
        ∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l →
        ¬ N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l → l = j') ∧
    (M₀.edgeIndex ⟨_, hs₃⟩ = M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ → M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = M₀.edgeIndex ⟨_, hso⟩ + M₀.edgeIndex ⟨_, hsl⟩ + 1 →
      (N.datum.vertexRel z j k ↔ ((B κl).val.1 = z →
        (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jl) j ↔
          N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jl) k)))) := by
  classical
  have hE : ∀ (s' : E(T.contract {t.val})) (js : Fin d) (hs' : (⟨s', Quotient.mk _ js⟩ : Σ e :
    E(T.contract {t.val}), Quotient (M₀.edgeRel e)) ∈
      E(M₀.graph)),
      M₀.edgeIndex ⟨_, hs'⟩ =
        {l | N.limit.edgeRel (f.tree.edgeEquiv s') (f.edgePerm s' js) l}.ncard := fun s' js hs' ↦ by
    rw [← f.edgeIndex_toGraphIso]; exact edgeIndex_mk _ _ _
  have hV : M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ =
        {l | N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l}.ncard := by
    rw [← f.vertexIndex_toGraphIso]; exact vertexIndex_mk _ _ _ _
  have hSl := snd_eq_mk_iff_of_index_eq_edgeIndex N f hsl hil hkl
  have hlA : ∀ l, N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jl) l →
    N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l := fun l hl ↦
    vertexRel_of_snd_eq_mk h huv hM hg N hN f hxy i₀ hBr (hends κl) ((hSl l).mpr hl)
  have hz3 : (B κl).val.1 ≠ (B κ₃).val.1 := hzol ▸ hzo3
  refine ⟨fun hA hA' ↦ ?_, fun hA hA' ↦ ?_⟩
  · -- Cardinality M
    have hko' : N.datum.vertexIndex (B κo) = M₀.edgeIndex ⟨_, hso⟩ := by
      rcases hko with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · omega
    have hSo := snd_eq_mk_iff_of_index_eq_edgeIndex N f hso hio hko'
    have hS₃ := snd_eq_mk_iff_of_index_eq_edgeIndex N f hs₃ hi₃ hk₃
    have hoA : ∀ l, N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jo) l →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l := fun l hl ↦
      vertexRel_of_snd_eq_mk h huv hM hg N hN f hxy i₀ hBr (hends κo) ((hSo l).mpr hl)
    have h3A : ∀ l, N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l := fun l hl ↦
      vertexRel_of_snd_eq_mk h huv hM hg N hN f hxy i₀ hBr (hends κ₃) ((hS₃ l).mpr hl)
    have hcovA : ∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l →
        N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jo) l ∨
          N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jl) l := fun l hl ↦
      edgeRel_or_of_index_add f i₀ hso hsl hol hoA hlA hA'.symm hl
    have hdisj := not_edgeRel_and f hol
    -- `El ⊆ E₃`, along the picture edge at `B κl`
    have hl3' : ∀ l, N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jl) l →
      N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l := fun l hl ↦ (hS₃ l).mp
      (snd_eq_mk_of_isLink (isLink_middle_of_inc hBi hlink hn hk3m hl3 hilB) hSl
        (hesl.trans (hE p jl hsl)) hl)
    have hsame := eq_of_ncard_eq_add_one h3A (by rw [← hV, ← hE q j₃ hs₃, hA])
    obtain ⟨j', hj'⟩ : ∃ j', N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j' ∧
        ¬ N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j' := by
      by_contra hno
      push Not at hno
      have hsub : {l | N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) l} ⊆
          {l | N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l} := fun l hl ↦ hno l hl
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [← hV, ← hE q j₃ hs₃] at this
      omega
    refine ⟨?_, j', hj'.1, hj'.2, (hcovA j' hj'.1).resolve_right fun h' ↦ hj'.2 (hl3' j' h'),
      fun l hl hl' ↦ hsame l j' hl hl' hj'.1 hj'.2⟩
    rw [vertexRel_iff_of_cover3 h huv hM hg N hN f hxy i₀ hBr hcov hz hj]
    simp only [hSo, hSl, hS₃, ← hzol]
    by_cases hzz : (B κo).val.1 = z
    · have h3 : (B κ₃).val.1 ≠ z := fun h' ↦ hzo3 (hzz.trans h'.symm)
      simp only [hzz, h3, true_and, false_and, or_false, forall_const, IsEmpty.forall_iff,
        and_true]
      constructor
      · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Iff.rfl
        · exact iff_of_true h1 h2
        · exact iff_of_false (fun h' ↦ hdisj j ⟨h', h1⟩) (fun h' ↦ hdisj k ⟨h', h2⟩)
      · intro H
        rcases hcovA j hj with h1 | h1
        · exact .inr (.inl ⟨h1, H.mp h1⟩)
        · rcases hcovA k hk with h2 | h2
          · exact absurd (H.mpr h2) fun h' ↦ hdisj j ⟨h', h1⟩
          · exact .inr (.inr ⟨h1, h2⟩)
    · have h3 : (B κ₃).val.1 = z := by
        rcases hz with rfl | rfl <;> rcases hends κo with h1 | h1 <;>
          rcases hends κ₃ with h2 | h2 <;>
          first | exact h2 | exact absurd h1 hzz | exact absurd (h1.trans h2.symm) hzo3
      simp only [hzz, h3, false_and, true_and, false_or, IsEmpty.forall_iff, forall_const,
        true_and]
      exact eq_or_and_iff_iff hsame hj hk
  · -- Cardinality P
    have hko' : N.datum.vertexIndex (B κo) = M₀.edgeIndex ⟨_, hso⟩ + 1 := by
      rcases hko with ⟨-, h1⟩ | ⟨h1, h2⟩
      · omega
      · omega
    have hS₃ := snd_eq_mk_iff_of_index_eq_vertexIndex h huv hM hg N hN f hxy i₀ hBr (hends κ₃)
      (hk₃.trans hA)
    have hoA : ∀ l, (B κo).val.2 = Quotient.mk _ l →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l := fun l hl ↦
      vertexRel_of_snd_eq_mk h huv hM hg N hN f hxy i₀ hBr (hends κo) hl
    have hdisj : ∀ l, ¬ ((B κo).val.2 = Quotient.mk _ l ∧
      N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jl) l) := fun l ⟨h₁, h₂⟩ ↦
      hol' (hBi (eq_of_fst_eq_of_snd_eq_mk hzol h₁ ((hSl l).mpr h₂)))
    have hcovA : ∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) l →
        (B κo).val.2 = Quotient.mk _ l ∨
          N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jl) l := by
      have hsub : {l | (B κo).val.2 =
        Quotient.mk _ l} ∪ {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jl) l} ⊆
          {l | N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) (f.vertexPerm
            (contractVertex {t.val} u) i₀) l} :=
        Set.union_subset (fun l hl ↦ hoA l hl) (fun l hl ↦ hlA l hl)
      have heq := Set.eq_of_subset_of_ncard_le hsub (by
        rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun l h₁ h₂ ↦ hdisj l ⟨h₁, h₂⟩)
          (Set.toFinite _) (Set.toFinite _), ncard_snd_eq_mk, ← hE p jl hsl, ← hV, hko', hA'];
            omega)
        (Set.toFinite _)
      exact fun l hl ↦ (Set.ext_iff.mp heq l).mpr hl
    rw [vertexRel_iff_of_cover3 h huv hM hg N hN f hxy i₀ hBr hcov hz hj]
    simp only [hSl, hS₃, ← hzol]
    by_cases hzz : (B κo).val.1 = z
    · have h3 : (B κ₃).val.1 ≠ z := fun h' ↦ hzo3 (hzz.trans h'.symm)
      simp only [hzz, h3, true_and, false_and, or_false, forall_const]
      constructor
      · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Iff.rfl
        · exact iff_of_false (fun h' ↦ hdisj j ⟨h1, h'⟩) (fun h' ↦ hdisj k ⟨h2, h'⟩)
        · exact iff_of_true h1 h2
      · intro H
        by_cases h1 : N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jl) j
        · exact .inr (.inr ⟨h1, H.mp h1⟩)
        · exact .inr (.inl ⟨(hcovA j hj).resolve_right h1,
            (hcovA k hk).resolve_right fun h' ↦ h1 (H.mpr h')⟩)
    · have h3 : (B κ₃).val.1 = z := by
        rcases hz with rfl | rfl <;> rcases hends κo with h1 | h1 <;>
          rcases hends κ₃ with h2 | h2 <;>
          first | exact h2 | exact absurd h1 hzz | exact absurd (h1.trans h2.symm) hzo3
      exact iff_of_true (.inr (.inr (.inr ⟨h3, hj, hk⟩))) fun h' ↦ absurd h' hzz

end W2

end GluingDatum

end DV19
