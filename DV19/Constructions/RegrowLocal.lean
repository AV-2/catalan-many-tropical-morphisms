/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.DanglingSide
public import DV19.Constructions.RegrowFD
public import DV19.Constructions.LocalPicture
public import DV19.Gluing.Relabel

/-!
# Local structure of regrown members

DV19, §6.4 and §6.7: for a member `D = regrowDatum R` on `T_S = T₀.regrow w₀ S`, the edges at the
new vertices `[u, i]` (`u = some w₀`) and `[v, i]` (`v = none`), and criteria for the new
vertices and edges to be (non-)dangling, read off at one end, together with the transfer lemmas
(Constructions/RegrowFD). They feed the hypotheses of `danglingNoGlue_regrowDatum` and
`card_edgeSet_combinatorialType_regrowDatum_eq` in the E rows of §6.7.

## Main results

* `DV19.GluingDatum.side_regrow_some`: the side `S^(q)` of a regrown member at `some w₀` is `S`.
* `DV19.GluingDatum.forall_inc_regrow_some_self`, `.forall_inc_regrow_none`: the edges at `[u, i]`
  and `[v, i]`; `inc_regrowNewEdge_some_self` etc. the converse.
* `DV19.GluingDatum.not_isDanglingVertex_regrow_some_self`, `.not_isDanglingVertex_regrow_none`.
* `DV19.GluingDatum.not_isDanglingEdge_regrowNewEdge_of_some_self` (`_of_none`): `[t₁, i]` is not
  dangling when one end has exactly one other non-dangling edge; `isDanglingEdge_regrowNewEdge_of_…`
  when the other edges at one end are all dangling.
* `DV19.mem_chain_of_inc_of_forall`, `DV19.GluingDatum.mem_chain_regrowNewEdge_of_some_self`
  (`_of_none`), `.forall_exists_not_mem_edgesAbove_regrow`: no edge of `H` lies wholly above `t₁`.
* `DV19.GluingDatum.danglingNoGlue_regrowDatum_of_two_le`: dangling-no-glue from "a new cell whose
  class has two elements is not dangling".
* `DV19.GluingDatum.CompatibleMember.regrowVia`, `.regrowVia_spec`, `side_regrowVia_some`: a member
  regrown from a copy `M₀' ≅ M₀` (e.g. `relabelBranch`), compatible with `L` through the copy.
* `DV19.GluingDatum.mem_edgesAboveInto_regrowVia_iff`: the new edges above `[w₀, i₀]` are the
  `[t₁, k]` with `k ∼w₀ i₀`; `HasPictureVia.two_le_length`, `.length_le_one`,
  `.exists_mem_edgeData`: reading the picture's edges off them.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

section RegrowSide

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {S : Set β} {hw : w ∈ V(T.contract {t.val})}

/-- DV19, §6.4: the side `S^(q)` of a regrown member at its new vertex `some w₀` is `S` (among the
edges at `w₀`). -/
theorem side_regrow_some [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (R : RegrowSetoids M₀ w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g)
    (s : E(T.contract {t.val})) :
    s ∈ (CompatibleMember.regrow L hM h hg hH R hP).side (isoRegrowLimit (M₀ := M₀) hw)
      ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ ↔
      (T.contract {t.val}).Inc s.val w ∧ s.val ∈ S := by
  change ((T.contract {t.val}).regrow w S).Inc
    (ofContractEdge ((contractRegrowIso (S := S) hw).symm.edgeEquiv s)).val (some w) ↔ _
  rw [Graph.Iso.symm_edgeEquiv]
  change ((T.contract {t.val}).regrow w S).Inc (some s.val) (some w) ↔ _
  rw [regrow_inc_some_some]
  exact ⟨fun h ↦ ⟨h.1, h.2 rfl⟩, fun h ↦ ⟨h.1, fun _ ↦ h.2⟩⟩

end RegrowSide

section RegrowInc

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} {w : α} {S : Set β}
  {hw : w ∈ V(T₀)}

/-- The edges of a regrown member at a vertex `[u, i]` above `u = some w₀`: the classes `[t₁, k]`
and `[e, k]` (`e ∈ S` at `w₀`) for `k ∼u i`. -/
theorem forall_inc_regrow_some_self (R : RegrowSetoids M₀ w S hw) (i : Fin d)
    {P : (Σ s : E(T₀.regrow w S), Quotient ((regrowDatum R).edgeRel s)) → Prop}
    (hnew : ∀ k, R.ru i k → P ⟨regrowNewEdge S hw, Quotient.mk _ k⟩)
    (hS : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∈ S → ∀ k, R.ru i k →
      P ⟨⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩, Quotient.mk _ k⟩)
    (e : Σ s : E(T₀.regrow w S), Quotient ((regrowDatum R).edgeRel s))
    (he : (regrowDatum R).graph.Inc e
      ⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ i⟩) : P e := by
  obtain ⟨⟨s, hs⟩, b⟩ := e
  rw [graph_inc] at he
  obtain ⟨hinc, k, hk, hki⟩ := he
  change Quotient.mk _ k = b at hk
  subst hk
  have hr : R.ru i k := by
    have h := Quotient.exact hki
    change regrowVertexRel M₀ w S R.ru R.rv ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ k i at h
    rw [regrowVertexRel_self] at h
    exact R.ru.symm h
  cases s with
  | none => exact hnew k hr
  | some e' =>
    obtain ⟨h₁, h₂⟩ := regrow_inc_some_some.mp hinc
    exact hS ⟨e', h₁.edge_mem⟩ h₁ (h₂ rfl) k hr

/-- The edges of a regrown member at a vertex `[v, i]` above `v = none`: the classes `[t₁, k]`
and `[e, k]` (`e ∉ S` at `w₀`) for `k ∼v i`. -/
theorem forall_inc_regrow_none (R : RegrowSetoids M₀ w S hw) (i : Fin d)
    {P : (Σ s : E(T₀.regrow w S), Quotient ((regrowDatum R).edgeRel s)) → Prop}
    (hnew : ∀ k, R.rv i k → P ⟨regrowNewEdge S hw, Quotient.mk _ k⟩)
    (hS : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∉ S → ∀ k, R.rv i k →
      P ⟨⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩, Quotient.mk _ k⟩)
    (e : Σ s : E(T₀.regrow w S), Quotient ((regrowDatum R).edgeRel s))
    (he : (regrowDatum R).graph.Inc e ⟨⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩,
      Quotient.mk _ i⟩) : P e := by
  obtain ⟨⟨s, hs⟩, b⟩ := e
  rw [graph_inc] at he
  obtain ⟨hinc, k, hk, hki⟩ := he
  change Quotient.mk _ k = b at hk
  subst hk
  have hr : R.rv i k := R.rv.symm (Quotient.exact hki)
  cases s with
  | none => exact hnew k hr
  | some e' =>
    obtain ⟨h₁, h₂⟩ := regrow_inc_some_none.mp hinc
    exact hS ⟨e', h₁.edge_mem⟩ h₁ h₂ k hr

/-- The new edge `[t₁, k]` is at `[u, i]` for `k ∼u i`. -/
theorem inc_regrowNewEdge_some_self (R : RegrowSetoids M₀ w S hw) {i k : Fin d}
    (h : R.ru i k) :
    (regrowDatum R).graph.Inc ⟨regrowNewEdge S hw, Quotient.mk _ k⟩
      ⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ i⟩ := by
  refine (regrowDatum R).graph_inc.mpr
    ⟨regrow_inc_none.mpr ⟨hw, .inl rfl⟩, k, rfl, Quotient.sound ?_⟩
  change regrowVertexRel M₀ w S R.ru R.rv ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ k i
  rw [regrowVertexRel_self]
  exact R.ru.symm h

/-- The new edge `[t₁, k]` is at `[v, i]` for `k ∼v i`. -/
theorem inc_regrowNewEdge_none (R : RegrowSetoids M₀ w S hw) {i k : Fin d} (h : R.rv i k) :
    (regrowDatum R).graph.Inc ⟨regrowNewEdge S hw, Quotient.mk _ k⟩
      ⟨⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩, Quotient.mk _ i⟩ :=
  (regrowDatum R).graph_inc.mpr
    ⟨regrow_inc_none.mpr ⟨hw, .inr rfl⟩, k, rfl, Quotient.sound (R.rv.symm h)⟩

/-- An edge `[e, k]`, `e ∈ S` at `w₀`, is at `[u, i]` for `k ∼u i`. -/
theorem inc_regrow_some_some_self (R : RegrowSetoids M₀ w S hw) {e : E(T₀)}
    (he : T₀.Inc e.val w) (heS : e.val ∈ S) {i k : Fin d} (h : R.ru i k) :
    (regrowDatum R).graph.Inc ⟨⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩,
      Quotient.mk _ k⟩ ⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ i⟩ := by
  refine (regrowDatum R).graph_inc.mpr
    ⟨regrow_inc_some_some.mpr ⟨he, fun _ ↦ heS⟩, k, rfl, Quotient.sound ?_⟩
  change regrowVertexRel M₀ w S R.ru R.rv ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ k i
  rw [regrowVertexRel_self]
  exact R.ru.symm h

/-- An edge `[e, k]`, `e ∉ S` at `w₀`, is at `[v, i]` for `k ∼v i`. -/
theorem inc_regrow_some_none (R : RegrowSetoids M₀ w S hw) {e : E(T₀)}
    (he : T₀.Inc e.val w) (heS : e.val ∉ S) {i k : Fin d} (h : R.rv i k) :
    (regrowDatum R).graph.Inc ⟨⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩,
      Quotient.mk _ k⟩
      ⟨⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩, Quotient.mk _ i⟩ :=
  (regrowDatum R).graph_inc.mpr
    ⟨regrow_inc_some_none.mpr ⟨he, heS⟩, k, rfl, Quotient.sound (R.rv.symm h)⟩

end RegrowInc

section RegrowDangling

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} {w : α} {S : Set β}
  {hw : w ∈ V(T₀)} [T₀.Loopless]

omit [T₀.Loopless] in
/-- The edges `[e, k]` and `[e, j]` of a regrown member are equal when `k ∼e j`. -/
theorem regrow_some_mk_eq (R : RegrowSetoids M₀ w S hw) (e : E(T₀)) {j k : Fin d}
    (h : M₀.edgeRel e j k) :
    (⟨⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩, Quotient.mk _ k⟩ :
      Σ s : E(T₀.regrow w S), Quotient ((regrowDatum R).edgeRel s)) =
      ⟨⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩, Quotient.mk _ j⟩ := by
  refine congrArg (Sigma.mk _) (Quotient.sound ?_)
  change regrowEdgeRel M₀ w S R.rt ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩ k j
  rw [regrowEdgeRel_some _ e.prop]
  exact (M₀.edgeRel e).symm h

omit [T₀.Loopless] in
/-- The new edges `[t₁, k]` and `[t₁, i]` are equal when `i ∼t₁ k`. -/
theorem regrowNewEdge_mk_eq (R : RegrowSetoids M₀ w S hw) {i k : Fin d} (h : R.rt i k) :
    (⟨regrowNewEdge S hw, Quotient.mk _ k⟩ :
      Σ s : E(T₀.regrow w S), Quotient ((regrowDatum R).edgeRel s)) =
      ⟨regrowNewEdge S hw, Quotient.mk _ i⟩ :=
  congrArg (Sigma.mk _) (Quotient.sound (R.rt.symm h))

/-- A vertex `[u, i]` of a regrown member is not dangling if its class meets a non-dangling edge
`[e, j]` of `G₀` with `e ∈ S`. -/
theorem not_isDanglingVertex_regrow_some_self (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus) {i j : Fin d} (hij : R.ru i j)
    {e : E(T₀)} (he : T₀.Inc e.val w) (heS : e.val ∈ S)
    (hnd : ¬ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩) :
    ¬ (regrowDatum R).graph.IsDanglingVertex
      ⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ i⟩ :=
  not_isDanglingVertex_regrowDatum_of_inc R hgen ⟨_, (regrowDatum R).mem_vertexSet_graph _⟩
    e.prop _ j (inc_regrow_some_some_self R he heS hij) hnd

/-- A vertex `[v, i]` of a regrown member is not dangling if its class meets a non-dangling edge
`[e, j]` of `G₀` with `e ∉ S`. -/
theorem not_isDanglingVertex_regrow_none (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus) {i j : Fin d} (hij : R.rv i j)
    {e : E(T₀)} (he : T₀.Inc e.val w) (heS : e.val ∉ S)
    (hnd : ¬ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩) :
    ¬ (regrowDatum R).graph.IsDanglingVertex
      ⟨⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩, Quotient.mk _ i⟩ :=
  not_isDanglingVertex_regrowDatum_of_inc R hgen ⟨_, (regrowDatum R).mem_vertexSet_graph _⟩
    e.prop _ j (inc_regrow_some_none R he heS hij) hnd

/-- A new edge `[t₁, i]` is not dangling if at `[u, i]` there is one non-dangling edge `[e₀, j]`
(`e₀ ∈ S`) and every other edge is dangling or is `[t₁, i]`. -/
theorem not_isDanglingEdge_regrowNewEdge_of_some_self (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus) {i j : Fin d} {e₀ : E(T₀)}
    (he₀ : T₀.Inc e₀.val w) (he₀S : e₀.val ∈ S) (hij : R.ru i j)
    (hnd : ¬ M₀.graph.IsDanglingEdge ⟨e₀, Quotient.mk _ j⟩)
    (hS : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∈ S → ∀ k, R.ru i k →
      (e = e₀ ∧ M₀.edgeRel e₀ j k) ∨ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩)
    (ht : ∀ k, R.ru i k → R.rt i k ∨
      (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ k⟩) :
    ¬ (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ i⟩ := by
  refine Graph.not_isDanglingEdge_of_inc_of_forall (regrowDatum R).connected_graph
    (inc_regrow_some_some_self R he₀ he₀S hij)
    (fun h ↦ hnd ((isDanglingEdge_regrowDatum_some_iff R hgen e₀.prop _ j).mp h)) ?_
  intro f hf
  refine forall_inc_regrow_some_self R i (P := fun f ↦ f ≠ _ → f ≠ _ → _) ?_ ?_ f hf
  · intro k hk h₁ h₂
    rcases ht k hk with h | h
    · exact absurd (regrowNewEdge_mk_eq R h) h₂
    · exact h
  · intro e he heS k hk h₁ _
    rcases hS e he heS k hk with ⟨rfl, h⟩ | h
    · exact absurd (regrow_some_mk_eq R e h) h₁
    · exact (isDanglingEdge_regrowDatum_some_iff R hgen e.prop _ k).mpr h

/-- A new edge `[t₁, i]` is not dangling if at `[v, i]` there is one non-dangling edge `[e₀, j]`
(`e₀ ∉ S`) and every other edge is dangling or is `[t₁, i]`. -/
theorem not_isDanglingEdge_regrowNewEdge_of_none (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus) {i j : Fin d} {e₀ : E(T₀)}
    (he₀ : T₀.Inc e₀.val w) (he₀S : e₀.val ∉ S) (hij : R.rv i j)
    (hnd : ¬ M₀.graph.IsDanglingEdge ⟨e₀, Quotient.mk _ j⟩)
    (hS : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∉ S → ∀ k, R.rv i k →
      (e = e₀ ∧ M₀.edgeRel e₀ j k) ∨ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩)
    (ht : ∀ k, R.rv i k → R.rt i k ∨
      (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ k⟩) :
    ¬ (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ i⟩ := by
  refine Graph.not_isDanglingEdge_of_inc_of_forall (regrowDatum R).connected_graph
    (inc_regrow_some_none R he₀ he₀S hij)
    (fun h ↦ hnd ((isDanglingEdge_regrowDatum_some_iff R hgen e₀.prop _ j).mp h)) ?_
  intro f hf
  refine forall_inc_regrow_none R i (P := fun f ↦ f ≠ _ → f ≠ _ → _) ?_ ?_ f hf
  · intro k hk h₁ h₂
    rcases ht k hk with h | h
    · exact absurd (regrowNewEdge_mk_eq R h) h₂
    · exact h
  · intro e he heS k hk h₁ _
    rcases hS e he heS k hk with ⟨rfl, h⟩ | h
    · exact absurd (regrow_some_mk_eq R e h) h₁
    · exact (isDanglingEdge_regrowDatum_some_iff R hgen e.prop _ k).mpr h

/-- A new edge `[t₁, i]` is dangling if every other edge at `[u, i]` is dangling. -/
theorem isDanglingEdge_regrowNewEdge_of_some_self (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus) {i : Fin d}
    (hS : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∈ S → ∀ k, R.ru i k →
      M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩)
    (ht : ∀ k, R.ru i k → R.rt i k) :
    (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ i⟩ := by
  have hl : (regrowDatum R).graph.IsLink ⟨regrowNewEdge S hw, Quotient.mk _ i⟩
      ⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ i⟩
      ⟨⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩, Quotient.mk _ i⟩ :=
    (regrowDatum R).isLink_mk (regrow_isLink_none_some_none hw) i
  refine isDanglingEdge_of_forall_inc_isDanglingEdge (regrowDatum R).connected_graph hl hl.ne
    fun f hf hne ↦ ?_
  refine forall_inc_regrow_some_self R i (P := fun f ↦ f ≠ _ → _) ?_ ?_ f hf hne
  · intro k hk h
    exact absurd (regrowNewEdge_mk_eq R (ht k hk)) h
  · intro e he heS k hk _
    exact (isDanglingEdge_regrowDatum_some_iff R hgen e.prop _ k).mpr (hS e he heS k hk)

/-- A new edge `[t₁, i]` is dangling if every other edge at `[v, i]` is dangling. -/
theorem isDanglingEdge_regrowNewEdge_of_none (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus) {i : Fin d}
    (hS : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∉ S → ∀ k, R.rv i k →
      M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩)
    (ht : ∀ k, R.rv i k → R.rt i k) :
    (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ i⟩ := by
  have hl : (regrowDatum R).graph.IsLink ⟨regrowNewEdge S hw, Quotient.mk _ i⟩
      ⟨⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩, Quotient.mk _ i⟩
      ⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ i⟩ :=
    (regrowDatum R).isLink_mk (regrow_isLink_none_some_none hw).symm i
  refine isDanglingEdge_of_forall_inc_isDanglingEdge (regrowDatum R).connected_graph hl hl.ne
    fun f hf hne ↦ ?_
  refine forall_inc_regrow_none R i (P := fun f ↦ f ≠ _ → _) ?_ ?_ f hf hne
  · intro k hk h
    exact absurd (regrowNewEdge_mk_eq R (ht k hk)) h
  · intro e he heS k hk _
    exact (isDanglingEdge_regrowDatum_some_iff R hgen e.prop _ k).mpr (hS e he heS k hk)

end RegrowDangling

section RegrowChain

/-- Two non-dangling edges `f ≠ a` at `x`, all other edges at `x` dangling: `x` is divalent in the
core, so `a` lies on the chain of `f`. -/
theorem _root_.DV19.mem_chain_of_inc_of_forall {α β : Type*} {G : Graph α β} [G.Loopless]
    {a f : β} {x : α} (hfa : f ≠ a) (ha : G.Inc a x) (hf : G.Inc f x)
    (hnda : ¬ G.IsDanglingEdge a) (hndf : ¬ G.IsDanglingEdge f)
    (hrest : ∀ e, G.Inc e x → e ≠ a → e ≠ f → G.IsDanglingEdge e) : a ∈ chain G f := by
  have ha' := ha.deleteDangling hnda
  have hf' := hf.deleteDangling hndf
  have hset : G.deleteDangling.incidenceSet x = {f, a} := by
    ext e
    constructor
    · intro he
      have hG := incidenceSet_deleteDangling_subset x he
      by_contra hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      exact not_isDanglingEdge_of_mem he.edge_mem (hrest e hG hne.2 hne.1)
    · rintro (rfl | rfl)
      · exact hf'
      · exact ha'
  have hdeg : G.deleteDangling.degree x = 2 := by
    rw [degree_eq_incidenceCount, incidenceCount_def, hset, Set.ncard_pair hfa]
  exact mem_chain_of_inc hdeg hf' ha'

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} {w : α} {S : Set β}
  {hw : w ∈ V(T₀)} [T₀.Loopless]

omit [T₀.Loopless] in
/-- A new edge `[t₁, i]` is not an edge `[e, b]` above an old edge. -/
theorem regrowNewEdge_mk_ne_some (R : RegrowSetoids M₀ w S hw) (i : Fin d) {e : β}
    (he : some e ∈ E(T₀.regrow w S)) (b : Quotient ((regrowDatum R).edgeRel ⟨some e, he⟩)) :
    (⟨regrowNewEdge S hw, Quotient.mk _ i⟩ :
      Σ s : E(T₀.regrow w S), Quotient ((regrowDatum R).edgeRel s)) ≠ ⟨⟨some e, he⟩, b⟩ :=
  fun h ↦ by cases congrArg (fun x : Σ s : E(T₀.regrow w S), _ ↦ x.1.val) h

/-- Under the hypotheses of `not_isDanglingEdge_regrowNewEdge_of_some_self`, the edge `[e₀, j]` lies
on the chain of `[t₁, i]`: `[u, i]` is divalent in the core. -/
theorem mem_chain_regrowNewEdge_of_some_self (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus) {i j : Fin d} {e₀ : E(T₀)}
    (he₀ : T₀.Inc e₀.val w) (he₀S : e₀.val ∈ S) (hij : R.ru i j)
    (hnd : ¬ M₀.graph.IsDanglingEdge ⟨e₀, Quotient.mk _ j⟩)
    (hS : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∈ S → ∀ k, R.ru i k →
      (e = e₀ ∧ M₀.edgeRel e₀ j k) ∨ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩)
    (ht : ∀ k, R.ru i k → R.rt i k ∨
      (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ k⟩) :
    (⟨⟨some e₀.val, (some_mem_edgeSet_regrow hw).mpr e₀.prop⟩, Quotient.mk _ j⟩ :
      Σ s : E(T₀.regrow w S), Quotient ((regrowDatum R).edgeRel s)) ∈
      chain (regrowDatum R).graph ⟨regrowNewEdge S hw, Quotient.mk _ i⟩ := by
  refine mem_chain_of_inc_of_forall (regrowNewEdge_mk_ne_some R i _ _)
    (inc_regrow_some_some_self R he₀ he₀S hij) (inc_regrowNewEdge_some_self R (R.ru.refl i))
    (fun h ↦ hnd ((isDanglingEdge_regrowDatum_some_iff R hgen e₀.prop _ j).mp h))
    (not_isDanglingEdge_regrowNewEdge_of_some_self R hgen he₀ he₀S hij hnd hS ht) ?_
  intro f hf
  refine forall_inc_regrow_some_self R i (P := fun f ↦ f ≠ _ → f ≠ _ → _) ?_ ?_ f hf
  · intro k hk _ h₂
    rcases ht k hk with h | h
    · exact absurd (regrowNewEdge_mk_eq R h) h₂
    · exact h
  · intro e he heS k hk h₁ _
    rcases hS e he heS k hk with ⟨rfl, h⟩ | h
    · exact absurd (regrow_some_mk_eq R e h) h₁
    · exact (isDanglingEdge_regrowDatum_some_iff R hgen e.prop _ k).mpr h

/-- Under the hypotheses of `not_isDanglingEdge_regrowNewEdge_of_none`, the edge `[e₀, j]` lies on
the chain of `[t₁, i]`: `[v, i]` is divalent in the core. -/
theorem mem_chain_regrowNewEdge_of_none (R : RegrowSetoids M₀ w S hw)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus) {i j : Fin d} {e₀ : E(T₀)}
    (he₀ : T₀.Inc e₀.val w) (he₀S : e₀.val ∉ S) (hij : R.rv i j)
    (hnd : ¬ M₀.graph.IsDanglingEdge ⟨e₀, Quotient.mk _ j⟩)
    (hS : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∉ S → ∀ k, R.rv i k →
      (e = e₀ ∧ M₀.edgeRel e₀ j k) ∨ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩)
    (ht : ∀ k, R.rv i k → R.rt i k ∨
      (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ k⟩) :
    (⟨⟨some e₀.val, (some_mem_edgeSet_regrow hw).mpr e₀.prop⟩, Quotient.mk _ j⟩ :
      Σ s : E(T₀.regrow w S), Quotient ((regrowDatum R).edgeRel s)) ∈
      chain (regrowDatum R).graph ⟨regrowNewEdge S hw, Quotient.mk _ i⟩ := by
  refine mem_chain_of_inc_of_forall (regrowNewEdge_mk_ne_some R i _ _)
    (inc_regrow_some_none R he₀ he₀S hij) (inc_regrowNewEdge_none R (R.rv.refl i))
    (fun h ↦ hnd ((isDanglingEdge_regrowDatum_some_iff R hgen e₀.prop _ j).mp h))
    (not_isDanglingEdge_regrowNewEdge_of_none R hgen he₀ he₀S hij hnd hS ht) ?_
  intro f hf
  refine forall_inc_regrow_none R i (P := fun f ↦ f ≠ _ → f ≠ _ → _) ?_ ?_ f hf
  · intro k hk _ h₂
    rcases ht k hk with h | h
    · exact absurd (regrowNewEdge_mk_eq R h) h₂
    · exact h
  · intro e he heS k hk h₁ _
    rcases hS e he heS k hk with ⟨rfl, h⟩ | h
    · exact absurd (regrow_some_mk_eq R e h) h₁
    · exact (isDanglingEdge_regrowDatum_some_iff R hgen e.prop _ k).mpr h

omit [T₀.Loopless] in
/-- No edge of `H` of a regrown member lies wholly above `t₁` (the hypothesis of
`card_edgeSet_combinatorialType_regrowDatum_eq`) if the chain of every non-dangling new edge has an
edge off `t₁`. -/
theorem forall_exists_not_mem_edgesAbove_regrow (R : RegrowSetoids M₀ w S hw)
    (hT : ∀ i, ¬ (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge S hw, Quotient.mk _ i⟩ →
      ∃ a ∈ chain (regrowDatum R).graph ⟨regrowNewEdge S hw, Quotient.mk _ i⟩,
        a.1 ≠ regrowNewEdge S hw)
    (H : E(combinatorialType (regrowDatum R).graph)) :
    ∃ e ∈ H.val, e ∉ (regrowDatum R).edgesAbove (regrowNewEdge S hw) := by
  obtain ⟨e₀, he₀, hH⟩ := exists_eq_chain_of_mem_edgeSet H.prop
  rw [hH]
  by_cases h : e₀.1 = regrowNewEdge S hw
  · obtain ⟨s, b⟩ := e₀
    change s = _ at h
    subst h
    obtain ⟨i, rfl⟩ := Quotient.exists_rep b
    exact hT i (not_isDanglingEdge_of_mem he₀)
  · exact ⟨e₀, mem_chain_self he₀, h⟩

end RegrowChain

section RegrowDNG

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} {w : α} {S : Set β}
  {hw : w ∈ V(T₀)} [T₀.Loopless]

/-- DV19, §6.4: dangling-no-glue of a regrown member from its new cells, read through their
classes: a new vertex or edge whose class has at least two elements is not dangling. -/
theorem danglingNoGlue_regrowDatum_of_two_le (R : RegrowSetoids M₀ w S hw)
    (hdng₀ : M₀.toDTMorphism.DanglingNoGlue)
    (hgen : (regrowDatum R).graph.genus = M₀.graph.genus)
    (hu : ∀ i, 2 ≤ {j | R.ru i j}.ncard → ¬ (regrowDatum R).graph.IsDanglingVertex
      ⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ i⟩)
    (hv : ∀ i, 2 ≤ {j | R.rv i j}.ncard → ¬ (regrowDatum R).graph.IsDanglingVertex
      ⟨⟨none, by rw [vertexSet_regrow]; exact Set.mem_insert _ _⟩, Quotient.mk _ i⟩)
    (ht : ∀ i, 2 ≤ {j | R.rt i j}.ncard → ¬ (regrowDatum R).graph.IsDanglingEdge
      ⟨regrowNewEdge S hw, Quotient.mk _ i⟩) :
    (regrowDatum R).toDTMorphism.DanglingNoGlue := by
  refine danglingNoGlue_regrowDatum R hdng₀ hgen ?_ ?_
  · rintro ⟨⟨⟨x, hx⟩, b⟩, hB⟩ hxw hd
    obtain ⟨i, rfl⟩ := Quotient.exists_rep b
    have h1 := (regrowDatum R).vertexIndex_pos ⟨⟨⟨x, hx⟩, Quotient.mk _ i⟩, hB⟩
    rw [vertexIndex_mk] at h1 ⊢
    rcases hxw with hxw | hxw
    · change x = some w at hxw
      subst hxw
      have hset : {j | (regrowDatum R).vertexRel ⟨some w, hx⟩ i j} = {j | R.ru i j} := by
        ext j
        change regrowVertexRel M₀ w S R.ru R.rv ⟨some w, hx⟩ i j ↔ _
        rw [regrowVertexRel_self]
        rfl
      rw [hset] at h1 ⊢
      by_contra hne
      exact hu i (by omega) hd
    · change x = none at hxw
      subst hxw
      change 0 < {j | R.rv i j}.ncard at h1
      change {j | R.rv i j}.ncard = 1
      by_contra hne
      exact hv i (by omega) hd
  · rintro ⟨⟨s, b⟩, he⟩ hs hd
    change s = regrowNewEdge S hw at hs
    subst hs
    obtain ⟨i, rfl⟩ := Quotient.exists_rep b
    have h1 := (regrowDatum R).edgeIndex_pos ⟨⟨regrowNewEdge S hw, Quotient.mk _ i⟩, he⟩
    have hset : {k | Quotient.mk ((regrowDatum R).edgeRel (regrowNewEdge S hw)) k =
        Quotient.mk _ i} = {j | R.rt i j} := by
      ext j
      exact ⟨fun h ↦ R.rt.symm (Quotient.exact h), fun h ↦ Quotient.sound (R.rt.symm h)⟩
    change 0 < {k | _}.ncard at h1
    change {k | _}.ncard = 1
    rw [hset] at h1 ⊢
    by_contra hne
    exact ht i (by omega) hd

end RegrowDNG

section RegrowVia

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ M₀' : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {S : Set β} {hw : w ∈ V(T.contract {t.val})}

/-- DV19, §6.4 and Remark 72, for a member regrown from a copy `M₀' ≅ M₀`: a compatible labelling
through `φ` followed by `isoRegrowLimit`. -/
theorem exists_labelling_regrowDatum_via [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw)
    (hP : (regrowDatum R).IsPossiblyFullDim g) :
    ∃ L' : (regrowDatum R).Labelling m m, CompatibleAt L L' M₀ (M₀'.regrowLimit S hw) ∧
      CompatibleVia L L' (φ.trans (isoRegrowLimit (M₀ := M₀') hw)) := by
  refine Labelling.exists_compatibleAt_via L h (isLimit_regrowLimit R)
    (φ.trans (isoRegrowLimit hw)) hg ?_ (by omega) ?_
  · rw [hP.2.1]
    have h1 := (φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).toGraphIso.genus_eq
    rw [h1, hg, hM.2.2]
  · have h1 := hP.2.2.2.2.2.2
    have h2 := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.2.2.2
    have h3 : Nat.card E(combinatorialType M.graph) = m := by
      simpa using Nat.card_congr L.source
    omega

/-- DV19, §6.4: a possibly full-dimensional member regrown from a copy `M₀' ≅ M₀`, as a member
compatible with `L` at `t`. -/
noncomputable def CompatibleMember.regrowVia [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw)
    (hP : (regrowDatum R).IsPossiblyFullDim g) : CompatibleMember L M₀ where
  V := Option (Quot (T.ContractLink {t.val}))
  E := Option β
  tree := (T.contract {t.val}).regrow w S
  datum := regrowDatum R
  labelling := (exists_labelling_regrowDatum_via L hM h hg hH φ R hP).choose
  edge := regrowNewEdge S hw
  limit := M₀'.regrowLimit S hw
  compatibleAt := (exists_labelling_regrowDatum_via L hM h hg hH φ R hP).choose_spec.1

/-- The member regrown from a copy `M₀' ≅ M₀` is in `P*(M₀)`, compatible with `L` through `φ`
followed by `isoRegrowLimit`. -/
theorem CompatibleMember.regrowVia_spec [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw)
    (hP : (regrowDatum R).IsPossiblyFullDim g) :
    (CompatibleMember.regrowVia L hM h hg hH φ R hP).datum.InPStar g M₀ ∧
      CompatibleVia L (CompatibleMember.regrowVia L hM h hg hH φ R hP).labelling
        (φ.trans (isoRegrowLimit (M₀ := M₀') hw)) :=
  ⟨⟨hP, regrowNewEdge S hw, M₀'.regrowLimit S hw, isLimit_regrowLimit R,
      ⟨(regrowLimitIso hw).trans φ.symm⟩⟩,
    (exists_labelling_regrowDatum_via L hM h hg hH φ R hP).choose_spec.2⟩

/-- The side of a member regrown from a copy `M₀' ≅ M₀` on the same tree, through an
isomorphism `φ` fixing the edges of the tree, is `S` at `some w₀`. -/
theorem side_regrowVia_some [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (φ : M₀.Iso M₀') (hφ : ∀ s, φ.tree.edgeEquiv s = s) (R : RegrowSetoids M₀' w S hw)
    (hP : (regrowDatum R).IsPossiblyFullDim g) (s : E(T.contract {t.val})) :
    s ∈ (CompatibleMember.regrowVia L hM h hg hH φ R hP).side
      (φ.trans (isoRegrowLimit (M₀ := M₀') hw)) ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ ↔
      (T.contract {t.val}).Inc s.val w ∧ s.val ∈ S := by
  change ((T.contract {t.val}).regrow w S).Inc
    (ofContractEdge ((φ.tree.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw).tree).edgeEquiv
      s)).val (some w) ↔ _
  rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, hφ]
  change ((T.contract {t.val}).regrow w S).Inc
    (ofContractEdge ((contractRegrowIso (S := S) hw).symm.edgeEquiv s)).val (some w) ↔ _
  rw [Graph.Iso.symm_edgeEquiv]
  change ((T.contract {t.val}).regrow w S).Inc (some s.val) (some w) ↔ _
  rw [regrow_inc_some_some]
  exact ⟨fun h ↦ ⟨h.1, h.2 rfl⟩, fun h ↦ ⟨h.1, fun _ ↦ h.2⟩⟩

end RegrowVia

section RegrowPicture

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ M₀' : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {S : Set β} {hw : w ∈ V(T.contract {t.val})}

/-- The new edges above the vertex `[w₀, i₀]` of `G₀'`, carried to the limit of a member regrown
from `M₀'`: the classes `[t₁, k]` with `k ∼w₀ i₀`. -/
theorem mem_edgesAboveInto_regrowVia_iff [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw)
    (hP : (regrowDatum R).IsPossiblyFullDim g) {i₀ : Fin d}
    (A' : V((M₀'.regrowLimit S hw).graph))
    (hA' : A'.val = ⟨(isoRegrowLimit (M₀ := M₀') (S := S) hw).tree.vertexEquiv ⟨w, hw⟩,
      Quotient.mk _ i₀⟩)
    (x : E((regrowDatum R).graph)) :
    x ∈ (CompatibleMember.regrowVia L hM h hg hH φ R hP).edgesAboveInto A' ↔
      x.val.1 = regrowNewEdge S hw ∧ ∃ k, x.val.2 = Quotient.mk _ k ∧
        M₀'.vertexRel ⟨w, hw⟩ i₀ k := by
  obtain ⟨⟨X₀, c₀⟩, hm⟩ := A'
  obtain ⟨rfl, hc₀⟩ := Sigma.mk.inj_iff.mp hA'
  obtain rfl := eq_of_heq hc₀
  -- the class of the limit at `w₀` is that of `M₀'`
  have hlim : ∀ i, Quotient.mk ((M₀'.regrowLimit S hw).vertexRel
      ((isoRegrowLimit (M₀ := M₀') (S := S) hw).tree.vertexEquiv ⟨w, hw⟩)) i =
      Quotient.mk _ i₀ ↔ M₀'.vertexRel ⟨w, hw⟩ i₀ i := by
    intro i
    rw [Quotient.eq]
    change M₀'.vertexRel ((contractRegrowIso (S := S) hw).vertexEquiv
      ((contractRegrowIso (S := S) hw).symm.vertexEquiv ⟨w, hw⟩)) i i₀ ↔ _
    rw [Graph.Iso.symm_vertexEquiv, Equiv.apply_symm_apply]
    exact ⟨fun h ↦ (M₀'.vertexRel _).symm h, fun h ↦ (M₀'.vertexRel _).symm h⟩
  obtain ⟨⟨s, b⟩, hx⟩ := x
  obtain ⟨k, rfl⟩ := Quotient.exists_rep b
  constructor
  · rintro ⟨hs, ⟨⟨X, c⟩, hX⟩, hinc, hct⟩
    change s = regrowNewEdge S hw at hs
    subst hs
    refine ⟨rfl, k, rfl, ?_⟩
    obtain ⟨-, k', hk', hk'c⟩ := (regrowDatum R).graph_inc.mp hinc
    have h1 := (hlim k').mp (hct.2 k' hk'c)
    have h2 : R.rt k' k := Quotient.exact hk'
    have h3 : M₀'.vertexRel ⟨w, hw⟩ k' k := by
      rw [← R.sup_eq]
      exact (le_sup_left : R.ru ≤ R.ru ⊔ R.rv) (R.rt_le_u h2)
    exact (M₀'.vertexRel _).trans h1 h3
  · rintro ⟨hs, k', hk', hrel⟩
    change s = regrowNewEdge S hw at hs
    subst hs
    change Quotient.mk _ k = Quotient.mk _ k' at hk'
    refine ⟨rfl, ⟨⟨⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, Quotient.mk _ k⟩,
      (regrowDatum R).mem_vertexSet_graph _⟩, ?_, ?_, ?_⟩
    · exact inc_regrowNewEdge_some_self R (R.ru.refl k)
    · change contractVertex _ _ = (contractRegrowIso (S := S) hw).symm.vertexEquiv ⟨w, hw⟩
      rw [Graph.Iso.symm_vertexEquiv]
      rfl
    · intro i hi
      refine (hlim i).mpr ?_
      have h1 : R.ru i k := by
        have := Quotient.exact hi
        change regrowVertexRel M₀' w S R.ru R.rv ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩ i k
          at this
        rwa [regrowVertexRel_self] at this
      have h2 : M₀'.vertexRel ⟨w, hw⟩ i k := by
        rw [← R.sup_eq]
        exact (le_sup_left : R.ru ≤ R.ru ⊔ R.rv) h1
      have h3 : M₀'.vertexRel ⟨w, hw⟩ k k' := by
        rw [← R.sup_eq]
        exact (le_sup_left : R.ru ≤ R.ru ⊔ R.rv) (R.rt_le_u (Quotient.exact hk'))
      exact (M₀'.vertexRel _).trans hrel
        ((M₀'.vertexRel _).trans ((M₀'.vertexRel _).symm h3) ((M₀'.vertexRel _).symm h2))

end RegrowPicture

section PictureLength

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {m : ℕ} {M : GluingDatum T d}
  {L : M.Labelling m m} {M₀ : GluingDatum (T.contract {t.val}) d}

/-- The edge data of a picture has one entry per edge. -/
theorem LocalPicture.card_edgeData {A₀ : V(M₀.graph)} (P : LocalPicture M₀ A₀ m) :
    Multiset.card P.edgeData = P.length := by
  simp [LocalPicture.edgeData]

/-- A non-dangling edge above `t₁` into `f(A₀)` gives an entry `(|x|, λ)` of the edge data. -/
theorem CompatibleMember.HasPictureVia.exists_mem_edgeData {N : CompatibleMember L M₀}
    {f : M₀.Iso N.limit} {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) {x : E(N.datum.graph)}
    (hx : x ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀))
    (hnd : ¬ N.datum.graph.IsDanglingEdge x.val) :
    ∃ l, (N.datum.edgeIndex x, l) ∈ P.edgeData := by
  obtain ⟨B, e, -, -, -, he, -, -, hsz, -, -⟩ := hP
  obtain ⟨i, rfl⟩ := (he x).mpr ⟨hx, hnd⟩
  exact ⟨P.edgeLabel i, Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val i, by rw [hsz i]⟩⟩

/-- Two non-dangling edges above `t₁` into `f(A₀)`: the picture has at least two edges. -/
theorem CompatibleMember.HasPictureVia.two_le_length {N : CompatibleMember L M₀}
    {f : M₀.Iso N.limit} {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) {x y : E(N.datum.graph)} (hxy : x ≠ y)
    (hx : x ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀))
    (hxd : ¬ N.datum.graph.IsDanglingEdge x.val)
    (hy : y ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀))
    (hyd : ¬ N.datum.graph.IsDanglingEdge y.val) : 2 ≤ P.length := by
  obtain ⟨B, e, -, -, -, he, -⟩ := hP
  obtain ⟨i, rfl⟩ := (he x).mpr ⟨hx, hxd⟩
  obtain ⟨j, rfl⟩ := (he y).mpr ⟨hy, hyd⟩
  have hij : i ≠ j := fun h' ↦ hxy (h' ▸ rfl)
  by_contra hlt
  have : P.length ≤ 1 := by omega
  exact hij (Fin.ext (by omega))

/-- If every non-dangling edge above `t₁` into `f(A₀)` is `x`, the picture has at most one
edge. -/
theorem CompatibleMember.HasPictureVia.length_le_one {N : CompatibleMember L M₀}
    {f : M₀.Iso N.limit} {A₀ : V(M₀.graph)} {P : LocalPicture M₀ A₀ m}
    (hP : N.HasPictureVia f A₀ P) {x : E(N.datum.graph)}
    (hall : ∀ y ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv A₀),
      ¬ N.datum.graph.IsDanglingEdge y.val → y = x) : P.length ≤ 1 := by
  obtain ⟨B, e, -, he, -, hre, -⟩ := hP
  by_contra hlt
  have h0 : e ⟨0, by omega⟩ = x := hall _ ((hre _).mp ⟨_, rfl⟩).1 ((hre _).mp ⟨_, rfl⟩).2
  have h1 : e ⟨1, by omega⟩ = x := hall _ ((hre _).mp ⟨_, rfl⟩).1 ((hre _).mp ⟨_, rfl⟩).2
  exact absurd (congrArg Fin.val (he (h0.trans h1.symm))) (by simp)

end PictureLength

end GluingDatum

end DV19
