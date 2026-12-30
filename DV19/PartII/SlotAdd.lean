/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.W4Slot

/-!
# Part II: slot members at a limit that loses an edge of `H` (Var26, §5)

Var26, §5.3–§5.4 (E rows): at a limit `M₀` of `M ∈ 𝔽𝔻_g` that loses one edge of `H(M)`
(`|E(H₀)| + 1 = |E(H)|`) with a divalent end `u` of the new edge `t₁`, the members are regrown
from (a copy of) `M₀` with a slot of DV19's Case {w3} at the vertex `A` (side `{α}`, labels
`gU`, `gV`, `gT` of the classes of `∼u`, `∼v`, `∼t₁` on `A`, canonical elsewhere:
`DV19.GluingDatum.W3.slotRegrowSetoids`, Constructions/W3Members). This file is the Part II
analogue of `DV19.GluingDatum.W3.isPossiblyFullDim_slot_of_isChangeMinimal` and
`DV19.GluingDatum.W3.exists_slot_member_via_of_isChangeMinimal`: the member is built with
`DV19.GluingDatum.CompatibleMember.regrowAdd` (PartII/RegrowAdd), and one new non-dangling edge
class `e₁ = [t₁, z₀]` on `A` is a whole edge of `H` (its chain is `{e₁}`), which gives the count
`|E(H)| = |E(H₀)| + 1` (`DV19.GluingDatum.card_edgeSet_combinatorialType_regrowDatum_add_one`).
Every other new class on `A` is `SlotLiveT` (its chain has an old edge) or `SlotDanglingT`.

The statements do not fix the valency of `w₀`: the change-minimality of the member is a
hypothesis, so they serve both Case {v3-nd4} (`u` divalent, `v` trivalent, PartII/V3Slot) and
the Base II shapes of Case {v2-nd4} (both ends divalent).

## Main statements

* `DV19.chain_subset_singleton_of_isLink`: an edge with two further non-dangling edges at each
  end is non-dangling with chain `{e₁}` (generic).
* `Set.boolIndicator_eq_boolIndicator_iff`, `Set.ncard_image_boolIndicator_of_subset`,
  `_of_disjoint`, `_eq_two`: `boolIndicator` as the label of a split into two classes (generic).
* `DV19.GluingDatum.regrowAdd_edgeOver`, `regrowAdd_contractsTo`, `regrowAdd_inc_edgeOver`,
  `regrowAdd_attach_eq_attach_iff`: the attach partition of a picture of a `regrowAdd` member (as
  the `regrowVia` versions of Constructions/W2Members).
* `DV19.GluingDatum.W3.isPossiblyFullDim_slotAdd_of_isChangeMinimal`: the slot member is possibly
  full-dimensional of genus `g`.
* `DV19.GluingDatum.W3.exists_slotAdd_member_via_of_isChangeMinimal`: the member of `P*(M₀)`,
  compatible with `L`, with side `{α}` at `some w₀`.
-/

@[expose] public section

open Graph

namespace DV19

/-- Var26, §5 (the edge `e₁` of a slot is a whole edge of `H`): an edge `f = xy` of a connected
graph with two further distinct non-dangling edges at each end is not dangling
(`Graph.not_isDanglingEdge_of_isLink_of_inc`), and its chain is `{f}`: both ends have valency at
least three in `G̃` (`Graph.deleteDangling_degree_ne_two_of_three`). (Generic; a candidate for
`DV19/ForMathlib/Graph/`.) -/
theorem chain_subset_singleton_of_isLink {α' β' : Type*} {G : Graph α' β'} [G.Loopless]
    [Finite V(G)] [Finite E(G)] (hG : G.Connected) {f a b c c' : β'} {x y : α'}
    (hf : G.IsLink f x y) (ha : G.Inc a x) (hb : G.Inc b x) (hab : a ≠ b) (haf : a ≠ f)
    (hbf : b ≠ f) (hna : ¬ G.IsDanglingEdge a) (hnb : ¬ G.IsDanglingEdge b)
    (hc : G.Inc c y) (hc' : G.Inc c' y) (hcc : c ≠ c') (hcf : c ≠ f) (hc'f : c' ≠ f)
    (hnc : ¬ G.IsDanglingEdge c) (hnc' : ¬ G.IsDanglingEdge c') :
    ¬ G.IsDanglingEdge f ∧ chain G f ⊆ {f} := by
  have hnf := Graph.not_isDanglingEdge_of_isLink_of_inc hG hf ha haf hna hc hcf hnc
  refine ⟨hnf, chain_subset_of_forall_chainStep (fun e f' hef he ↦ ?_) rfl⟩
  rw [Set.mem_singleton_iff] at he
  subst he
  obtain ⟨z, hz2, hez, -⟩ := hef
  exfalso
  rcases (hez.mono deleteDangling_le).eq_or_eq_of_isLink hf with rfl | rfl
  · exact Graph.deleteDangling_degree_ne_two_of_three haf.symm hbf.symm hab hf.inc_left ha hb
      hnf hna hnb hz2
  · exact Graph.deleteDangling_degree_ne_two_of_three hcf.symm hc'f.symm hcc hf.inc_right hc hc'
      hnf hnc hnc' hz2

/-- Var26, §5.3–§5.4 (labels of a slot): two points have the same `boolIndicator` label iff both
or neither lie in `s`. (Generic; a candidate for `DV19/ForMathlib/`.) -/
theorem _root_.Set.boolIndicator_eq_boolIndicator_iff {α' : Type*} {s : Set α'} {x y : α'} :
    s.boolIndicator x = s.boolIndicator y ↔ (x ∈ s ↔ y ∈ s) := by
  rw [Bool.eq_iff_iff, ← Set.mem_iff_boolIndicator, ← Set.mem_iff_boolIndicator]

/-- Var26, §5.3–§5.4 (labels of a slot): on a nonempty set inside `s`, `boolIndicator s` takes one
value. (Generic.) -/
theorem _root_.Set.ncard_image_boolIndicator_of_subset {α' : Type*} {s Y : Set α'}
    (hY : Y.Nonempty) (hYs : Y ⊆ s) : (s.boolIndicator '' Y).ncard = 1 := by
  obtain ⟨j, hj⟩ := hY
  refine Set.ncard_eq_one.mpr ⟨true, Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨j, hj, (Set.mem_iff_boolIndicator _ _).mp (hYs hj)⟩, ?_⟩⟩
  rintro _ ⟨k, hk, rfl⟩
  exact (Set.mem_iff_boolIndicator _ _).mp (hYs hk)

/-- Var26, §5.3–§5.4 (labels of a slot): on a nonempty set outside `s`, `boolIndicator s` takes
one value. (Generic.) -/
theorem _root_.Set.ncard_image_boolIndicator_of_disjoint {α' : Type*} {s Y : Set α'}
    (hY : Y.Nonempty) (hYs : ∀ j ∈ Y, j ∉ s) : (s.boolIndicator '' Y).ncard = 1 := by
  obtain ⟨j, hj⟩ := hY
  refine Set.ncard_eq_one.mpr ⟨false, Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨j, hj, (Set.notMem_iff_boolIndicator _ _).mp (hYs j hj)⟩, ?_⟩⟩
  rintro _ ⟨k, hk, rfl⟩
  exact (Set.notMem_iff_boolIndicator _ _).mp (hYs k hk)

/-- Var26, §5.3–§5.4 (labels of a slot): on a set that meets `s` and its complement,
`boolIndicator s` takes two values. (Generic.) -/
theorem _root_.Set.ncard_image_boolIndicator_eq_two {α' : Type*} {s Y : Set α'} {i j : α'}
    (hi : i ∈ Y) (his : i ∈ s) (hj : j ∈ Y) (hjs : j ∉ s) : (s.boolIndicator '' Y).ncard = 2 := by
  refine Set.ncard_eq_two.mpr ⟨true, false, by decide, ?_⟩
  ext b
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro -
    cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨i, hi, (Set.mem_iff_boolIndicator _ _).mp his⟩
    · exact ⟨j, hj, (Set.notMem_iff_boolIndicator _ _).mp hjs⟩

namespace GluingDatum

section RegrowAddAttach

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ M₀' : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {S : Set β} {hw : w ∈ V(T.contract {t.val})}

/-- Var26, §5 (DV19, §6.7, as `DV19.GluingDatum.regrowVia_edgeOver`, for `regrowAdd`): the edge of
a regrown member over an edge `f(ε)` of its limit, `f = φ ∘ isoRegrowLimit`, is the old edge
`some s` of the regrown tree with the class of `φ(ε)`. -/
theorem regrowAdd_edgeOver [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g)
    (ε : E(M₀.graph)) {s : E(T.contract {t.val})} {j : Fin d}
    (hε : φ.graphEdge ε.val = ⟨s, Quotient.mk _ j⟩) :
    (CompatibleMember.regrowAdd L hM h hg hH φ R hP).isLimit.edgeOver
      ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).toGraphIso.edgeEquiv ε).val =
      ⟨⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩, Quotient.mk _ j⟩ := by
  obtain ⟨⟨e, c⟩, hm⟩ := ε
  obtain ⟨i, rfl⟩ := Quotient.exists_rep c
  rw [Iso.graphEdge_mk] at hε
  obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.mp hε
  have hij : M₀'.edgeRel (φ.tree.edgeEquiv e) (φ.edgePerm e i) j := Quotient.exact (eq_of_heq hc)
  rw [Iso.toGraphIso_edgeEquiv_apply, Iso.graphEdge_mk]
  have key : ∀ (X Y : E((T.contract {t.val}).regrow w S)), X = Y → ∀ a b,
      (regrowDatum R).edgeRel X a b →
      (⟨X, Quotient.mk _ a⟩ : Σ s : E((T.contract {t.val}).regrow w S),
        Quotient ((regrowDatum R).edgeRel s)) = ⟨Y, Quotient.mk _ b⟩ := by
    rintro X _ rfl a b hab
    exact congrArg (Sigma.mk X) (Quotient.sound hab)
  have hX : ofContractEdge ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).tree.edgeEquiv e) =
      ⟨some (φ.tree.edgeEquiv e).val,
        (some_mem_edgeSet_regrow hw).mpr (φ.tree.edgeEquiv e).prop⟩ := by
    apply Subtype.ext
    change ((φ.tree.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw).tree).edgeEquiv e).val =
      some (φ.tree.edgeEquiv e).val
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply]
    change ((contractRegrowIso (S := S) hw).symm.edgeEquiv (φ.tree.edgeEquiv e)).val = _
    rw [Graph.Iso.symm_edgeEquiv]
    rfl
  refine key _ _ hX _ _ ?_
  rw [hX]
  change regrowEdgeRel M₀' w S R.rt ⟨some (φ.tree.edgeEquiv e).val,
    (some_mem_edgeSet_regrow hw).mpr (φ.tree.edgeEquiv e).prop⟩ (φ.edgePerm e i) j
  rw [regrowEdgeRel_some R.rt (φ.tree.edgeEquiv e).prop]
  exact hij

/-- Var26, §5 (as `DV19.GluingDatum.regrowVia_contractsTo`, for `regrowAdd`): a vertex of a
regrown member over an end of the new edge (`none` or `some w₀`), in the class of a sheet of
`[w₀, i₀]`, contracts to the image of `A₀ = [w₀, i₀]` in the limit. -/
theorem regrowAdd_contractsTo [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g)
    {A₀ : V(M₀.graph)} {i₀ : Fin d} (hφA : φ.graphVertex A₀.val = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    {a : Option (Quot (T.ContractLink {t.val}))} (ha : a = none ∨ a = some w)
    (haV : a ∈ V((T.contract {t.val}).regrow w S)) {j : Fin d}
    (hj : M₀'.vertexRel ⟨w, hw⟩ i₀ j) :
    (CompatibleMember.regrowAdd L hM h hg hH φ R hP).limit.ContractsTo
      (CompatibleMember.regrowAdd L hM h hg hH φ R hP).datum
      ⟨⟨⟨a, haV⟩, Quotient.mk _ j⟩, (regrowDatum R).mem_vertexSet_graph _⟩
      ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).toGraphIso.vertexEquiv A₀) := by
  have hA' : ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).toGraphIso.vertexEquiv A₀).val =
      ⟨(isoRegrowLimit (M₀ := M₀') (S := S) hw).tree.vertexEquiv ⟨w, hw⟩, Quotient.mk _ i₀⟩ := by
    rw [Iso.toGraphIso_vertexEquiv_apply, Iso.graphVertex_trans, hφA]
    rfl
  -- the relation over the image of `w₀` in the limit is `∼w₀` of `M₀'`
  have hlim : ∀ i, Quotient.mk ((M₀'.regrowLimit S hw).vertexRel
      ((isoRegrowLimit (M₀ := M₀') (S := S) hw).tree.vertexEquiv ⟨w, hw⟩)) i =
      Quotient.mk _ i₀ ↔ M₀'.vertexRel ⟨w, hw⟩ i₀ i := by
    intro i
    rw [Quotient.eq]
    change M₀'.vertexRel ((contractRegrowIso (S := S) hw).vertexEquiv
      ((contractRegrowIso (S := S) hw).symm.vertexEquiv ⟨w, hw⟩)) i i₀ ↔ _
    rw [Graph.Iso.symm_vertexEquiv, Equiv.apply_symm_apply]
    exact ⟨fun h ↦ (M₀'.vertexRel _).symm h, fun h ↦ (M₀'.vertexRel _).symm h⟩
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [hA']
    change contractVertex _ _ = (contractRegrowIso (S := S) hw).symm.vertexEquiv ⟨w, hw⟩
    rw [Graph.Iso.symm_vertexEquiv]
    apply Subtype.ext
    change Quot.mk _ a = Quot.mk _ (some w)
    rcases ha with rfl | rfl
    · exact mk_none_eq_mk_some hw
    · rfl
  · rw [hA']
    refine (hlim i).mpr ?_
    have h1 : (regrowDatum R).vertexRel ⟨a, haV⟩ i j := Quotient.exact hi
    have h2 : M₀'.vertexRel ⟨w, hw⟩ i j := by
      rw [← R.sup_eq]
      rcases ha with rfl | rfl
      · exact (le_sup_right : R.rv ≤ R.ru ⊔ R.rv) h1
      · change regrowVertexRel M₀' w S R.ru R.rv ⟨some w, haV⟩ i j at h1
        rw [regrowVertexRel_self] at h1
        exact (le_sup_left : R.ru ≤ R.ru ⊔ R.rv) h1
    exact (M₀'.vertexRel _).trans hj ((M₀'.vertexRel _).symm h2)

/-- Var26, §5 (as `DV19.GluingDatum.regrowVia_inc_edgeOver`, for `regrowAdd`): the vertex of a
regrown member that the edge over an edge `φ(ε) = [s, j]` at `w₀` meets in the fibre: over
`some w₀` if `s ∈ S`, over `none` if not, in the class of `j`. -/
theorem regrowAdd_inc_edgeOver [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g)
    (ε : E(M₀.graph)) {s : E(T.contract {t.val})} {j : Fin d}
    (hε : φ.graphEdge ε.val = ⟨s, Quotient.mk _ j⟩) (hs : (T.contract {t.val}).Inc s.val w)
    {a : Option (Quot (T.ContractLink {t.val}))}
    (ha : (s.val ∈ S ∧ a = some w) ∨ (s.val ∉ S ∧ a = none))
    (haV : a ∈ V((T.contract {t.val}).regrow w S)) :
    (regrowDatum R).graph.Inc
      ((CompatibleMember.regrowAdd L hM h hg hH φ R hP).isLimit.edgeOver
        ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).toGraphIso.edgeEquiv ε).val)
      ⟨⟨a, haV⟩, Quotient.mk _ j⟩ := by
  rw [regrowAdd_edgeOver L hM h hg hH φ R hP ε hε]
  refine (regrowDatum R).graph_inc.mpr ⟨?_, j, rfl, rfl⟩
  rcases ha with ⟨hsS, rfl⟩ | ⟨hsS, rfl⟩
  · exact regrow_inc_some_some.mpr ⟨hs, fun _ ↦ hsS⟩
  · exact regrow_inc_some_none.mpr ⟨hs, hsS⟩

/-- Var26, §5 (E rows; as `DV19.GluingDatum.regrowVia_attach_eq_attach_iff`, for `regrowAdd`): the
attach partition of a picture of a regrown member. Two non-dangling
edges `ε`, `ε'` at `A₀`, with `φ(ε) = [s, j]` and `φ(ε') = [s', j']` for edges `s`, `s'` at `w₀` on
the same side of the new edge (both outside `S`, or both in `S`), attach to the same vertex
exactly when `j`, `j'` are related over that end: by `∼v` (outside `S`) or `∼u` (in `S`). -/
theorem regrowAdd_attach_eq_attach_iff [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g)
    {A₀ : V(M₀.graph)} {i₀ : Fin d} (hφA : φ.graphVertex A₀.val = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    {P : LocalPicture M₀ A₀ m}
    (hPic : (CompatibleMember.regrowAdd L hM h hg hH φ R hP).HasPictureVia
      (φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)) A₀ P)
    (ε ε' : M₀.graph.ndEdges A₀.val) {s s' : E(T.contract {t.val})} {j j' : Fin d}
    (hε : φ.graphEdge ε.val.val = ⟨s, Quotient.mk _ j⟩)
    (hε' : φ.graphEdge ε'.val.val = ⟨s', Quotient.mk _ j'⟩)
    (hs : (T.contract {t.val}).Inc s.val w) (hs' : (T.contract {t.val}).Inc s'.val w)
    (hj : M₀'.vertexRel ⟨w, hw⟩ i₀ j) (hj' : M₀'.vertexRel ⟨w, hw⟩ i₀ j') :
    (s.val ∉ S → s'.val ∉ S → (P.attach ε = P.attach ε' ↔ R.rv j j')) ∧
      (s.val ∈ S → s'.val ∈ S → (P.attach ε = P.attach ε' ↔ R.ru j j')) := by
  have key : ∀ {a : Option (Quot (T.ContractLink {t.val}))}
      (haV : a ∈ V((T.contract {t.val}).regrow w S)),
      (s.val ∈ S ∧ a = some w) ∨ (s.val ∉ S ∧ a = none) →
      (s'.val ∈ S ∧ a = some w) ∨ (s'.val ∉ S ∧ a = none) →
      (P.attach ε = P.attach ε' ↔ (regrowDatum R).vertexRel ⟨a, haV⟩ j j') := by
    intro a haV ha ha'
    have hav : a = none ∨ a = some w := by
      rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [.inr rfl, .inl rfl]
    rw [hPic.attach_eq_attach_iff ε ε'
      (A := ⟨⟨⟨a, haV⟩, Quotient.mk _ j⟩, (regrowDatum R).mem_vertexSet_graph _⟩)
      (A' := ⟨⟨⟨a, haV⟩, Quotient.mk _ j'⟩, (regrowDatum R).mem_vertexSet_graph _⟩)
      (regrowAdd_inc_edgeOver L hM h hg hH φ R hP ε.val hε hs ha haV)
      (regrowAdd_contractsTo L hM h hg hH φ R hP hφA hav haV hj)
      (regrowAdd_inc_edgeOver L hM h hg hH φ R hP ε'.val hε' hs' ha' haV)
      (regrowAdd_contractsTo L hM h hg hH φ R hP hφA hav haV hj'), Subtype.ext_iff,
      Sigma.mk.inj_iff, heq_eq_eq]
    exact ⟨fun h' ↦ Quotient.exact h'.2, fun h' ↦ ⟨rfl, Quotient.sound h'⟩⟩
  have hnV : none ∈ V((T.contract {t.val}).regrow w S) := Set.mem_insert _ _
  have hsV : some w ∈ V((T.contract {t.val}).regrow w S) := some_mem_vertexSet_regrow.mpr hw
  refine ⟨fun h1 h2 ↦ key hnV (.inr ⟨h1, rfl⟩) (.inr ⟨h2, rfl⟩), fun h1 h2 ↦ ?_⟩
  rw [key hsV (.inl ⟨h1, rfl⟩) (.inl ⟨h2, rfl⟩)]
  change regrowVertexRel M₀' w S R.ru R.rv ⟨some w, hsV⟩ j j' ↔ _
  rw [regrowVertexRel_self]

end RegrowAddAttach

namespace W3

section SlotAdd

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {hw : w ∈ V(T.contract {t.val})} {aE : E(T.contract {t.val})} {i₀ : Fin d} {XU XV XT : Type*}
  {gU : Fin d → XU} {gV : Fin d → XV} {gT : Fin d → XT}

/-- Var26, §5.3–§5.4 (E), with DV19, Def. 82: the member regrown from a slot of `A = [w₀, i₀]` in
a copy `M₀' ≅ M₀` of a limit that loses one edge of `H(M)`, change-minimal and satisfying the
local conditions, is possibly full-dimensional of genus `g`. As
`DV19.GluingDatum.W3.isPossiblyFullDim_slot_of_isChangeMinimal`, but the new class
`e₁ = [t₁, z₀]` on `A` is non-dangling with chain `{e₁}` (`hnd₁`, `hch₁`; for instance by
`DV19.chain_subset_singleton_of_isLink`), and every other new class on `A` is `SlotLiveT` or a
`SlotDanglingT` singleton; so exactly one edge of `H` lies above `t₁` and
`|E(H)| = |E(H₀)| + 1 = 3g - 3`. Away from `A` the vertices above `w₀` have `r₀ ≤ 1`. -/
theorem isPossiblyFullDim_slotAdd_of_isChangeMinimal
    [Fintype E((T.contract {t.val}).regrow w {aE.val})]
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    {M₀' : GluingDatum (T.contract {t.val}) d} (φ : M₀.Iso M₀')
    (haE : (T.contract {t.val}).Inc aE.val w) (hc : SlotConditions M₀' hw aE i₀ gU gV gT)
    (hrout : ∀ i ∉ wClass M₀' hw i₀,
      M₀'.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀'.mem_vertexSet_graph _⟩ ≤ 1)
    (hcount : (gT '' wClass M₀' hw i₀).ncard + 1 =
      (gU '' wClass M₀' hw i₀).ncard + (gV '' wClass M₀' hw i₀).ncard)
    (hcm : (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).toDTMorphism.IsChangeMinimal)
    (hAu : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gU i = gU j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gU i = gU j ∧ ¬ M₀'.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩)
    (hAv : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gV i = gV j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gV i = gV j ∧ ∃ e : E(T.contract {t.val}),
        (T.contract {t.val}).Inc e.val w ∧ e ≠ aE ∧ ¬ M₀'.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩)
    {z₀ : Fin d} (hz₀ : z₀ ∈ wClass M₀' hw i₀)
    (hnd₁ : ¬ (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph.IsDanglingEdge
      ⟨regrowNewEdge _ hw, Quotient.mk _ z₀⟩)
    (hch₁ : chain (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph
        ⟨regrowNewEdge _ hw, Quotient.mk _ z₀⟩ ⊆ {⟨regrowNewEdge _ hw, Quotient.mk _ z₀⟩})
    (hAt : ∀ i ∈ wClass M₀' hw i₀, gT i = gT z₀ ∨ SlotLiveT M₀' hw aE i₀ gU gV gT i ∨
      (SlotDanglingT M₀' hw aE i₀ gU gV gT i ∧
        {j | j ∈ wClass M₀' hw i₀ ∧ gT i = gT j}.ncard = 1)) :
    (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).IsPossiblyFullDim g := by
  classical
  set R := slotRegrowSetoids gU gV gT haE hc with hRdef
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀'.toDTMorphism.DanglingNoGlue :=
    φ.danglingNoGlue (h.danglingNoGlue hg hPM.2.2.2.1)
  have hgen' : (regrowDatum R).graph.genus = M₀'.graph.genus := genus_slot haE hc hcount
  have hgen : (regrowDatum R).graph.genus = g :=
    hgen'.trans (φ.toGraphIso.genus_eq.trans (hg.trans hM.2.2))
  -- the classes of the new cells, inside and outside `A`
  have hsu : ∀ i ∈ wClass M₀' hw i₀,
      {j | R.ru i j} = {j | j ∈ wClass M₀' hw i₀ ∧ gU i = gU j} := fun i hi ↦
    Set.ext fun _ ↦ slot_ru_iff haE hc hi
  have hsv : ∀ i ∈ wClass M₀' hw i₀,
      {j | R.rv i j} = {j | j ∈ wClass M₀' hw i₀ ∧ gV i = gV j} := fun i hi ↦
    Set.ext fun _ ↦ slot_rv_iff haE hc hi
  have hst : ∀ i ∈ wClass M₀' hw i₀,
      {j | R.rt i j} = {j | j ∈ wClass M₀' hw i₀ ∧ gT i = gT j} := fun i hi ↦
    Set.ext fun _ ↦ slot_rt_iff haE hc hi
  have hαS : ∀ e : E(T.contract {t.val}), e.val ∈ ({aE.val} : Set β) → e = aE :=
    fun e he ↦ Subtype.ext he
  -- `e₁` is the class of every sheet `i` of `A` with `gT i = gT z₀`
  have hz : ∀ i ∈ wClass M₀' hw i₀, gT i = gT z₀ →
      (⟨regrowNewEdge _ hw, Quotient.mk _ i⟩ : Σ s : E((T.contract {t.val}).regrow w {aE.val}),
        Quotient ((regrowDatum R).edgeRel s)) = ⟨regrowNewEdge _ hw, Quotient.mk _ z₀⟩ :=
    fun i hi hiz ↦ regrowNewEdge_mk_eq R ((slot_rt_iff haE hc hz₀).mpr ⟨hi, hiz.symm⟩)
  -- away from `A`, a new edge sees one edge `[α, i]` at `u`
  have hSout : ∀ i ∉ wClass M₀' hw i₀, ∀ e : E(T.contract {t.val}),
      (T.contract {t.val}).Inc e.val w → e.val ∈ ({aE.val} : Set β) → ∀ k, R.ru i k →
      (e = aE ∧ M₀'.edgeRel aE i k) ∨ M₀'.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ :=
    fun i hi e _ heS k hk ↦ .inl ⟨hαS e heS, (slot_ru_iff_of_not_mem haE hc hi).mp hk⟩
  have htout : ∀ i ∉ wClass M₀' hw i₀, ∀ k, R.ru i k → R.rt i k := fun i hi k hk ↦
    (slot_rt_iff_of_not_mem haE hc hi).mpr ((slot_ru_iff_of_not_mem haE hc hi).mp hk)
  have hdng : (regrowDatum R).toDTMorphism.DanglingNoGlue := by
    refine danglingNoGlue_regrowDatum_of_two_le R hdng₀ hgen' (fun i h2 ↦ ?_) (fun i h2 ↦ ?_)
      (fun i h2 ↦ ?_)
    · by_cases hi : i ∈ wClass M₀' hw i₀
      · rw [hsu i hi] at h2
        obtain ⟨j, hjA, hj, hnd⟩ := hAu i hi h2
        exact not_isDanglingVertex_regrow_some_self R hgen'
          ((slot_ru_iff haE hc hi).mpr ⟨hjA, hj⟩) haE rfl hnd
      · have hs : {j | R.ru i j} = {j | M₀'.edgeRel aE i j} :=
          Set.ext fun _ ↦ slot_ru_iff_of_not_mem haE hc hi
        rw [hs] at h2
        exact not_isDanglingVertex_regrow_some_self R hgen' (R.ru.refl i) haE rfl
          (not_isDanglingEdge_of_two_le hdng₀ aE i h2)
    · by_cases hi : i ∈ wClass M₀' hw i₀
      · rw [hsv i hi] at h2
        obtain ⟨j, hjA, hj, e, he, hne, hnd⟩ := hAv i hi h2
        exact not_isDanglingVertex_regrow_none R hgen'
          ((slot_rv_iff haE hc hi).mpr ⟨hjA, hj⟩) he (fun h' ↦ hne (hαS e h')) hnd
      · have hs : {j | R.rv i j} = {j | M₀'.vertexRel ⟨w, hw⟩ i j} :=
          Set.ext fun _ ↦ slot_rv_iff_of_not_mem haE hc hi
        rw [hs] at h2
        obtain ⟨e, he, hne, j, hij, hnd⟩ :=
          exists_not_isDanglingEdge_of_two_le hdng₀ aE i (hrout i hi) h2
        exact not_isDanglingVertex_regrow_none R hgen'
          ((slot_rv_iff_of_not_mem haE hc hi).mpr hij) he (fun h' ↦ hne (hαS e h')) hnd
    · by_cases hi : i ∈ wClass M₀' hw i₀
      · rw [hst i hi] at h2
        rcases hAt i hi with hiz | hl | ⟨-, h1⟩
        · rw [hz i hi hiz]
          exact hnd₁
        · exact (hl.spec haE hc hgen' hi).1
        · omega
      · have hs : {j | R.rt i j} = {j | M₀'.edgeRel aE i j} :=
          Set.ext fun _ ↦ slot_rt_iff_of_not_mem haE hc hi
        rw [hs] at h2
        exact not_isDanglingEdge_regrowNewEdge_of_some_self R hgen' haE rfl (R.ru.refl i)
          (not_isDanglingEdge_of_two_le hdng₀ aE i h2) (hSout i hi)
          fun k hk ↦ .inl (htout i hi k hk)
  have hnr := DTMorphism.IsChangeMinimal.noReturn _ (regrowDatum R).connected_graph hcm hdng
  -- exactly one edge of `H` above `t₁`: the chain `{e₁}`
  have hcore : (⟨regrowNewEdge _ hw, Quotient.mk _ z₀⟩ :
      Σ s : E((T.contract {t.val}).regrow w {aE.val}), Quotient ((regrowDatum R).edgeRel s)) ∈
        E((regrowDatum R).graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]
    exact ⟨(regrowDatum R).mem_edgeSet_graph' _, hnd₁⟩
  have hg2 : 2 ≤ (regrowDatum R).graph.genus := by
    rw [hgen, ← hM.2.2]
    exact hM.two_le_genus
  have h1 : ∃! H : E(combinatorialType (regrowDatum R).graph),
      H.val ⊆ (regrowDatum R).edgesAbove (regrowNewEdge _ hw) := by
    refine ⟨⟨_, chain_mem_edgeSet_combinatorialType (regrowDatum R).connected_graph hg2 hcore⟩,
      fun x hx ↦ ?_, fun H hHs ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp (hch₁ hx)]
      rfl
    · obtain ⟨e₀, he₀, hHe⟩ := exists_eq_chain_of_mem_edgeSet H.prop
      apply Subtype.ext
      change H.val = chain _ _
      have he₀H : e₀ ∈ H.val := hHe ▸ mem_chain_self he₀
      obtain ⟨s₀, b₀⟩ := e₀
      have hs₀ : s₀ = regrowNewEdge _ hw := hHs he₀H
      subst hs₀
      obtain ⟨i, rfl⟩ := Quotient.exists_rep b₀
      have hnd : ¬ (regrowDatum R).graph.IsDanglingEdge ⟨regrowNewEdge _ hw, Quotient.mk _ i⟩ :=
        not_isDanglingEdge_of_mem he₀
      by_cases hi : i ∈ wClass M₀' hw i₀
      · rcases hAt i hi with hiz | hl | ⟨hd, -⟩
        · rw [hHe, hz i hi hiz]
        · obtain ⟨-, x, hx, hx1⟩ := hl.spec haE hc hgen' hi
          exact absurd (hHs (hHe ▸ hx)) hx1
        · exact absurd (hd.isDanglingEdge haE hc hgen' hi) hnd
      · by_cases hα : M₀'.graph.IsDanglingEdge ⟨aE, Quotient.mk _ i⟩
        · refine absurd (isDanglingEdge_regrowNewEdge_of_some_self R hgen' (fun e _ heS k hk ↦ ?_)
            (htout i hi)) hnd
          rw [hαS e heS, show (⟨aE, Quotient.mk _ k⟩ : Σ s : E(T.contract {t.val}),
              Quotient (M₀'.edgeRel s)) = ⟨aE, Quotient.mk _ i⟩ from
            congrArg (Sigma.mk aE) (Quotient.sound ((M₀'.edgeRel aE).symm
              ((slot_ru_iff_of_not_mem haE hc hi).mp hk)))]
          exact hα
        · have hx := mem_chain_regrowNewEdge_of_some_self R hgen' haE rfl (R.ru.refl i) hα
            (hSout i hi) fun k hk ↦ .inl (htout i hi k hk)
          exact absurd (hHs (hHe ▸ hx)) fun h' ↦ by cases congrArg Subtype.val h'
  have hcard := card_edgeSet_combinatorialType_regrowDatum_add_one R hgen' h1
  have hHD : (Nat.card E(combinatorialType (regrowDatum R).graph) : ℤ) = 3 * g - 3 := by
    rw [hcard, ← Nat.card_congr φ.typeEdgeEquiv, hH]
    exact hPM.2.2.2.2.2.2
  exact isPossiblyFullDim_regrowDatum hM h R hgen hcm hdng hnr hHD

/-- Var26, §5.3–§5.4 (E): a change-minimal slot of `A = [w₀, i₀]` in a copy `M₀' ≅ M₀` on the
same tree, at a limit that loses one edge of `H(M)`, satisfying the conditions of
`DV19.GluingDatum.W3.isPossiblyFullDim_slotAdd_of_isChangeMinimal`, gives a member of `P*(M₀)`
(`DV19.GluingDatum.CompatibleMember.regrowAdd`), compatible with `L`, whose side at `some w₀` is
`{α}` (the Part II analogue of `DV19.GluingDatum.W3.exists_slot_member_via_of_isChangeMinimal`). -/
theorem exists_slotAdd_member_via_of_isChangeMinimal (L : M.Labelling m m) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    {M₀' : GluingDatum (T.contract {t.val}) d} (φ : M₀.Iso M₀')
    (hφ : ∀ s, φ.tree.edgeEquiv s = s)
    (haE : (T.contract {t.val}).Inc aE.val w) (hc : SlotConditions M₀' hw aE i₀ gU gV gT)
    (hrout : ∀ i ∉ wClass M₀' hw i₀,
      M₀'.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀'.mem_vertexSet_graph _⟩ ≤ 1)
    (hcount : (gT '' wClass M₀' hw i₀).ncard + 1 =
      (gU '' wClass M₀' hw i₀).ncard + (gV '' wClass M₀' hw i₀).ncard)
    (hcm : (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).toDTMorphism.IsChangeMinimal)
    (hAu : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gU i = gU j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gU i = gU j ∧ ¬ M₀'.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩)
    (hAv : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gV i = gV j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gV i = gV j ∧ ∃ e : E(T.contract {t.val}),
        (T.contract {t.val}).Inc e.val w ∧ e ≠ aE ∧ ¬ M₀'.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩)
    {z₀ : Fin d} (hz₀ : z₀ ∈ wClass M₀' hw i₀)
    (hnd₁ : ¬ (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph.IsDanglingEdge
      ⟨regrowNewEdge _ hw, Quotient.mk _ z₀⟩)
    (hch₁ : chain (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph
        ⟨regrowNewEdge _ hw, Quotient.mk _ z₀⟩ ⊆ {⟨regrowNewEdge _ hw, Quotient.mk _ z₀⟩})
    (hAt : ∀ i ∈ wClass M₀' hw i₀, gT i = gT z₀ ∨ SlotLiveT M₀' hw aE i₀ gU gV gT i ∨
      (SlotDanglingT M₀' hw aE i₀ gU gV gT i ∧
        {j | j ∈ wClass M₀' hw i₀ ∧ gT i = gT j}.ncard = 1)) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {aE} := by
  classical
  set R := slotRegrowSetoids gU gV gT haE hc with hRdef
  have : Fintype E((T.contract {t.val}).regrow w {aE.val}) :=
    @Fintype.ofFinite _ (finite_edgeSet_regrow (S := {aE.val}) M₀' hw).to_subtype
  have hP := isPossiblyFullDim_slotAdd_of_isChangeMinimal hM h hg hH φ haE hc hrout hcount hcm
    hAu hAv hz₀ hnd₁ hch₁ hAt
  obtain ⟨hIn, hVia⟩ := CompatibleMember.regrowAdd_spec L hM h hg hH φ R hP
  refine ⟨CompatibleMember.regrowAdd L hM h hg hH φ R hP, φ.trans (isoRegrowLimit hw),
    ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, hIn, hVia, regrow_inc_none.mpr ⟨hw, .inl rfl⟩, ?_⟩
  ext s
  rw [Set.mem_inter_iff, side_regrowAdd_some L hM h hg hH φ hφ R hP, Set.mem_singleton_iff]
  refine ⟨fun h ↦ Subtype.ext h.1.2, fun h ↦ ?_⟩
  subst h
  exact ⟨⟨haE, rfl⟩, haE⟩

end SlotAdd

end W3

end GluingDatum

end DV19
