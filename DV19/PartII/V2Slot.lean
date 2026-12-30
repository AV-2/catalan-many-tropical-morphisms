/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.DanglingSide
public import DV19.PartII.V2Rows
public import DV19.PartII.SlotAdd
public import DV19.Constructions.W2Members

/-!
# Part II, Case {v2-nd4}: the members (Var26, §5.4, E rows)

Var26, §5.4 (Configurations A and B): for each shape a member of `P*(M₀)` regrown from (a copy
of) `M₀` (`DV19.GluingDatum.CompatibleMember.regrowAdd`), with the picture
`DV19.GluingDatum.V2.T3.picture` or `V2.T2.picture` at `A`. Both ends of `t₁` are divalent; the
members of DV19's Case {w2} (Constructions/W2Members) are the model.

**Base II** (side `{t₂}`, `val u = val v = 2`). The slot at `A` (DV19's Case {w3} slots,
`DV19.GluingDatum.W3.slotRegrowSetoids`, through PartII/SlotAdd) is given by two disjoint sets of
sheets `Su`, `Sv ⊆ A`: `∼u` has the classes `Su` and `A \ Su`, `∼v` the classes `Sv` and
`A \ Sv`, and `∼t₁` the intersections (`DV19.GluingDatum.V2.tLabel`): `e₁ = A \ (Su ∪ Sv)` (the
class of a point `z₀`, between `A_u = A \ Su` and `A_v = A \ Sv`), `e″ = Su` (between `A_v` and
`B′ = Su` above `u`) and `e′ = Sv` (between `B = Sv` above `v` and `A_u`). Then
`r(A_u) = r(A_v) = 1` and `r = 0` at `B`, `B′` (both ends divalent, `ch u = ch v = 1`), and the
picture is the path `B –e′– A_u –e₁– A_v –e″– B′`, with `B`, `B′` present when `Sv`, `Su` are
nonempty:
* Configuration B (`T2`, shape with `e_a, e_b` merging and `e_c` crossing): `Su = E_c`, `Sv = ∅`,
  no relabelling (`E₀ ⊔ E₁ ⊔ E₂ = A = E₃`);
* Configuration A (`T3`): `merge` is `Su = Sv = ∅`; `split3`/`split4` take `Su = E_2` resp.
  `E_1` and `Sv = E_0`, in a copy relabelled beyond `t₂` so that `E_0 ⊆ E_1` resp. `E_2`.

**Base I** (side `∅`, `u` a leaf, `v` trivalent; `pair23`, `pair24` of Configuration A, L1663–1737).
DV19's leaf members on `T_∅` with any split above `v`
(`DV19.GluingDatum.V2.pairRegrowSetoids`): `∼u` has the cell `{jx, jy}` (`r = 2`) and singletons,
`∼t₁` is trivial, and `∼v` splits `A` into `A \ B₂ ∋ jx` and `A ∩ B₂ ∋ jy`. The two edges
`[t₁, jx]`, `[t₁, jy]` form the one edge of `H` above `t₁` (the fold `B₁ = {jx, jy}` of the
picture `B₀ – B₁ – B₂`); every other new edge ends at a leaf above `u`. For `pair23` (`pair24`)
the copy is relabelled beyond `t₂` so that `E₀ = E₁` (`E₀ = E₂`) as sets of sheets, and
`B₂ = E₃`, `jx = jj 0`, `jy = jj 3`.

`DV19.GluingDatum.V2.exists_slot_member` builds the Base II member of `(Su, Sv)` with its side
and the attach facts of its pictures at `A` (partition, an edge above `aE` apart from one above
`bE`, and the vertices of `Su` and `Sv` at ends of the path);
`DV19.GluingDatum.V2.exists_pair_member` builds the Base I member. The picture is read off with
the C rows (PartII/V2Rows): `DV19.GluingDatum.V2.T2.exists_shape_of_hasPictureVia` for
Configuration B, and for Configuration A `DV19.GluingDatum.V2.T3.exists_listed_of_hasPictureVia`,
applied to a relabelling of `e` in the paper's order
(`DV19.GluingDatum.V2.T3.hasPictureVia_of_attach`), since the E row does not assume `k₂ ≤ k₃ ≤
k₄`.

The exports `DV19.GluingDatum.V2.T3.exists_member_of_listed` and
`DV19.GluingDatum.V2.T2.exists_member_of_shape` prove the two E rows of PartII/V2Rows verbatim,
for `α β : Type`.

## Main definitions

* `DV19.GluingDatum.V2.tLabel`: the label of a sheet for `∼t₁` on `A` in a Base II member.
* `DV19.GluingDatum.V2.pairRegrowSetoids`: the gluing relations of a Base I member.

## Main statements

* `Graph.not_isDanglingEdge_of_isLink_of_isLink`: a path of two edges between non-dangling edges
  is not dangling (generic).
* `DV19.GluingDatum.regrowAdd_attach_val_eq_zero_or`, `regrowAdd_attach_ne_attach`: ends and
  sides of the pictures of a regrown member.
* `DV19.GluingDatum.V2.ncard_image_tLabel_add_one`: the genus count `#∼t₁ + 1 = #∼u + #∼v`.
* `DV19.GluingDatum.V2.slotConditions`: the slot conditions of the labels.
* `DV19.GluingDatum.V2.exists_slot_member`: the Base II member of a slot `(Su, Sv)`, with its
  side and the attach facts of its pictures.
* `DV19.GluingDatum.V2.genus_pair`, `DV19.GluingDatum.V2.exists_pair_member`: the Base I member.
* `DV19.GluingDatum.V2.T3.hasPictureVia_of_attach`: the picture of a Configuration A member from
  its attach facts.
* `DV19.GluingDatum.V2.T3.exists_member_of_copy`: the member of a listed shape of
  Configuration A, built in a copy.
* `DV19.GluingDatum.V2.T3.exists_member_of_listed`: the E row of Configuration A.
* `DV19.GluingDatum.V2.T2.exists_member_of_copy`: the member of a shape of Configuration B,
  built in a copy.
* `DV19.GluingDatum.V2.T2.exists_member_of_shape`: the E row of Configuration B.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

section RegrowAddPicture

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ M₀' : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {S : Set β} {hw : w ∈ V(T.contract {t.val})}

/-- Var26, §5.4 (E rows; the ends of a picture): in a picture of a regrown member
(`DV19.GluingDatum.CompatibleMember.regrowAdd`), the vertex `B_(attach ε)` met by the edge over
`φ(ε) = [s, j]` is `[a, j]` (`a = some w₀` if `s ∈ S`, `a = none` if not). If all the new edges
`[t₁, k]` at `[a, j]` are one edge, that vertex is an end of the path: an inner vertex meets two
distinct edges of the picture, both above `t₁`. -/
theorem regrowAdd_attach_val_eq_zero_or [Fintype E((T.contract {t.val}).regrow w S)]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (φ : M₀.Iso M₀') (R : RegrowSetoids M₀' w S hw) (hP : (regrowDatum R).IsPossiblyFullDim g)
    {A₀ : V(M₀.graph)} {i₀ : Fin d} (hφA : φ.graphVertex A₀.val = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    {P : LocalPicture M₀ A₀ m}
    (hPic : (CompatibleMember.regrowAdd L hM h hg hH φ R hP).HasPictureVia
      (φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)) A₀ P)
    (ε : M₀.graph.ndEdges A₀.val) {s : E(T.contract {t.val})} {j : Fin d}
    (hε : φ.graphEdge ε.val.val = ⟨s, Quotient.mk _ j⟩) (hs : (T.contract {t.val}).Inc s.val w)
    (hj : M₀'.vertexRel ⟨w, hw⟩ i₀ j) {a : Option (Quot (T.ContractLink {t.val}))}
    (ha : (s.val ∈ S ∧ a = some w) ∨ (s.val ∉ S ∧ a = none))
    (haV : a ∈ V((T.contract {t.val}).regrow w S))
    (h1 : ∀ k k', (regrowDatum R).graph.Inc ⟨regrowNewEdge S hw, Quotient.mk _ k⟩
        ⟨⟨a, haV⟩, Quotient.mk _ j⟩ →
      (regrowDatum R).graph.Inc ⟨regrowNewEdge S hw, Quotient.mk _ k'⟩
        ⟨⟨a, haV⟩, Quotient.mk _ j⟩ → R.rt k k') :
    (P.attach ε).val = 0 ∨ (P.attach ε).val = P.length := by
  have hPic' := hPic
  obtain ⟨B, e, hBi, he, hBr, her, hl, -, -, -, hatt⟩ := hPic'
  have hB : (regrowDatum R).graph.Inc
      ((CompatibleMember.regrowAdd L hM h hg hH φ R hP).isLimit.edgeOver
        ((φ.trans (isoRegrowLimit (M₀ := M₀') (S := S) hw)).toGraphIso.edgeEquiv ε.val).val)
      (B (P.attach ε)).val := by
    obtain ⟨⟨⟨s', c⟩, hsc⟩, hη⟩ := ε
    obtain ⟨j', rfl⟩ := Quotient.exists_rep c
    exact hatt _ _ _ rfl
  have hav : a = none ∨ a = some w := by
    rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [.inr rfl, .inl rfl]
  have hAB : (⟨⟨⟨a, haV⟩, Quotient.mk _ j⟩, (regrowDatum R).mem_vertexSet_graph _⟩ :
      V((regrowDatum R).graph)) = B (P.attach ε) :=
    (CompatibleMember.regrowAdd L hM h hg hH φ R hP).eq_of_inc_edgeOver _
      (regrowAdd_contractsTo L hM h hg hH φ R hP hφA hav haV hj) ((hBr _).mp ⟨_, rfl⟩).1
      (regrowAdd_inc_edgeOver L hM h hg hH φ R hP ε.val hε hs ha haV) hB
  -- the edges of the picture at `B_(attach ε)` are new edges at `[a, j]`
  have hnew : ∀ i, (regrowDatum R).graph.Inc (e i).val (B (P.attach ε)).val →
      ∃ k, (e i).val = ⟨regrowNewEdge S hw, Quotient.mk _ k⟩ ∧
        (regrowDatum R).graph.Inc ⟨regrowNewEdge S hw, Quotient.mk _ k⟩
          ⟨⟨a, haV⟩, Quotient.mk _ j⟩ := by
    intro i hi
    have h1e := ((her (e i)).mp ⟨i, rfl⟩).1.1
    revert hi h1e
    generalize e i = x
    obtain ⟨⟨s', b'⟩, hm⟩ := x
    intro hi h1e
    change s' = regrowNewEdge S hw at h1e
    subst h1e
    obtain ⟨k, rfl⟩ := Quotient.exists_rep b'
    refine ⟨k, rfl, ?_⟩
    rw [← hAB] at hi
    exact hi
  by_contra hne
  push Not at hne
  obtain ⟨hp0, hpl⟩ := hne
  have hlt : (P.attach ε).val < P.length := by
    have := (P.attach ε).isLt
    omega
  have h₁ : (regrowDatum R).graph.Inc (e ⟨(P.attach ε).val - 1, by omega⟩).val
      (B (P.attach ε)).val := by
    have := (hl ⟨(P.attach ε).val - 1, by omega⟩).inc_right
    rwa [show (⟨(P.attach ε).val - 1, by omega⟩ : Fin P.length).succ = P.attach ε from
      Fin.ext (by simp; omega)] at this
  have h₂ : (regrowDatum R).graph.Inc (e ⟨(P.attach ε).val, hlt⟩).val (B (P.attach ε)).val := by
    have := (hl ⟨(P.attach ε).val, hlt⟩).inc_left
    rwa [show (⟨(P.attach ε).val, hlt⟩ : Fin P.length).castSucc = P.attach ε from
      Fin.ext rfl] at this
  obtain ⟨k₁, hk₁, hi₁⟩ := hnew _ h₁
  obtain ⟨k₂, hk₂, hi₂⟩ := hnew _ h₂
  have heq := he (Subtype.ext (hk₁.trans ((regrowNewEdge_mk_eq R (h1 k₁ k₂ hi₁ hi₂)).symm.trans
    hk₂.symm)))
  have := congrArg Fin.val heq
  simp only at this
  omega

/-- Var26, §5.4 (E rows): in a picture of a regrown member, an edge `ε` at `A₀` with
`φ(ε) = [s, j]`, `s ∈ S`, and an edge `ε'` with `φ(ε') = [s', j']`, `s' ∉ S`, attach to distinct
vertices: one above `u = some w₀`, the other above `v = none`. -/
theorem regrowAdd_attach_ne_attach [Fintype E((T.contract {t.val}).regrow w S)]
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
    (hsS : s.val ∈ S) (hs'S : s'.val ∉ S)
    (hj : M₀'.vertexRel ⟨w, hw⟩ i₀ j) (hj' : M₀'.vertexRel ⟨w, hw⟩ i₀ j') :
    P.attach ε ≠ P.attach ε' := by
  have hnV : none ∈ V((T.contract {t.val}).regrow w S) := Set.mem_insert _ _
  have hsV : some w ∈ V((T.contract {t.val}).regrow w S) := some_mem_vertexSet_regrow.mpr hw
  intro h'
  have h'' := (hPic.attach_eq_attach_iff ε ε'
    (A := ⟨⟨⟨some w, hsV⟩, Quotient.mk _ j⟩, (regrowDatum R).mem_vertexSet_graph _⟩)
    (A' := ⟨⟨⟨none, hnV⟩, Quotient.mk _ j'⟩, (regrowDatum R).mem_vertexSet_graph _⟩)
    (regrowAdd_inc_edgeOver L hM h hg hH φ R hP ε.val hε hs (.inl ⟨hsS, rfl⟩) hsV)
    (regrowAdd_contractsTo L hM h hg hH φ R hP hφA (.inr rfl) hsV hj)
    (regrowAdd_inc_edgeOver L hM h hg hH φ R hP ε'.val hε' hs' (.inr ⟨hs'S, rfl⟩) hnV)
    (regrowAdd_contractsTo L hM h hg hH φ R hP hφA (.inl rfl) hnV hj')).mp h'
  cases congrArg (fun x : V((regrowDatum R).graph) ↦ x.val.1.val) h''

end RegrowAddPicture

namespace V2

section Labels

variable {d : ℕ}

/-- Var26, §5.4, Base II (L1639, L1874–1879): the label of a sheet for `∼t₁` on `A` in a member
whose `∼u`-classes on `A` are `Su` and `A \ Su`, and whose `∼v`-classes are `Sv` and `A \ Sv`:
the pair of the two labels, so that the classes of `∼t₁` are the intersections. -/
noncomputable def tLabel (Su Sv : Set (Fin d)) (j : Fin d) : Bool × Bool :=
  (Su.boolIndicator j, Sv.boolIndicator j)

/-- Var26, §5.4, Base II: two sheets have the same `tLabel` iff they lie on the same side of `Su`
and on the same side of `Sv`. -/
theorem tLabel_eq_iff {Su Sv : Set (Fin d)} {i j : Fin d} :
    tLabel Su Sv i = tLabel Su Sv j ↔ (i ∈ Su ↔ j ∈ Su) ∧ (i ∈ Sv ↔ j ∈ Sv) := by
  rw [← Set.boolIndicator_eq_boolIndicator_iff, ← Set.boolIndicator_eq_boolIndicator_iff]
  exact Prod.ext_iff

/-- `tLabel` joins the sheets outside `Su ∪ Sv` (the edge `e₁`) and separates `Su` from them. -/
example : tLabel ({0} : Set (Fin 3)) ∅ 1 = tLabel ({0} : Set (Fin 3)) ∅ 2 ∧
    tLabel ({0} : Set (Fin 3)) ∅ 0 ≠ tLabel ({0} : Set (Fin 3)) ∅ 1 := by
  refine ⟨tLabel_eq_iff.mpr ⟨by simp, by simp⟩, fun h ↦ ?_⟩
  have := (tLabel_eq_iff.mp h).1
  simp at this

/-- Degenerate: with `Su = Sv = ∅` (the shape `merge` of Configuration A) all sheets have one
label. -/
example (i j : Fin 3) : tLabel (∅ : Set (Fin 3)) ∅ i = tLabel ∅ ∅ j :=
  tLabel_eq_iff.mpr ⟨by simp, by simp⟩

/-- Var26, §5.4, Base II (the genus count on `A`): if `Su`, `Sv` are disjoint and `z ∈ C` lies
outside both, then `∼t₁` (given by `tLabel`) has one class fewer on `C` than `∼u` and `∼v`
together: `#∼t₁ + 1 = #∼u + #∼v`. (The classes of `tLabel` on `C` are the `(b, false)` of `∼u`
and the `(false, b)` of `∼v`, which share only `(false, false)`.) -/
theorem ncard_image_tLabel_add_one {Su Sv C : Set (Fin d)} (hdisj : Disjoint Su Sv) {z : Fin d}
    (hz : z ∈ C) (hzu : z ∉ Su) (hzv : z ∉ Sv) :
    (tLabel Su Sv '' C).ncard + 1 =
      (Su.boolIndicator '' C).ncard + (Sv.boolIndicator '' C).ncard := by
  classical
  have hP : Function.Injective (fun b : Bool ↦ (b, false)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hQ : Function.Injective (fun b : Bool ↦ (false, b)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hf : ∀ (S : Set (Fin d)) (j : Fin d), j ∉ S → S.boolIndicator j = false :=
    fun S j h ↦ (Set.notMem_iff_boolIndicator S j).mp h
  have hU : tLabel Su Sv '' C = (fun b ↦ (b, false)) '' (Su.boolIndicator '' C) ∪
      (fun b ↦ (false, b)) '' (Sv.boolIndicator '' C) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨j, hj, rfl⟩
      by_cases hjv : j ∈ Sv
      · refine .inr ⟨Sv.boolIndicator j, ⟨j, hj, rfl⟩, ?_⟩
        change (false, Sv.boolIndicator j) = (Su.boolIndicator j, Sv.boolIndicator j)
        rw [hf Su j (Set.disjoint_right.mp hdisj hjv)]
      · refine .inl ⟨Su.boolIndicator j, ⟨j, hj, rfl⟩, ?_⟩
        change (Su.boolIndicator j, false) = (Su.boolIndicator j, Sv.boolIndicator j)
        rw [hf Sv j hjv]
    · rintro _ (⟨_, ⟨j, hj, rfl⟩, rfl⟩ | ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
      · by_cases hju : j ∈ Su
        · refine ⟨j, hj, ?_⟩
          change (Su.boolIndicator j, Sv.boolIndicator j) = (Su.boolIndicator j, false)
          rw [hf Sv j (Set.disjoint_left.mp hdisj hju)]
        · refine ⟨z, hz, ?_⟩
          change (Su.boolIndicator z, Sv.boolIndicator z) = (Su.boolIndicator j, false)
          rw [hf Su z hzu, hf Sv z hzv, hf Su j hju]
      · by_cases hjv : j ∈ Sv
        · refine ⟨j, hj, ?_⟩
          change (Su.boolIndicator j, Sv.boolIndicator j) = (false, Sv.boolIndicator j)
          rw [hf Su j (Set.disjoint_right.mp hdisj hjv)]
        · refine ⟨z, hz, ?_⟩
          change (Su.boolIndicator z, Sv.boolIndicator z) = (false, Sv.boolIndicator j)
          rw [hf Su z hzu, hf Sv z hzv, hf Sv j hjv]
  have hI : (fun b ↦ (b, false)) '' (Su.boolIndicator '' C) ∩
      (fun b ↦ (false, b)) '' (Sv.boolIndicator '' C) = {(false, false)} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨b, -, rfl⟩, ⟨b', -, h⟩⟩
      obtain ⟨h1, -⟩ := Prod.mk.inj h
      rw [← h1]
      rfl
    · rintro _ rfl
      exact ⟨⟨false, ⟨z, hz, hf Su z hzu⟩, rfl⟩, ⟨false, ⟨z, hz, hf Sv z hzv⟩, rfl⟩⟩
  have := Set.ncard_union_add_ncard_inter ((fun b ↦ (b, false)) '' (Su.boolIndicator '' C))
    ((fun b ↦ (false, b)) '' (Sv.boolIndicator '' C))
  rwa [← hU, hI, Set.ncard_singleton, Set.ncard_image_of_injective _ hP,
    Set.ncard_image_of_injective _ hQ] at this

end Labels

section Slot

variable {α' β' : Type*} {T₀ : Graph α' β'} {d : ℕ} {M₁ : GluingDatum T₀ d} {w : α'}
  {hw : w ∈ V(T₀)} {aE : E(T₀)} {i₀ : Fin d}

/-- Var26, §5.4, Base II (L1639, L1874–1879): at a divalent vertex `w₀` with edges `aE` (at `u`)
and `bE` (at `v`), the slot of `A = [w₀, i₀]` with `∼u`-classes `Su`, `A \ Su`, `∼v`-classes
`Sv`, `A \ Sv` and `∼t₁` given by `tLabel Su Sv` satisfies DV19's slot conditions when `Su` and
`Sv` are disjoint, `∼aE` respects `Su` and `∼bE` respects `Sv` inside `A`. A point `z ∈ A`
outside `Su ∪ Sv` connects the classes; Riemann–Hurwitz above `v` holds as `val v = 2`. -/
theorem slotConditions [T₀.Loopless] [Finite E(T₀)] {Su Sv : Set (Fin d)} (hdisj : Disjoint Su Sv)
    {z : Fin d} (hz : z ∈ W3.wClass M₁ hw i₀) (hzu : z ∉ Su) (hzv : z ∉ Sv)
    (hU : ∀ i ∈ W3.wClass M₁ hw i₀, ∀ j ∈ W3.wClass M₁ hw i₀, M₁.edgeRel aE i j →
      (i ∈ Su ↔ j ∈ Su))
    (hV : ∀ e : E(T₀), T₀.Inc e.val w → e ≠ aE → ∀ i ∈ W3.wClass M₁ hw i₀,
      ∀ j ∈ W3.wClass M₁ hw i₀, M₁.edgeRel e i j → (i ∈ Sv ↔ j ∈ Sv))
    (haE : T₀.Inc aE.val w) {bE : E(T₀)} (hbE : T₀.Inc bE.val w) (hab : aE ≠ bE)
    (hdeg : T₀.degree w = 2) :
    W3.SlotConditions M₁ hw aE i₀ Su.boolIndicator Sv.boolIndicator (tLabel Su Sv) where
  tu _ _ _ _ h := Set.boolIndicator_eq_boolIndicator_iff.mpr (tLabel_eq_iff.mp h).1
  tv _ _ _ _ h := Set.boolIndicator_eq_boolIndicator_iff.mpr (tLabel_eq_iff.mp h).2
  conn i hi j hj := by
    have key : ∀ k ∈ W3.wClass M₁ hw i₀, Relation.EqvGen (fun a b ↦ a ∈ W3.wClass M₁ hw i₀ ∧
        b ∈ W3.wClass M₁ hw i₀ ∧ (Su.boolIndicator a = Su.boolIndicator b ∨
          Sv.boolIndicator a = Sv.boolIndicator b)) k z := by
      intro k hk
      refine Relation.EqvGen.rel k z ⟨hk, hz, ?_⟩
      by_cases hku : k ∈ Su
      · exact .inr (Set.boolIndicator_eq_boolIndicator_iff.mpr
          (iff_of_false (Set.disjoint_left.mp hdisj hku) hzv))
      · exact .inl (Set.boolIndicator_eq_boolIndicator_iff.mpr (iff_of_false hku hzu))
    exact Relation.EqvGen.trans _ _ _ (key i hi) (Relation.EqvGen.symm _ _ (key j hj))
  au i hi j hj h := Set.boolIndicator_eq_boolIndicator_iff.mpr (hU i hi j hj h)
  bv e he hne i hi j hj h := Set.boolIndicator_eq_boolIndicator_iff.mpr (hV e he hne i hi j hj h)
  rhv i hi := by
    rw [W2.finsum_inc_ne_of_two (W2.inc_iff_of_degree_two hdeg haE hbE hab) hab, hdeg]
    have h1 : 1 ≤ (tLabel Su Sv ''
        {j | j ∈ W3.wClass M₁ hw i₀ ∧ Sv.boolIndicator i = Sv.boolIndicator j}).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, i, ⟨hi, rfl⟩, rfl⟩
    have h2 : 1 ≤ (Quotient.mk (M₁.edgeRel bE) ''
        {j | j ∈ W3.wClass M₁ hw i₀ ∧ Sv.boolIndicator i = Sv.boolIndicator j}).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, i, ⟨hi, rfl⟩, rfl⟩
    have h0 : ((2 : ℕ) : ℤ) - 2 = 0 := by norm_num
    rw [h0, mul_zero]
    push_cast
    omega

end Slot

section PairSlot

open W3 W2

variable {α' β' : Type*} {T₀ : Graph α' β'} {d : ℕ} (M₀ : GluingDatum T₀ d) {w : α'}
  (hw : w ∈ V(T₀)) (i₀ : Fin d)

/-- Var26, §5.4, Base I (L1663–1737): the gluing relations of a member on `T_∅` (side `∅`, `u` a
leaf), as DV19's `DV19.GluingDatum.W2.leafRegrowSetoids` but with any split above `v`. Above `u`
the cells are `{jx, jy}` and singletons, above `t₁` every edge has one sheet, and above `v` the
class `A = [w₀, i₀]` splits into `A \ B₂ ∋ jx` and `A ∩ B₂ ∋ jy` (canonical elsewhere,
`∼v = ∼w₀`); the two edges at `w₀` respect `B₂` inside `A` (`hB`). -/
noncomputable def pairRegrowSetoids [T₀.Loopless] [Finite E(T₀)] {aE bE : E(T₀)} (hab : aE ≠ bE)
    (hI : ∀ e : E(T₀), T₀.Inc e.val w ↔ e = aE ∨ e = bE) (hdeg : T₀.degree w = 2) {jx jy : Fin d}
    (hjx : jx ∈ wClass M₀ hw i₀) (hjy : jy ∈ wClass M₀ hw i₀) {B₂ : Set (Fin d)} (hjxB : jx ∉ B₂)
    (hjyB : jy ∈ B₂)
    (hB : ∀ e : E(T₀), T₀.Inc e.val w → ∀ i ∈ wClass M₀ hw i₀, ∀ j, M₀.edgeRel e i j →
      (i ∈ B₂ ↔ j ∈ B₂)) :
    RegrowSetoids M₀ w ∅ hw where
  ru := splitSetoid ⊥ (wClass M₀ hw i₀) (leafMerge jx jy)
  rv := splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) B₂.boolIndicator
  rt := ⊥
  rt_le_u := bot_le
  rt_le_v := bot_le
  sup_eq := by
    refine le_antisymm (sup_le (fun i j h ↦ ?_) (fun i j h ↦ ?_)) (fun i j h ↦ ?_)
    · rw [splitSetoid_iff] at h
      rcases h with ⟨hi, hj, -⟩ | ⟨-, -, h⟩
      · exact rel_of_mem_wClass hi hj
      · exact (show i = j by simpa [Setoid.bot_def] using h) ▸ (M₀.vertexRel _).refl i
    · rw [splitSetoid_iff] at h
      rcases h with ⟨hi, hj, -⟩ | ⟨-, -, h⟩
      · exact rel_of_mem_wClass hi hj
      · exact h
    · by_cases hi : i ∈ wClass M₀ hw i₀
      · have hj := (mem_wClass_iff_of_rel h).mp hi
        have hv : ∀ a ∈ wClass M₀ hw i₀, ∀ b ∈ wClass M₀ hw i₀, (a ∈ B₂ ↔ b ∈ B₂) →
            (splitSetoid ⊥ (wClass M₀ hw i₀) (leafMerge jx jy) ⊔
              splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) B₂.boolIndicator) a b :=
          fun a ha b hb hab' ↦ (le_sup_right : splitSetoid (M₀.vertexRel ⟨w, hw⟩)
            (wClass M₀ hw i₀) B₂.boolIndicator ≤ _)
            (splitSetoid_iff.mpr (.inl ⟨ha, hb, Set.boolIndicator_eq_boolIndicator_iff.mpr hab'⟩))
        have hxy : (splitSetoid ⊥ (wClass M₀ hw i₀) (leafMerge jx jy) ⊔
            splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) B₂.boolIndicator) jx jy :=
          (le_sup_left : splitSetoid ⊥ (wClass M₀ hw i₀) (leafMerge jx jy) ≤ _)
            (splitSetoid_iff.mpr (.inl ⟨hjx, hjy, (leafMerge_eq_iff).mpr (.inr (.inl ⟨rfl, rfl⟩))⟩))
        by_cases hiB : i ∈ B₂ <;> by_cases hjB : j ∈ B₂
        · exact hv i hi j hj (iff_of_true hiB hjB)
        · exact Setoid.trans' _ (hv i hi jy hjy (iff_of_true hiB hjyB))
            (Setoid.trans' _ (Setoid.symm' _ hxy) (hv jx hjx j hj (iff_of_false hjxB hjB)))
        · exact Setoid.trans' _ (hv i hi jx hjx (iff_of_false hiB hjxB))
            (Setoid.trans' _ hxy (hv jy hjy j hj (iff_of_true hjyB hjB)))
        · exact hv i hi j hj (iff_of_false hiB hjB)
      · have hj : j ∉ wClass M₀ hw i₀ := fun hj ↦ hi ((mem_wClass_iff_of_rel h).mpr hj)
        exact (le_sup_right : splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀)
          B₂.boolIndicator ≤ _) (splitSetoid_iff.mpr (.inr ⟨hi, hj, h⟩))
  le_u := fun _ _ he ↦ absurd he (Set.notMem_empty _)
  le_v := by
    intro e he _ i j h
    have hw' := M₀.refinement ⟨w, hw⟩ e he h
    rw [splitSetoid_iff]
    by_cases hi : i ∈ wClass M₀ hw i₀
    · exact .inl ⟨hi, (mem_wClass_iff_of_rel hw').mp hi,
        Set.boolIndicator_eq_boolIndicator_iff.mpr (hB e he i hi j h)⟩
    · exact .inr ⟨hi, fun hj ↦ hi ((mem_wClass_iff_of_rel hw').mpr hj), hw'⟩
  rh_u i := by
    rw [finsum_inc_regrow_empty_some (hw := hw), degree_regrow_some_self hw, Set.empty_inter,
      Set.ncard_empty]
    change ((Quotient.mk (⊥ : Setoid (Fin d)) '' _).ncard : ℤ) - 2 ≥ _
    rw [Set.ncard_image_of_injective _ fun a b h' ↦ (Quotient.exact h' : a = b)]
    have : 1 ≤ {j | splitSetoid ⊥ (wClass M₀ hw i₀) (leafMerge jx jy) i j}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, Setoid.refl'
        (splitSetoid ⊥ (wClass M₀ hw i₀) (leafMerge jx jy)) i⟩
    push_cast
    omega
  rh_v i := by
    rw [finsum_inc_regrow_empty_none hw hab hI, degree_regrow_none hw, Set.sdiff_empty,
      ← incidenceCount_def, ← degree_eq_incidenceCount, hdeg,
      Set.ncard_image_of_injective _ fun a b h' ↦ (Quotient.exact h' : a = b)]
    set C := {j | splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) B₂.boolIndicator i j}
    have hiC : i ∈ C := Setoid.refl' (splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀)
      B₂.boolIndicator) i
    have h1 : 1 ≤ (Quotient.mk (M₀.edgeRel aE) '' C).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, i, hiC, rfl⟩
    have h2 : 1 ≤ (Quotient.mk (M₀.edgeRel bE) '' C).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, i, hiC, rfl⟩
    push_cast
    omega

variable {M₀ hw i₀} [T₀.Loopless] [Finite E(T₀)] {aE bE : E(T₀)} {hab : aE ≠ bE}
  {hI : ∀ e : E(T₀), T₀.Inc e.val w ↔ e = aE ∨ e = bE} {hdeg : T₀.degree w = 2} {jx jy : Fin d}
  {hjx : jx ∈ wClass M₀ hw i₀} {hjy : jy ∈ wClass M₀ hw i₀} {B₂ : Set (Fin d)} {hjxB : jx ∉ B₂}
  {hjyB : jy ∈ B₂}
  {hB : ∀ e : E(T₀), T₀.Inc e.val w → ∀ i ∈ wClass M₀ hw i₀, ∀ j, M₀.edgeRel e i j →
    (i ∈ B₂ ↔ j ∈ B₂)}

/-- Var26, §5.4, Base I: above `u` the cells of the member are `{jx, jy}` and singletons. -/
theorem pair_ru_iff {i k : Fin d} :
    (pairRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hjy hjxB hjyB hB).ru i k ↔
      i = k ∨ (i = jx ∧ k = jy) ∨ (i = jy ∧ k = jx) := by
  change splitSetoid _ _ _ i k ↔ _
  rw [splitSetoid_iff, leafMerge_eq_iff, Setoid.bot_def]
  constructor
  · rintro (⟨-, -, h'⟩ | ⟨-, -, h'⟩)
    · exact h'
    · exact .inl h'
  · intro h'
    by_cases hi : i ∈ wClass M₀ hw i₀
    · refine .inl ⟨hi, ?_, h'⟩
      rcases h' with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hi, hjy, hjx]
    · rcases h' with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inr ⟨hi, hi, rfl⟩
      · exact absurd hjx hi
      · exact absurd hjy hi

/-- Var26, §5.4, Base I: above `v`, inside `A`, the cells of the member are `A \ B₂` and
`A ∩ B₂`. -/
theorem pair_rv_iff_of_mem {i k : Fin d} (hi : i ∈ wClass M₀ hw i₀) :
    (pairRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hjy hjxB hjyB hB).rv i k ↔
      k ∈ wClass M₀ hw i₀ ∧ (i ∈ B₂ ↔ k ∈ B₂) := by
  change splitSetoid _ _ _ i k ↔ _
  rw [splitSetoid_iff, Set.boolIndicator_eq_boolIndicator_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ ⟨h.2.1, h.2.2⟩) (fun h ↦ absurd hi h.1),
    fun h ↦ .inl ⟨hi, h.1, h.2⟩⟩

/-- Var26, §5.4, Base I: away from `A` the member has `∼v = ∼w₀`. -/
theorem pair_rv_iff_of_not_mem {i k : Fin d} (hi : i ∉ wClass M₀ hw i₀) :
    (pairRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hjy hjxB hjyB hB).rv i k ↔
      M₀.vertexRel ⟨w, hw⟩ i k := by
  change splitSetoid _ _ _ i k ↔ _
  rw [splitSetoid_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ absurd h.1 hi) (fun h ↦ h.2.2), fun h ↦ .inr ⟨hi,
    fun hk ↦ hi ((mem_wClass_iff_of_rel h).mpr hk), h⟩⟩

/-- Var26, §5.4, Base I: above `t₁` every edge of the member has one sheet. -/
theorem pair_rt_iff {i k : Fin d} :
    (pairRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hjy hjxB hjyB hB).rt i k ↔ i = k := by
  change (⊥ : Setoid (Fin d)) i k ↔ _
  rw [Setoid.bot_def]

/-- The Base I relations glue `jx` and `jy` above the leaf `u`. -/
example : (pairRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hjy hjxB hjyB hB).ru jx jy :=
  pair_ru_iff.mpr (.inr (.inl ⟨rfl, rfl⟩))

/-- Degenerate: above `t₁` the Base I relations glue no two sheets. -/
example {i k : Fin d} (h : (pairRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hjy hjxB hjyB hB).rt i k) :
    i = k :=
  pair_rt_iff.mp h

/-- Above `v` the Base I relations keep `jx` and `jy` apart. -/
example : ¬ (pairRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hjy hjxB hjyB hB).rv jx jy :=
  fun h ↦ hjxB (((pair_rv_iff_of_mem hjx).mp h).2.mpr hjyB)

/-- Var26, §5.4, Base I: the member keeps the genus, `#∼t₁ + #∼w₀ = #∼u + #∼v`
(`d + #∼w₀ = (d - 1) + (#∼w₀ + 1)`). -/
theorem genus_pair :
    (regrowDatum (pairRegrowSetoids M₀ hw i₀ hab hI hdeg hjx hjy hjxB hjyB hB)).graph.genus =
      M₀.graph.genus := by
  classical
  refine genus_regrowDatum _ ?_
  set A := wClass M₀ hw i₀ with hAdef
  have hxy : jx ≠ jy := fun h' ↦ hjxB (h' ▸ hjyB)
  have hinj : Function.Injective (Quotient.mk (⊥ : Setoid (Fin d))) := fun a b h' ↦
    (Quotient.exact h' : a = b)
  have hbot : Nat.card (Quotient (⊥ : Setoid (Fin d))) = d := by
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, Quotient.mk_surjective⟩),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  change Nat.card (Quotient (⊥ : Setoid (Fin d))) + Nat.card (Quotient (M₀.vertexRel ⟨w, hw⟩)) =
    Nat.card (Quotient (splitSetoid ⊥ A (leafMerge jx jy))) +
    Nat.card (Quotient (splitSetoid (M₀.vertexRel ⟨w, hw⟩) A B₂.boolIndicator))
  rw [hbot, card_quotient_splitSetoid, card_quotient_splitSetoid,
    card_quotient_eq_add (M₀.vertexRel ⟨w, hw⟩) A fun i j h ↦ mem_wClass_iff_of_rel h,
    Set.ncard_image_of_injective _ hinj]
  have h1 : (Quotient.mk (M₀.vertexRel ⟨w, hw⟩) '' A).ncard = 1 := by
    rw [Set.ncard_eq_one]
    refine ⟨Quotient.mk _ i₀, Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨i₀, Setoid.refl' _ i₀, rfl⟩, ?_⟩⟩
    rintro _ ⟨j, hj, rfl⟩
    exact (Quotient.sound hj).symm
  have hmerge : leafMerge jx jy '' A = A \ {jy} := by
    ext k
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      unfold leafMerge
      split_ifs with h'
      · exact ⟨hjx, hxy⟩
      · exact ⟨hj, h'⟩
    · rintro ⟨hk, hky⟩
      exact ⟨k, hk, by unfold leafMerge; rw [ite_eq_right hky]⟩
  have hgV : (B₂.boolIndicator '' A).ncard = 2 :=
    Set.ncard_image_boolIndicator_eq_two hjy hjyB hjx hjxB
  have hA := Set.ncard_add_ncard_compl A
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hA
  have hA2 : 1 ≤ A.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨jy, hjy⟩
  rw [hmerge, Set.ncard_sdiff_singleton_of_mem hjy, hgV, h1]
  omega

end PairSlot

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A : V(M₀.graph)} {u v : V(T)}

section Member

/-- Var26, §5.4, Base II (L1639, L1874–1879), the member of a slot: in a copy `M₁ ≅ M₀` (through
`φ` fixing the tree and the vertices `[w₀, i]`), the slot of `A = [w₀, i₀]` at the divalent
vertex `w₀` (edges `aE` at `u`, `bE` at `v`) with side `{aE}`, given by disjoint sets of sheets
`Su`, `Sv` (`DV19.GluingDatum.V2.slotConditions`), with `r ≥ 1` at `A_u = A \ Su` (`hr1u`)
and at `A_v = A \ Sv` (`hr1v`), the dangling-no-glue witnesses (`hAu`, `hAv`), the classes `Su`
(the edge `e″`) and `Sv` (the edge `e′`) live (`hlu`, `hlv`), and `e₁ = [t₁, z₀]` a whole edge of
`H` once the genus is kept (`he₁`), gives a member of `P*(M₀)` (`regrowAdd`), compatible with `L`,
whose side at `some w₀` is `{aE}`, and whose pictures at `A` attach two edges `ε`, `ε'` above `aE`
to the same vertex iff their sheets lie on the same side of `Su`, two edges above `bE` iff their
sheets lie on the same side of `Sv`, an edge above `aE` and one above `bE` to distinct vertices
(above `u` and `v`), and an edge above `aE` with sheet in `Su`, or above `bE` with sheet in `Sv`,
at an end of the path (that vertex meets one new edge,
`DV19.GluingDatum.regrowAdd_attach_val_eq_zero_or`). Both ends are divalent, so `ch u = ch v = 1`
(`DV19.GluingDatum.isChangeMinimal_regrowDatum_of_le`). -/
theorem exists_slot_member (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) {M₁ : GluingDatum (T.contract {t.val}) d}
    (φ : M₀.Iso M₁) (hφe : ∀ s, φ.tree.edgeEquiv s = s) (hφv : ∀ y, φ.tree.vertexEquiv y = y)
    (hφw : ∀ i, φ.graphVertex ⟨contractVertex {t.val} u, Quotient.mk _ i⟩ =
      ⟨contractVertex {t.val} u, Quotient.mk _ i⟩)
    {i₀ : Fin d} (hA₀ : A.val = ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩)
    {aE bE : E(T.contract {t.val})}
    (haE : (T.contract {t.val}).Inc aE.val (contractVertex {t.val} u).val)
    (hbE : (T.contract {t.val}).Inc bE.val (contractVertex {t.val} u).val) (hab : aE ≠ bE)
    {Su Sv : Set (Fin d)}
    (hc : W3.SlotConditions M₁ (contractVertex {t.val} u).prop aE i₀ Su.boolIndicator
      Sv.boolIndicator (tLabel Su Sv))
    (hdisj : Disjoint Su Sv)
    {z₀ : Fin d} (hz₀ : z₀ ∈ W3.wClass M₁ (contractVertex {t.val} u).prop i₀) (hz₀u : z₀ ∉ Su)
    (hz₀v : z₀ ∉ Sv)
    (hr1u : 3 ≤ (tLabel Su Sv '' (W3.wClass M₁ (contractVertex {t.val} u).prop i₀ \ Su)).ncard +
      (Quotient.mk (M₁.edgeRel aE) ''
        (W3.wClass M₁ (contractVertex {t.val} u).prop i₀ \ Su)).ncard)
    (hr1v : 3 ≤ (tLabel Su Sv '' (W3.wClass M₁ (contractVertex {t.val} u).prop i₀ \ Sv)).ncard +
      (Quotient.mk (M₁.edgeRel bE) ''
        (W3.wClass M₁ (contractVertex {t.val} u).prop i₀ \ Sv)).ncard)
    (hAu : ∀ i ∈ W3.wClass M₁ (contractVertex {t.val} u).prop i₀,
      ∃ j ∈ W3.wClass M₁ (contractVertex {t.val} u).prop i₀, (i ∈ Su ↔ j ∈ Su) ∧
        ¬ M₁.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩)
    (hAv : ∀ i ∈ W3.wClass M₁ (contractVertex {t.val} u).prop i₀,
      ∃ j ∈ W3.wClass M₁ (contractVertex {t.val} u).prop i₀, (i ∈ Sv ↔ j ∈ Sv) ∧
        ¬ M₁.graph.IsDanglingEdge ⟨bE, Quotient.mk _ j⟩)
    (hlu : ∀ k ∈ Su, W3.SlotLiveT M₁ (contractVertex {t.val} u).prop aE i₀ Su.boolIndicator
      Sv.boolIndicator (tLabel Su Sv) k)
    (hlv : ∀ k ∈ Sv, W3.SlotLiveT M₁ (contractVertex {t.val} u).prop aE i₀ Su.boolIndicator
      Sv.boolIndicator (tLabel Su Sv) k)
    (he₁ : (regrowDatum (W3.slotRegrowSetoids _ _ _ haE hc)).graph.genus = M₁.graph.genus →
      ¬ (regrowDatum (W3.slotRegrowSetoids _ _ _ haE hc)).graph.IsDanglingEdge
        ⟨regrowNewEdge _ (contractVertex {t.val} u).prop, Quotient.mk _ z₀⟩ ∧
      chain (regrowDatum (W3.slotRegrowSetoids _ _ _ haE hc)).graph
          ⟨regrowNewEdge _ (contractVertex {t.val} u).prop, Quotient.mk _ z₀⟩ ⊆
        {⟨regrowNewEdge _ (contractVertex {t.val} u).prop, Quotient.mk _ z₀⟩}) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧
      (∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧ N.side f x ∩ W4.edgesAt t u = {aE}) ∧
      ∀ P : LocalPicture M₀ A m, N.HasPictureVia f A P →
        (∀ (ε ε' : M₀.graph.ndEdges A.val) (s s' : E(T.contract {t.val})) (j j' : Fin d),
          φ.graphEdge ε.val.val = ⟨s, Quotient.mk _ j⟩ →
          φ.graphEdge ε'.val.val = ⟨s', Quotient.mk _ j'⟩ →
          (s = aE → s' = aE → (P.attach ε = P.attach ε' ↔ (j ∈ Su ↔ j' ∈ Su))) ∧
          (s ≠ aE → s' ≠ aE → (P.attach ε = P.attach ε' ↔ (j ∈ Sv ↔ j' ∈ Sv))) ∧
          (s = aE → s' ≠ aE → P.attach ε ≠ P.attach ε')) ∧
        ∀ (ε : M₀.graph.ndEdges A.val) (s : E(T.contract {t.val})) (j : Fin d),
          φ.graphEdge ε.val.val = ⟨s, Quotient.mk _ j⟩ → (s = aE ∧ j ∈ Su) ∨ (s ≠ aE ∧ j ∈ Sv) →
          (P.attach ε).val = 0 ∨ (P.attach ε).val = P.length := by
  classical
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  set C := W3.wClass M₁ hwV i₀ with hCdef
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have hcmM := hM.isChangeMinimal
  -- `ch w₀ = 2` (Eq. (C), `val w₀ = 2`), change-minimal elsewhere, in the copy
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 2 := by
    have hC := h.change_add_degree huv hg hcmM
    rw [hw] at hC
    push_cast at hC
    omega
  have hcm₁ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₁.toDTMorphism.IsChangeMinimalAt y := by
    intro y hy
    have h1 := φ.change_vertexEquiv y
    rw [hφv] at h1
    unfold DTMorphism.IsChangeMinimalAt
    rw [h1]
    exact h.isChangeMinimalAt_of_ne huv hcmM fun h' ↦ hy (congrArg Subtype.val h')
  have hchw₁ : M₁.toDTMorphism.change ⟨w, hwV⟩ = 2 := by
    have h1 := φ.change_vertexEquiv (contractVertex {t.val} u)
    rw [hφv] at h1
    exact h1.trans hch₀
  -- `r₀ = 0` at the vertices above `w₀` other than `A` (Lemma 5.1)
  obtain ⟨A', -, -, -, hA'B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A' := by
    by_contra hne
    have := (hA'B A hne).1
    omega
  have hrout : ∀ i ∉ C,
      M₁.toDTMorphism.r ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ ≤ 1 := by
    intro i hi
    set B₀ : V(M₀.graph) :=
      ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ with hB₀
    have hB : φ.toGraphIso.vertexEquiv B₀ =
        ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ :=
      Subtype.ext ((Iso.toGraphIso_vertexEquiv_apply φ B₀).trans (hφw i))
    have hBA : B₀ ≠ A := by
      intro hBA
      apply hi
      have h2 : (φ.toGraphIso.vertexEquiv B₀).val =
          ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ := by
        rw [hBA, Iso.toGraphIso_vertexEquiv_apply, hA₀, hφw]
      rw [hB] at h2
      exact (M₁.vertexRel _).symm (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h2).2))
    rw [← hB, φ.r_toGraphIso, (hA'B B₀ hBA).2 rfl]
    norm_num
  -- the classes of `∼u` and `∼v` through `z₀`: `A_u = A \ Su`, `A_v = A \ Sv`
  have hXu : {j | j ∈ C ∧ Su.boolIndicator z₀ = Su.boolIndicator j} = C \ Su :=
    Set.ext fun j ↦ ⟨fun h' ↦ ⟨h'.1, fun hj ↦ hz₀u
      ((Set.boolIndicator_eq_boolIndicator_iff.mp h'.2).mpr hj)⟩,
      fun h' ↦ ⟨h'.1, Set.boolIndicator_eq_boolIndicator_iff.mpr (iff_of_false hz₀u h'.2)⟩⟩
  have hXv : {j | j ∈ C ∧ Sv.boolIndicator z₀ = Sv.boolIndicator j} = C \ Sv :=
    Set.ext fun j ↦ ⟨fun h' ↦ ⟨h'.1, fun hj ↦ hz₀v
      ((Set.boolIndicator_eq_boolIndicator_iff.mp h'.2).mpr hj)⟩,
      fun h' ↦ ⟨h'.1, Set.boolIndicator_eq_boolIndicator_iff.mpr (iff_of_false hz₀v h'.2)⟩⟩
  -- genus: `#∼t₁ + 1 = #∼u + #∼v` on `A`
  have hcount := ncard_image_tLabel_add_one (C := C) hdisj hz₀ hz₀u hz₀v
  set R := W3.slotRegrowSetoids Su.boolIndicator Sv.boolIndicator (tLabel Su Sv) haE hc
    with hRdef
  have : Fintype E((T.contract {t.val}).regrow w {aE.val}) :=
    @Fintype.ofFinite _ (finite_edgeSet_regrow (S := {aE.val}) M₁ hwV).to_subtype
  have hgen' := W3.genus_slot haE hc hcount
  have hI := W2.inc_iff_of_degree_two hw haE hbE hab
  have hinc2 : ((T.contract {t.val}).incidenceSet w).ncard = 2 := by
    rw [← hw, degree_eq_incidenceCount, incidenceCount_def]
  have hsV : some w ∈ V((T.contract {t.val}).regrow w {aE.val}) :=
    some_mem_vertexSet_regrow.mpr hwV
  have hnV : none ∈ V((T.contract {t.val}).regrow w {aE.val}) := by
    rw [vertexSet_regrow]; exact Set.mem_insert _ _
  -- change-minimal: `r(A_u) = r(A_v) = 1`, so `ch u = ch v = 1`
  have hcm : (regrowDatum R).toDTMorphism.IsChangeMinimal := by
    refine isChangeMinimal_regrowDatum_of_le R hcm₁ hgen' (cu := 1) (cv := 1)
      (by rw [hchw₁]; norm_num) ?_ ?_ ?_ ?_
    · rw [degree_regrow_some_self hwV, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr haE),
        Set.ncard_singleton]
      norm_num
    · rw [degree_regrow_none hwV, Set.ncard_sdiff_singleton_of_mem haE, hinc2]
      norm_num
    · have hr := W3.r_slot_u haE hc hz₀
      rw [hXu] at hr
      have hle := (regrowDatum R).toDTMorphism.r_le_change
        ⟨⟨⟨some w, hsV⟩, Quotient.mk _ z₀⟩, (regrowDatum R).mem_vertexSet_graph _⟩
      change _ ≤ (regrowDatum R).toDTMorphism.change ⟨some w, hsV⟩ at hle
      have h3 : (3 : ℤ) ≤ ((tLabel Su Sv '' (C \ Su)).ncard +
          (Quotient.mk (M₁.edgeRel aE) '' (C \ Su)).ncard : ℕ) := by exact_mod_cast hr1u
      push_cast at h3
      change _ = _ at hr
      linarith
    · have hr := W3.r_slot_v haE hc hz₀
      rw [hXv, W2.finsum_inc_ne_of_two hI hab, hw] at hr
      have hle := (regrowDatum R).toDTMorphism.r_le_change
        ⟨⟨⟨none, hnV⟩, Quotient.mk _ z₀⟩, (regrowDatum R).mem_vertexSet_graph _⟩
      change _ ≤ (regrowDatum R).toDTMorphism.change ⟨none, hnV⟩ at hle
      have h3 : (3 : ℤ) ≤ ((tLabel Su Sv '' (C \ Sv)).ncard +
          (Quotient.mk (M₁.edgeRel bE) '' (C \ Sv)).ncard : ℕ) := by exact_mod_cast hr1v
      push_cast at h3 hr
      change _ = _ at hr
      linarith
  obtain ⟨hnd₁, hch₁⟩ := he₁ hgen'
  have hP := W3.isPossiblyFullDim_slotAdd_of_isChangeMinimal hM h hg hH φ haE hc hrout hcount hcm
    (fun i hi _ ↦ by
      obtain ⟨j, hj, hij, hnd⟩ := hAu i hi
      exact ⟨j, hj, Set.boolIndicator_eq_boolIndicator_iff.mpr hij, hnd⟩)
    (fun i hi _ ↦ by
      obtain ⟨j, hj, hij, hnd⟩ := hAv i hi
      exact ⟨j, hj, Set.boolIndicator_eq_boolIndicator_iff.mpr hij, bE, hbE, hab.symm, hnd⟩)
    hz₀ hnd₁ hch₁
    (fun i _ ↦ by
      by_cases hiu : i ∈ Su
      · exact .inr (.inl (hlu i hiu))
      · by_cases hiv : i ∈ Sv
        · exact .inr (.inl (hlv i hiv))
        · exact .inl (tLabel_eq_iff.mpr ⟨iff_of_false hiu hz₀u, iff_of_false hiv hz₀v⟩))
  obtain ⟨hN, hf⟩ := CompatibleMember.regrowAdd_spec L hM h hg hH φ R hP
  have hsideA : (CompatibleMember.regrowAdd L hM h hg hH φ R hP).side
      (φ.trans (isoRegrowLimit (M₀ := M₁) (S := {aE.val}) hwV)) ⟨some w, hsV⟩ ∩
        W4.edgesAt t u = {aE} := by
    ext s
    rw [Set.mem_inter_iff, side_regrowAdd_some L hM h hg hH φ hφe R hP s, Set.mem_singleton_iff]
    refine ⟨fun h' ↦ Subtype.ext h'.1.2, fun h' ↦ ?_⟩
    subst h'
    exact ⟨⟨haE, rfl⟩, haE⟩
  refine ⟨CompatibleMember.regrowAdd L hM h hg hH φ R hP,
    φ.trans (isoRegrowLimit (M₀ := M₁) (S := {aE.val}) hwV), hN, hf,
    ⟨⟨some w, hsV⟩, regrow_inc_none.mpr ⟨hwV, .inl rfl⟩, hsideA⟩, ?_⟩
  -- the attach partition: by `∼u` above `aE`, by `∼v` above `bE`
  intro P hPic
  have hφA : φ.graphVertex A.val = ⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩ := by rw [hA₀, hφw]
  have hinc : ∀ (x : M₀.graph.ndEdges A.val) (s₁ : E(T.contract {t.val})) (j₁ : Fin d),
      φ.graphEdge x.val.val = ⟨s₁, Quotient.mk _ j₁⟩ →
      (T.contract {t.val}).Inc s₁.val w ∧ j₁ ∈ C := by
    intro x s₁ j₁ hx
    have hmem : φ.toGraphIso.edgeEquiv x.val ∈
        M₁.graph.ndEdges (φ.toGraphIso.vertexEquiv A).val :=
      (φ.ndEdges_vertexEquiv A) ▸ ⟨x.val, x.prop, rfl⟩
    have h1 := hmem.1
    rw [Iso.toGraphIso_edgeEquiv_apply, hx, Iso.toGraphIso_vertexEquiv_apply, hφA] at h1
    have h2 := W3.mem_wClass_of_graph_inc h1
    exact ⟨h2.1, h2.2 j₁ ((M₁.edgeRel s₁).refl j₁)⟩
  refine ⟨fun ε ε' s s' j j' hε hε' ↦ ?_, fun ε s j hε hsj ↦ ?_⟩
  · obtain ⟨hsw, hjC⟩ := hinc ε s j hε
    obtain ⟨hsw', hjC'⟩ := hinc ε' s' j' hε'
    have key := regrowAdd_attach_eq_attach_iff L hM h hg hH φ R hP hφA hPic ε ε' hε hε' hsw hsw'
      hjC hjC'
    refine ⟨fun hs hs' ↦ ?_, fun hs hs' ↦ ?_, fun hs hs' ↦ ?_⟩
    · rw [key.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val hs))
        (Set.mem_singleton_iff.mpr (congrArg Subtype.val hs')), W3.slot_ru_iff haE hc hjC,
        Set.boolIndicator_eq_boolIndicator_iff]
      exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hjC', h'⟩⟩
    · rw [key.1 (fun h' ↦ hs (Subtype.ext h')) (fun h' ↦ hs' (Subtype.ext h')),
        W3.slot_rv_iff haE hc hjC, Set.boolIndicator_eq_boolIndicator_iff]
      exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hjC', h'⟩⟩
    · exact regrowAdd_attach_ne_attach L hM h hg hH φ R hP hφA hPic ε ε' hε hε' hsw hsw'
        (Set.mem_singleton_iff.mpr (congrArg Subtype.val hs)) (fun h' ↦ hs' (Subtype.ext h'))
        hjC hjC'
  · -- the vertex of `Su` above `u`, or of `Sv` above `v`, meets one new edge: an end
    obtain ⟨hsw, hjC⟩ := hinc ε s j hε
    have hrt : ∀ k k', k ∈ C → k' ∈ C → ((k ∈ Su ∧ k' ∈ Su) ∨ (k ∈ Sv ∧ k' ∈ Sv)) →
        R.rt k k' := by
      intro k k' hk hk' hkk
      refine (W3.slot_rt_iff haE hc hk).mpr ⟨hk', tLabel_eq_iff.mpr ?_⟩
      rcases hkk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨iff_of_true h1 h2, iff_of_false (Set.disjoint_left.mp hdisj h1)
          (Set.disjoint_left.mp hdisj h2)⟩
      · exact ⟨iff_of_false (Set.disjoint_right.mp hdisj h1) (Set.disjoint_right.mp hdisj h2),
          iff_of_true h1 h2⟩
    rcases hsj with ⟨hsa, hjS⟩ | ⟨hs, hjS⟩
    · refine regrowAdd_attach_val_eq_zero_or L hM h hg hH φ R hP hφA hPic ε hε hsw hjC
        (a := some w) (.inl ⟨Set.mem_singleton_iff.mpr (congrArg Subtype.val hsa), rfl⟩) hsV
        fun k k' hk hk' ↦ ?_
      have hu : ∀ k, (regrowDatum R).graph.Inc ⟨regrowNewEdge _ hwV, Quotient.mk _ k⟩
          ⟨⟨some w, hsV⟩, Quotient.mk _ j⟩ → k ∈ C ∧ k ∈ Su := by
        intro k hk
        rw [graph_inc] at hk
        obtain ⟨-, k'', hk1, hk2⟩ := hk
        have h1 : R.rt k'' k := Quotient.exact hk1
        have h2 : R.ru k'' j := by
          have := Quotient.exact hk2
          change regrowVertexRel M₁ w {aE.val} R.ru R.rv ⟨some w, hsV⟩ k'' j at this
          rwa [regrowVertexRel_self] at this
        obtain ⟨hkC, hk⟩ := (W3.slot_ru_iff haE hc hjC).mp (R.ru.trans (R.ru.symm h2)
          (R.rt_le_u h1))
        exact ⟨hkC, (Set.boolIndicator_eq_boolIndicator_iff.mp hk).mp hjS⟩
      obtain ⟨h1C, h1S⟩ := hu k hk
      obtain ⟨h2C, h2S⟩ := hu k' hk'
      exact hrt k k' h1C h2C (.inl ⟨h1S, h2S⟩)
    · refine regrowAdd_attach_val_eq_zero_or L hM h hg hH φ R hP hφA hPic ε hε hsw hjC
        (a := none) (.inr ⟨fun h' ↦ hs (Subtype.ext h'), rfl⟩) hnV fun k k' hk hk' ↦ ?_
      have hv : ∀ k, (regrowDatum R).graph.Inc ⟨regrowNewEdge _ hwV, Quotient.mk _ k⟩
          ⟨⟨none, hnV⟩, Quotient.mk _ j⟩ → k ∈ C ∧ k ∈ Sv := by
        intro k hk
        rw [graph_inc] at hk
        obtain ⟨-, k'', hk1, hk2⟩ := hk
        have h1 : R.rt k'' k := Quotient.exact hk1
        have h2 : R.rv k'' j := Quotient.exact hk2
        obtain ⟨hkC, hk⟩ := (W3.slot_rv_iff haE hc hjC).mp (R.rv.trans (R.rv.symm h2)
          (R.rt_le_v h1))
        exact ⟨hkC, (Set.boolIndicator_eq_boolIndicator_iff.mp hk).mp hjS⟩
      obtain ⟨h1C, h1S⟩ := hv k hk
      obtain ⟨h2C, h2S⟩ := hv k' hk'
      exact hrt k k' h1C h2C (.inr ⟨h1S, h2S⟩)

/-- Var26, §5.4, Base I (L1663–1737), the member of a pairing: in a copy `M₁ ≅ M₀` (through `φ`
fixing the tree and the vertices `[w₀, i]`), the member on `T_∅` (side `∅`, `u` a leaf) of
`DV19.GluingDatum.V2.pairRegrowSetoids`: the cell `{jx, jy}` above `u` has `r = 2`, the edges
`[t₁, jx]`, `[t₁, jy]` form the one edge of `H` above `t₁` (both ends `A \ B₂ ∋ jx` and
`A ∩ B₂ ∋ jy` above `v` carry the two non-dangling edges `[aE, ·]`, `[bE, ·]`, `hnd`), and every
other new edge ends at a leaf above `u`. It is a member of `P*(M₀)` (`regrowAdd`), compatible
with `L`, with side `∅` at `some w₀`, and its pictures at `A` attach two edges at `A` to the
same vertex iff their sheets lie on the same side of `B₂`. -/
theorem exists_pair_member (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) {M₁ : GluingDatum (T.contract {t.val}) d}
    (φ : M₀.Iso M₁) (hφe : ∀ s, φ.tree.edgeEquiv s = s) (hφv : ∀ y, φ.tree.vertexEquiv y = y)
    (hφw : ∀ i, φ.graphVertex ⟨contractVertex {t.val} u, Quotient.mk _ i⟩ =
      ⟨contractVertex {t.val} u, Quotient.mk _ i⟩)
    {i₀ : Fin d} (hA₀ : A.val = ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩)
    {aE bE : E(T.contract {t.val})}
    (haE : (T.contract {t.val}).Inc aE.val (contractVertex {t.val} u).val)
    (hbE : (T.contract {t.val}).Inc bE.val (contractVertex {t.val} u).val) (hab : aE ≠ bE)
    {jx jy : Fin d} (hjx : jx ∈ W3.wClass M₁ (contractVertex {t.val} u).prop i₀)
    (hjy : jy ∈ W3.wClass M₁ (contractVertex {t.val} u).prop i₀) {B₂ : Set (Fin d)}
    (hjxB : jx ∉ B₂) (hjyB : jy ∈ B₂)
    (hB : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val
      (contractVertex {t.val} u).val → ∀ i ∈ W3.wClass M₁ (contractVertex {t.val} u).prop i₀,
        ∀ j, M₁.edgeRel e i j → (i ∈ B₂ ↔ j ∈ B₂))
    (hnd : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val
      (contractVertex {t.val} u).val → ¬ M₁.graph.IsDanglingEdge ⟨e, Quotient.mk _ jx⟩ ∧
        ¬ M₁.graph.IsDanglingEdge ⟨e, Quotient.mk _ jy⟩) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧
      (∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧ N.side f x ∩ W4.edgesAt t u = ∅) ∧
      ∀ P : LocalPicture M₀ A m, N.HasPictureVia f A P →
        ∀ (ε ε' : M₀.graph.ndEdges A.val) (s s' : E(T.contract {t.val})) (j j' : Fin d),
          φ.graphEdge ε.val.val = ⟨s, Quotient.mk _ j⟩ →
          φ.graphEdge ε'.val.val = ⟨s', Quotient.mk _ j'⟩ →
          (P.attach ε = P.attach ε' ↔ (j ∈ B₂ ↔ j' ∈ B₂)) := by
  classical
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  set C := W3.wClass M₁ hwV i₀ with hCdef
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have hcmM := hM.isChangeMinimal
  -- `ch w₀ = 2` (Eq. (C), `val w₀ = 2`), change-minimal elsewhere, in the copy
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 2 := by
    have hC := h.change_add_degree huv hg hcmM
    rw [hw] at hC
    push_cast at hC
    omega
  have hcm₁ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₁.toDTMorphism.IsChangeMinimalAt y := by
    intro y hy
    have h1 := φ.change_vertexEquiv y
    rw [hφv] at h1
    unfold DTMorphism.IsChangeMinimalAt
    rw [h1]
    exact h.isChangeMinimalAt_of_ne huv hcmM fun h' ↦ hy (congrArg Subtype.val h')
  have hchw₁ : M₁.toDTMorphism.change ⟨w, hwV⟩ = 2 := by
    have h1 := φ.change_vertexEquiv (contractVertex {t.val} u)
    rw [hφv] at h1
    exact h1.trans hch₀
  -- `r₀ = 0` at the vertices above `w₀` other than `A` (Lemma 5.1)
  obtain ⟨A', -, -, -, hA'B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A' := by
    by_contra hne
    have := (hA'B A hne).1
    omega
  have hrout : ∀ i ∉ C,
      M₁.toDTMorphism.r ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ ≤ 1 := by
    intro i hi
    set B₀ : V(M₀.graph) :=
      ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ with hB₀
    have hB' : φ.toGraphIso.vertexEquiv B₀ =
        ⟨⟨⟨w, hwV⟩, Quotient.mk _ i⟩, M₁.mem_vertexSet_graph _⟩ :=
      Subtype.ext ((Iso.toGraphIso_vertexEquiv_apply φ B₀).trans (hφw i))
    have hBA : B₀ ≠ A := by
      intro hBA
      apply hi
      have h2 : (φ.toGraphIso.vertexEquiv B₀).val =
          ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ := by
        rw [hBA, Iso.toGraphIso_vertexEquiv_apply, hA₀, hφw]
      rw [hB'] at h2
      exact (M₁.vertexRel _).symm (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h2).2))
    rw [← hB', φ.r_toGraphIso, (hA'B B₀ hBA).2 rfl]
    norm_num
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₁ : M₁.toDTMorphism.DanglingNoGlue := φ.danglingNoGlue (h.danglingNoGlue hg hPM.2.2.2.1)
  have hI := W2.inc_iff_of_degree_two hw haE hbE hab
  have hxy : jx ≠ jy := fun h' ↦ hjxB (h' ▸ hjyB)
  have hvn : none ∈ V((T.contract {t.val}).regrow w ∅) := by
    rw [vertexSet_regrow]; exact Set.mem_insert _ _
  have hun : some w ∈ V((T.contract {t.val}).regrow w ∅) := some_mem_vertexSet_regrow.mpr hwV
  set R := pairRegrowSetoids M₁ hwV i₀ hab hI hw hjx hjy hjxB hjyB hB with hRdef
  set D := regrowDatum R with hDdef
  have : Fintype E((T.contract {t.val}).regrow w ∅) :=
    @Fintype.ofFinite _ (finite_edgeSet_regrow (S := ∅) M₁ hwV).to_subtype
  have hgen : D.graph.genus = M₁.graph.genus := genus_pair
  have hru : ∀ {i k}, R.ru i k ↔ i = k ∨ (i = jx ∧ k = jy) ∨ (i = jy ∧ k = jx) := pair_ru_iff
  have hrt : ∀ {i k}, R.rt i k ↔ i = k := pair_rt_iff
  have hrvA : ∀ {i k}, i ∈ C → (R.rv i k ↔ k ∈ C ∧ (i ∈ B₂ ↔ k ∈ B₂)) := fun hi ↦
    pair_rv_iff_of_mem (hab := hab) (hI := hI) (hdeg := hw) (hjx := hjx) (hjy := hjy)
      (hjxB := hjxB) (hjyB := hjyB) (hB := hB) hi
  have hrvO : ∀ {i k}, i ∉ C → (R.rv i k ↔ M₁.vertexRel ⟨w, hwV⟩ i k) := fun hi ↦
    pair_rv_iff_of_not_mem (hab := hab) (hI := hI) (hdeg := hw) (hjx := hjx) (hjy := hjy)
      (hjxB := hjxB) (hjyB := hjyB) (hB := hB) hi
  have : Finite V((T.contract {t.val}).regrow w ∅) := D.finite_vertexSet.to_subtype
  have : Finite V(D.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(D.graph) := by
    have := D.finite_edgeSet.to_subtype
    rw [edgeSet_graph]; infer_instance
  have : ((T.contract {t.val}).regrow w ∅).Loopless := D.isTree.loopless
  -- the edges at the cell `{jx, jy}` above the leaf `u`: `[t₁, jx]` and `[t₁, jy]`
  have hAu : ∀ f', D.graph.Inc f' ⟨⟨some w, hun⟩, Quotient.mk _ jx⟩ →
      f' = ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jx⟩ ∨
        f' = ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jy⟩ :=
    fun f' hf' ↦ forall_inc_regrow_some_self R jx (P := fun f' ↦
      f' = ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jx⟩ ∨
        f' = ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jy⟩)
      (fun k hk ↦ by
        rcases hru.mp hk with rfl | ⟨-, rfl⟩ | ⟨h', -⟩
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd h' hxy)
      (fun _ _ he _ _ ↦ absurd he (Set.notMem_empty _)) f' hf'
  -- the two new edges at that cell and their other ends `[v, jx]`, `[v, jy]`
  have hjyx : (⟨⟨some w, hun⟩, Quotient.mk _ jy⟩ :
      Σ x : V((T.contract {t.val}).regrow w ∅), Quotient (D.vertexRel x)) =
        ⟨⟨some w, hun⟩, Quotient.mk _ jx⟩ := by
    refine congrArg (Sigma.mk _) (Quotient.sound ?_)
    change regrowVertexRel M₁ w ∅ R.ru R.rv ⟨some w, hun⟩ jy jx
    rw [regrowVertexRel_self]
    exact hru.mpr (.inr (.inr ⟨rfl, rfl⟩))
  have hlx : D.graph.IsLink ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jx⟩
      ⟨⟨none, hvn⟩, Quotient.mk _ jx⟩ ⟨⟨some w, hun⟩, Quotient.mk _ jx⟩ :=
    D.isLink_mk (regrow_isLink_none_some_none hwV).symm jx
  have hly : D.graph.IsLink ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jy⟩
      ⟨⟨some w, hun⟩, Quotient.mk _ jx⟩ ⟨⟨none, hvn⟩, Quotient.mk _ jy⟩ := by
    rw [← hjyx]
    exact D.isLink_mk (regrow_isLink_none_some_none hwV) jy
  have hne_xy : (⟨regrowNewEdge ∅ hwV, Quotient.mk _ jx⟩ :
      Σ s : E((T.contract {t.val}).regrow w ∅), Quotient (D.edgeRel s)) ≠
        ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jy⟩ := fun h' ↦
    hxy (hrt.mp (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2)))
  -- the old edges at `[v, jx]`, `[v, jy]` are not dangling
  have hold : ∀ (e : E(T.contract {t.val})), (T.contract {t.val}).Inc e.val w → ∀ j,
      j = jx ∨ j = jy →
      D.graph.Inc ⟨⟨some e.val, (some_mem_edgeSet_regrow hwV).mpr e.prop⟩, Quotient.mk _ j⟩
        ⟨⟨none, hvn⟩, Quotient.mk _ j⟩ ∧
      ¬ D.graph.IsDanglingEdge
        ⟨⟨some e.val, (some_mem_edgeSet_regrow hwV).mpr e.prop⟩, Quotient.mk _ j⟩ := by
    intro e he j hj
    refine ⟨inc_regrow_some_none R he (Set.notMem_empty _) (R.rv.refl j), fun h' ↦ ?_⟩
    have hd := (isDanglingEdge_regrowDatum_some_iff R hgen e.prop _ j).mp h'
    rcases hj with rfl | rfl
    exacts [(hnd e he).1 hd, (hnd e he).2 hd]
  have hndtx : ¬ D.graph.IsDanglingEdge ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jx⟩ :=
    Graph.not_isDanglingEdge_of_isLink_of_isLink D.connected_graph hlx hly hne_xy.symm
      (hold aE haE jx (.inl rfl)).1 (regrowNewEdge_mk_ne_some R _ _ _).symm
      (hold aE haE jx (.inl rfl)).2 (hold aE haE jy (.inr rfl)).1
      (regrowNewEdge_mk_ne_some R _ _ _).symm (hold aE haE jy (.inr rfl)).2
  have hndty : ¬ D.graph.IsDanglingEdge ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jy⟩ :=
    Graph.not_isDanglingEdge_of_isLink_of_isLink D.connected_graph hly.symm hlx.symm hne_xy
      (hold aE haE jy (.inr rfl)).1 (regrowNewEdge_mk_ne_some R _ _ _).symm
      (hold aE haE jy (.inr rfl)).2 (hold aE haE jx (.inl rfl)).1
      (regrowNewEdge_mk_ne_some R _ _ _).symm (hold aE haE jx (.inl rfl)).2
  -- the other new edges end at a leaf above `u`
  have hdang : ∀ i, i ≠ jx → i ≠ jy →
      D.graph.IsDanglingEdge ⟨regrowNewEdge ∅ hwV, Quotient.mk _ i⟩ := fun i hix hiy ↦
    isDanglingEdge_regrowNewEdge_of_some_self R hgen (fun _ _ he _ _ ↦ absurd he
      (Set.notMem_empty _)) fun k hk ↦ hrt.mpr (by
        rcases hru.mp hk with h' | ⟨h', -⟩ | ⟨h', -⟩
        · exact h'
        · exact absurd h' hix
        · exact absurd h' hiy)
  -- the chain of `[t₁, jx]` is `{[t₁, jx], [t₁, jy]}`: its other ends have three edges
  have h3 : ∀ j, j = jx ∨ j = jy →
      D.graph.deleteDangling.degree ⟨⟨none, hvn⟩, Quotient.mk _ j⟩ ≠ 2 := by
    intro j hj
    have hinc : D.graph.Inc ⟨regrowNewEdge ∅ hwV, Quotient.mk _ j⟩
        ⟨⟨none, hvn⟩, Quotient.mk _ j⟩ := inc_regrowNewEdge_none R (R.rv.refl j)
    have hnj : ¬ D.graph.IsDanglingEdge ⟨regrowNewEdge ∅ hwV, Quotient.mk _ j⟩ := by
      rcases hj with rfl | rfl
      exacts [hndtx, hndty]
    have hab' : (⟨⟨some aE.val, (some_mem_edgeSet_regrow hwV).mpr aE.prop⟩, Quotient.mk _ j⟩ :
        Σ s : E((T.contract {t.val}).regrow w ∅), Quotient (D.edgeRel s)) ≠
          ⟨⟨some bE.val, (some_mem_edgeSet_regrow hwV).mpr bE.prop⟩, Quotient.mk _ j⟩ :=
      fun h' ↦ hab (Subtype.ext (Option.some.inj (congrArg (fun x : Σ s : E((T.contract
        {t.val}).regrow w ∅), Quotient (D.edgeRel s) ↦ x.1.val) h')))
    exact Graph.deleteDangling_degree_ne_two_of_three (regrowNewEdge_mk_ne_some R _ _ _)
      (regrowNewEdge_mk_ne_some R _ _ _) hab' hinc (hold aE haE j hj).1 (hold bE hbE j hj).1 hnj
      (hold aE haE j hj).2 (hold bE hbE j hj).2
  have hch : chain D.graph ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jx⟩ ⊆
      {⟨regrowNewEdge ∅ hwV, Quotient.mk _ jx⟩, ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jy⟩} := by
    refine chain_subset_of_forall_chainStep (fun e₁ f₁ hef he₁ ↦ ?_) (.inl rfl)
    obtain ⟨z, hz2, hez, hfz⟩ := hef
    have key : z = ⟨⟨some w, hun⟩, Quotient.mk _ jx⟩ := by
      rcases he₁ with rfl | rfl
      · rcases (hez.mono deleteDangling_le).eq_or_eq_of_isLink hlx with rfl | rfl
        · exact absurd hz2 (h3 jx (.inl rfl))
        · rfl
      · rcases (hez.mono deleteDangling_le).eq_or_eq_of_isLink hly with rfl | rfl
        · rfl
        · exact absurd hz2 (h3 jy (.inr rfl))
    subst key
    exact hAu f₁ (hfz.mono deleteDangling_le)
  have hincx : D.graph.Inc ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jx⟩
      ⟨⟨some w, hun⟩, Quotient.mk _ jx⟩ := hlx.inc_right
  have hincy : D.graph.Inc ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jy⟩
      ⟨⟨some w, hun⟩, Quotient.mk _ jx⟩ := hly.inc_left
  have hyx : (⟨regrowNewEdge ∅ hwV, Quotient.mk _ jy⟩ :
      Σ s : E((T.contract {t.val}).regrow w ∅), Quotient (D.edgeRel s)) ∈
        chain D.graph ⟨regrowNewEdge ∅ hwV, Quotient.mk _ jx⟩ :=
    mem_chain_of_inc_of_forall hne_xy hincy hincx hndty hndtx fun f' hf' h1 h2 ↦
      ((hAu f' hf').elim (fun h' ↦ absurd h' h2) fun h' ↦ absurd h' h1)
  -- exactly one edge of `H` lies above `t₁`: the chain `{[t₁, jx], [t₁, jy]}`
  have hxE : (⟨regrowNewEdge ∅ hwV, Quotient.mk _ jx⟩ :
      Σ s : E((T.contract {t.val}).regrow w ∅), Quotient (D.edgeRel s)) ∈
        E(D.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]; exact ⟨D.mem_edgeSet_graph' _, hndtx⟩
  have hyE : (⟨regrowNewEdge ∅ hwV, Quotient.mk _ jy⟩ :
      Σ s : E((T.contract {t.val}).regrow w ∅), Quotient (D.edgeRel s)) ∈
        E(D.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]; exact ⟨D.mem_edgeSet_graph' _, hndty⟩
  have hgen' : D.graph.genus = g := hgen.trans (φ.toGraphIso.genus_eq.trans (hg.trans hM.2.2))
  have hg2 : 2 ≤ D.graph.genus := by
    rw [hgen', ← hM.2.2]
    exact hM.two_le_genus
  have h1 : ∃! H : E(combinatorialType D.graph), H.val ⊆ D.edgesAbove (regrowNewEdge ∅ hwV) := by
    refine ⟨⟨_, chain_mem_edgeSet_combinatorialType D.connected_graph hg2 hxE⟩,
      fun x hx ↦ ?_, fun H hHs ↦ ?_⟩
    · rcases hch hx with rfl | rfl <;> rfl
    · obtain ⟨e₀, he₀, hHe⟩ := exists_eq_chain_of_mem_edgeSet H.prop
      apply Subtype.ext
      change H.val = chain _ _
      have he₀H : e₀ ∈ H.val := hHe ▸ mem_chain_self he₀
      obtain ⟨s₀, b₀⟩ := e₀
      have hs₀ : s₀ = regrowNewEdge ∅ hwV := hHs he₀H
      subst hs₀
      obtain ⟨i, rfl⟩ := Quotient.exists_rep b₀
      have hnd' : ¬ D.graph.IsDanglingEdge ⟨regrowNewEdge ∅ hwV, Quotient.mk _ i⟩ :=
        not_isDanglingEdge_of_mem he₀
      by_cases hix : i = jx
      · subst hix
        exact hHe
      · by_cases hiy : i = jy
        · subst hiy
          rw [hHe, chain_eq_of_mem hyx]
        · exact absurd (hdang i hix hiy) hnd'
  have hcard := card_edgeSet_combinatorialType_regrowDatum_add_one R hgen h1
  -- change-minimality: `r = 2` at the cell `{jx, jy}` above the leaf `u`
  have hCu : {j | R.ru jx j} = {jx, jy} := Set.ext fun k ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [hru]
    constructor
    · rintro (rfl | ⟨-, rfl⟩ | ⟨h', -⟩)
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd h' hxy
    · rintro (rfl | rfl)
      · exact .inl rfl
      · exact .inr (.inl ⟨rfl, rfl⟩)
  have hrtinj : Function.Injective (Quotient.mk (D.edgeRel (regrowNewEdge ∅ hwV))) :=
    fun a b h' ↦ hrt.mp (Quotient.exact h')
  have hrAu :
      D.toDTMorphism.r ⟨⟨⟨some w, hun⟩, Quotient.mk _ jx⟩, D.mem_vertexSet_graph _⟩ = 2 := by
    rw [toDTMorphism_r_mk, W2.finsum_inc_regrow_empty_some (hw := hwV), degree_regrow_some_self hwV,
      Set.empty_inter, Set.ncard_empty]
    have hC : {j | D.vertexRel ⟨some w, hun⟩ jx j} = {j | R.ru jx j} := by
      ext j
      change regrowVertexRel M₁ w ∅ R.ru R.rv _ jx j ↔ R.ru jx j
      rw [regrowVertexRel_self]
    rw [hC, Set.ncard_image_of_injective _ hrtinj, hCu, Set.ncard_pair hxy]
    norm_num
  have hcm : D.toDTMorphism.IsChangeMinimal := by
    refine isChangeMinimal_regrowDatum_of_le R hcm₁ hgen (cu := 2) (cv := 0)
      (by rw [hchw₁]; norm_num) ?_ ?_ ?_ ?_
    · rw [degree_regrow_some_self hwV, Set.empty_inter, Set.ncard_empty]
      norm_num
    · rw [degree_regrow_none hwV, Set.sdiff_empty, ← incidenceCount_def,
        ← degree_eq_incidenceCount, hw]
      norm_num
    · exact hrAu.symm.le.trans
        (D.toDTMorphism.r_le_change ⟨⟨⟨some w, hun⟩, Quotient.mk _ jx⟩, D.mem_vertexSet_graph _⟩)
    · exact finsum_nonneg fun A ↦ finsum_nonneg fun _ ↦ D.toDTMorphism.r_nonneg A
  -- dangling-no-glue
  have hdng : D.toDTMorphism.DanglingNoGlue := by
    refine danglingNoGlue_regrowDatum_of_two_le R hdng₁ hgen (fun i h2 ↦ ?_) (fun i h2 ↦ ?_)
      (fun i h2 ↦ ?_)
    · have hi : R.ru i jy := by
        by_contra hiy
        have : {j | R.ru i j} = {i} := Set.ext fun k ↦ by
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          rw [hru]
          constructor
          · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · rfl
            · exact absurd (hru.mpr (.inr (.inl ⟨rfl, rfl⟩))) hiy
            · exact absurd (R.ru.refl _) hiy
          · rintro rfl; exact .inl rfl
        rw [this, Set.ncard_singleton] at h2
        omega
      exact not_isDanglingVertex_of_inc hyE (inc_regrowNewEdge_some_self R hi)
    · by_cases hi : i ∈ C
      · by_cases hiB : i ∈ B₂
        · exact not_isDanglingVertex_regrow_none R hgen ((hrvA hi).mpr
            ⟨hjy, iff_of_true hiB hjyB⟩) haE (Set.notMem_empty _) (hnd aE haE).2
        · exact not_isDanglingVertex_regrow_none R hgen ((hrvA hi).mpr
            ⟨hjx, iff_of_false hiB hjxB⟩) haE (Set.notMem_empty _) (hnd aE haE).1
      · have hs : {j | R.rv i j} = {j | M₁.vertexRel ⟨w, hwV⟩ i j} :=
          Set.ext fun _ ↦ hrvO hi
        rw [hs] at h2
        obtain ⟨e, he, -, j, hij, hnd'⟩ :=
          W3.exists_not_isDanglingEdge_of_two_le hdng₁ aE i (hrout i hi) h2
        exact not_isDanglingVertex_regrow_none R hgen ((hrvO hi).mpr hij) he
          (Set.notMem_empty _) hnd'
    · have : {j | R.rt i j} = {i} := Set.ext fun k ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        rw [hrt]
        exact eq_comm
      rw [this, Set.ncard_singleton] at h2
      omega
  have hnr := DTMorphism.IsChangeMinimal.noReturn _ D.connected_graph hcm hdng
  have hHD : (Nat.card E(combinatorialType D.graph) : ℤ) = 3 * g - 3 := by
    rw [hcard, ← Nat.card_congr φ.typeEdgeEquiv, hH]
    exact hPM.2.2.2.2.2.2
  have hP := isPossiblyFullDim_regrowDatum hM h R hgen' hcm hdng hnr hHD
  obtain ⟨hN, hf⟩ := CompatibleMember.regrowAdd_spec L hM h hg hH φ R hP
  refine ⟨CompatibleMember.regrowAdd L hM h hg hH φ R hP,
    φ.trans (isoRegrowLimit (M₀ := M₁) (S := ∅) hwV), hN, hf,
    ⟨⟨some w, hun⟩, regrow_inc_none.mpr ⟨hwV, .inl rfl⟩, ?_⟩, ?_⟩
  · ext s
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hs _
    exact Set.notMem_empty _ ((side_regrowAdd_some L hM h hg hH φ hφe R hP s).mp hs).2
  · -- the attach partition: `A \ B₂` and `A ∩ B₂`, above `v`
    intro P hPic ε ε' s s' j j' hε hε'
    have hφA : φ.graphVertex A.val = ⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩ := by rw [hA₀, hφw]
    have hinc : ∀ (x : M₀.graph.ndEdges A.val) (s₁ : E(T.contract {t.val})) (j₁ : Fin d),
        φ.graphEdge x.val.val = ⟨s₁, Quotient.mk _ j₁⟩ →
        (T.contract {t.val}).Inc s₁.val w ∧ j₁ ∈ C := by
      intro x s₁ j₁ hx
      have hmem : φ.toGraphIso.edgeEquiv x.val ∈
          M₁.graph.ndEdges (φ.toGraphIso.vertexEquiv A).val :=
        (φ.ndEdges_vertexEquiv A) ▸ ⟨x.val, x.prop, rfl⟩
      have h1' := hmem.1
      rw [Iso.toGraphIso_edgeEquiv_apply, hx, Iso.toGraphIso_vertexEquiv_apply, hφA] at h1'
      have h2' := W3.mem_wClass_of_graph_inc h1'
      exact ⟨h2'.1, h2'.2 j₁ ((M₁.edgeRel s₁).refl j₁)⟩
    obtain ⟨hsw, hjC⟩ := hinc ε s j hε
    obtain ⟨hsw', hjC'⟩ := hinc ε' s' j' hε'
    rw [(regrowAdd_attach_eq_attach_iff L hM h hg hH φ R hP hφA hPic ε ε' hε hε' hsw hsw' hjC
      hjC').1 (Set.notMem_empty _) (Set.notMem_empty _), hrvA hjC]
    exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hjC', h'⟩⟩

end Member

namespace T3

set_option maxHeartbeats 800000 in
-- The final case analysis checks 8 relabellings × 5 shapes × 5 candidate shapes (200 goals, each
-- a `decide` on the attachments or an equality of two explicit pictures) in one proof.
/-- Var26, §5.4, Configuration A, pinning the picture of a member: if every picture of `N` at `A`
attaches the `e i` with the partition of `DV19.GluingDatum.V2.T3.picture e ℓ λ(h₁) σ` (`hFp`),
and, for a split, attaches `e₂` and the split edge at ends of the path (`hFe`), then that is a
picture of `N`. Proof: the C row `DV19.GluingDatum.V2.T3.exists_listed_of_hasPictureVia` applies
to a relabelling `e ∘ π` with the paper's ordering `k₂ ≤ k₃ ≤ k₄ ≤ k₅` (one of eight `π`, keeping
the pairs `{e₃, e₄}`, `{e₂, e₅}` or exchanging them), and gives a picture of `N` that is a listed
picture for `e ∘ π`, read in one direction; among these, the attach facts leave only `picture e ℓ
λ(h₁) σ` (or its reverse). -/
theorem hasPictureVia_of_attach (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {t₂ t₃ : E(T.contract {t.val})}
    (he₂ : (e 1).val.val.1 = t₂ ∧ (e 2).val.val.1 = t₂)
    (he₃ : (e 0).val.val.1 = t₃ ∧ (e 3).val.val.1 = t₃) (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (ℓ : Fin 4 → Fin m)
    (hℓ : ∀ i, ∃ hh : E(combinatorialType M.graph), h.edgeOver (e i).val.val ∈ hh.val ∧
      L.source hh = ℓ i)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f)
    (σ : Shape) (hσ : σ ∈ listed fun i ↦ M₀.edgeIndex (e i).val)
    (hFp : ∀ P : LocalPicture M₀ A m, N.HasPictureVia f A P → ∀ i j,
      (P.attach (e i) = P.attach (e j) ↔
        (picture e ℓ (L.source h₁) σ).attach (e i) = (picture e ℓ (L.source h₁) σ).attach (e j)))
    (hFe : ∀ P : LocalPicture M₀ A m, N.HasPictureVia f A P → ∀ i,
      (σ = .split3 ∧ (i = 0 ∨ i = 2)) ∨ (σ = .split4 ∧ (i = 0 ∨ i = 1)) →
      (P.attach (e i)).val = 0 ∨ (P.attach (e i)).val = P.length) :
    N.HasPictureVia f A (picture e ℓ (L.source h₁) σ) := by
  classical
  obtain ⟨P, hP⟩ := CompatibleMember.exists_hasPictureVia hM hg A (fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega) N hN f
  have hsz := sizes huv hM h hg hH hw hA e he₂ he₃
  -- the C row for a relabelling `e ∘ π` with the paper's ordering
  have key : ∀ (π : Equiv.Perm (Fin 4)) (t₂' t₃' : E(T.contract {t.val})),
      (e (π 1)).val.val.1 = t₂' ∧ (e (π 2)).val.val.1 = t₂' →
      (e (π 0)).val.val.1 = t₃' ∧ (e (π 3)).val.val.1 = t₃' →
      Monotone (fun i ↦ M₀.edgeIndex (e (π i)).val) →
      ∃ σ' : Shape, N.HasPictureVia f A (picture (π.trans e) (ℓ ∘ π) (L.source h₁) σ') ∧
        N.HasPictureVia f A (picture (π.trans e) (ℓ ∘ π) (L.source h₁) σ').reverse := by
    intro π t₂' t₃' h2 h3 hmono
    obtain ⟨σ', -, -, -, -, hPσ⟩ := exists_listed_of_hasPictureVia L huv hM h hg hH hw hA
      (π.trans e) hmono h2 h3 h₁ hh₁ (ℓ ∘ π) (fun i ↦ hℓ (π i)) N hN f hf hP
    refine ⟨σ', ?_⟩
    rcases hPσ with h' | h'
    · exact ⟨h' ▸ hP, h' ▸ hP.reverse⟩
    · refine ⟨h' ▸ hP.reverse, ?_⟩
      rw [← h', LocalPicture.reverse_reverse]
      exact hP
  have mono : ∀ (a b c d' : Fin 4), M₀.edgeIndex (e a).val ≤ M₀.edgeIndex (e b).val →
      M₀.edgeIndex (e b).val ≤ M₀.edgeIndex (e c).val →
      M₀.edgeIndex (e c).val ≤ M₀.edgeIndex (e d').val →
      ∀ π : Equiv.Perm (Fin 4), π 0 = a → π 1 = b → π 2 = c → π 3 = d' →
      Monotone (fun i ↦ M₀.edgeIndex (e (π i)).val) := by
    intro a b c d' hab hbc hcd π h0 h1 h2 h3 x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [Fin.le_def] <;> omega
  obtain ⟨π, hπ, σ', hX, hXr⟩ : ∃ π : Equiv.Perm (Fin 4), (π = Equiv.refl _ ∨
      π = Equiv.swap 1 2 ∨ π = Equiv.swap 0 3 ∨ π = (Equiv.swap 0 3).trans (Equiv.swap 1 2) ∨
      π = ((Equiv.swap 0 1).trans (Equiv.swap 2 3)) ∨
      π = (Equiv.swap 1 2).trans ((Equiv.swap 0 1).trans (Equiv.swap 2 3)) ∨
      π = (Equiv.swap 0 3).trans ((Equiv.swap 0 1).trans (Equiv.swap 2 3)) ∨
      π = ((Equiv.swap 0 3).trans (Equiv.swap 1 2)).trans
        ((Equiv.swap 0 1).trans (Equiv.swap 2 3))) ∧
      ∃ σ' : Shape, N.HasPictureVia f A (picture (π.trans e) (ℓ ∘ π) (L.source h₁) σ') ∧
        N.HasPictureVia f A (picture (π.trans e) (ℓ ∘ π) (L.source h₁) σ').reverse := by
    have h2 : ∀ i, (i = 1 ∨ i = 2) → (e i).val.val.1 = t₂ := fun i hi ↦ by
      rcases hi with rfl | rfl
      exacts [he₂.1, he₂.2]
    have h3 : ∀ i, (i = 0 ∨ i = 3) → (e i).val.val.1 = t₃ := fun i hi ↦ by
      rcases hi with rfl | rfl
      exacts [he₃.1, he₃.2]
    have hs1 := hsz.1
    have hs2 := hsz.2
    rcases le_total (M₀.edgeIndex (e 0).val) (M₀.edgeIndex (e 3).val) with h03 | h03 <;>
      rcases le_total (M₀.edgeIndex (e 1).val) (M₀.edgeIndex (e 2).val) with h12 | h12
    · rcases le_total (M₀.edgeIndex (e 0).val) (M₀.edgeIndex (e 1).val) with h | h
      · exact ⟨_, .inl rfl, key _ t₂ t₃ ⟨h2 1 (by decide), h2 2 (by decide)⟩
          ⟨h3 0 (by decide), h3 3 (by decide)⟩
          (mono 0 1 2 3 h h12 (by omega) _ (by decide) (by decide) (by decide) (by decide))⟩
      · exact ⟨_, .inr (.inr (.inr (.inr (.inl rfl)))), key _ t₃ t₂
          ⟨h3 0 (by decide), h3 3 (by decide)⟩ ⟨h2 1 (by decide), h2 2 (by decide)⟩
          (mono 1 0 3 2 h h03 (by omega) _ (by decide) (by decide) (by decide) (by decide))⟩
    · rcases le_total (M₀.edgeIndex (e 0).val) (M₀.edgeIndex (e 2).val) with h | h
      · exact ⟨_, .inr (.inl rfl), key _ t₂ t₃ ⟨h2 2 (by decide), h2 1 (by decide)⟩
          ⟨h3 0 (by decide), h3 3 (by decide)⟩
          (mono 0 2 1 3 h h12 (by omega) _ (by decide) (by decide) (by decide) (by decide))⟩
      · exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), key _ t₃ t₂
          ⟨h3 0 (by decide), h3 3 (by decide)⟩ ⟨h2 2 (by decide), h2 1 (by decide)⟩
          (mono 2 0 3 1 h h03 (by omega) _ (by decide) (by decide) (by decide) (by decide))⟩
    · rcases le_total (M₀.edgeIndex (e 3).val) (M₀.edgeIndex (e 1).val) with h | h
      · exact ⟨_, .inr (.inr (.inl rfl)), key _ t₂ t₃ ⟨h2 1 (by decide), h2 2 (by decide)⟩
          ⟨h3 3 (by decide), h3 0 (by decide)⟩
          (mono 3 1 2 0 h h12 (by omega) _ (by decide) (by decide) (by decide) (by decide))⟩
      · exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inl rfl))))), key _ t₃ t₂
          ⟨h3 3 (by decide), h3 0 (by decide)⟩ ⟨h2 1 (by decide), h2 2 (by decide)⟩
          (mono 1 3 0 2 h h03 (by omega) _ (by decide) (by decide) (by decide) (by decide))⟩
    · rcases le_total (M₀.edgeIndex (e 3).val) (M₀.edgeIndex (e 2).val) with h | h
      · exact ⟨_, .inr (.inr (.inr (.inl rfl))), key _ t₂ t₃ ⟨h2 2 (by decide), h2 1 (by decide)⟩
          ⟨h3 3 (by decide), h3 0 (by decide)⟩
          (mono 3 2 1 0 h h12 (by omega) _ (by decide) (by decide) (by decide) (by decide))⟩
      · exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))), key _ t₃ t₂
          ⟨h3 3 (by decide), h3 0 (by decide)⟩ ⟨h2 2 (by decide), h2 1 (by decide)⟩
          (mono 2 3 0 1 h h03 (by omega) _ (by decide) (by decide) (by decide) (by decide))⟩
  have hF := hFp _ hX
  have hE := hFe _ hX
  clear key mono hFp hFe
  rcases hπ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases σ <;> cases σ' <;>
    try (exfalso
         simp only [picture, Equiv.symm_trans_apply, Equiv.symm_apply_apply] at hF hE
         revert hF hE
         decide +kernel)
  all_goals
    have hs1 := hsz.1
    have hs2 := hsz.2
    simp only [listed, Finset.mem_filter, Finset.mem_univ, true_and, Shape.Occurs] at hσ
    first
    | (refine (show picture (Equiv.trans _ e) (ℓ ∘ _) (L.source h₁) _ = picture e ℓ (L.source h₁) _
          from ?_) ▸ hX
       simp only [picture]
       congr 1
       all_goals first
         | (funext x
            obtain ⟨i, rfl⟩ := e.surjective x
            simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
            fin_cases i <;> decide +kernel)
         | (funext i
            fin_cases i <;> simp only [Equiv.trans_apply, Equiv.swap_apply_def] <;> simp <;> omega))
    | (refine (show (picture (Equiv.trans _ e) (ℓ ∘ _) (L.source h₁) _).reverse =
          picture e ℓ (L.source h₁) _ from ?_) ▸ hXr
       simp only [picture, LocalPicture.reverse]
       congr 1
       all_goals first
         | (funext x
            obtain ⟨i, rfl⟩ := e.surjective x
            simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
            fin_cases i <;> decide +kernel)
         | (funext i
            fin_cases i <;> simp only [Equiv.trans_apply, Equiv.swap_apply_def,
              Function.comp_apply] <;> simp <;> omega))

/-- Var26, §5.4, Configuration A (L1648–1661): the edges `t₂`, `t₃` of `T₀` below `e₃, e₄` and
`e₂, e₅` are distinct, as `DV19.GluingDatum.V2.T3.sizes` notes: three edges at `A` above one edge
of `T₀` would have `k₂ + k₃ + k₄ ≤ |A| = k₃ + k₄`
(`DV19.DTMorphism.sum_edgeIndex_le_vertexIndex`). -/
theorem ne_of_isLimit (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {t₂ t₃ : E(T.contract {t.val})} (he₂ : (e 1).val.val.1 = t₂ ∧ (e 2).val.val.1 = t₂)
    (he₃ : (e 0).val.val.1 = t₃ ∧ (e 3).val.val.1 = t₃) : t₂ ≠ t₃ := by
  classical
  intro h23
  have hsz := sizes huv hM h hg hH hw hA e he₂ he₃
  have hne {i j : Fin 4} (hij : i ≠ j) : (e i).val ≠ (e j).val := fun h' ↦
    hij (e.injective (Subtype.ext h'))
  have hs := M₀.toDTMorphism.sum_edgeIndex_le_vertexIndex (A := A) (t := t₂)
    (by rw [← he₂.1]; exact M₀.toDTMorphism.map_inc (e 1).prop.1)
    {(e 0).val, (e 1).val, (e 2).val} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [⟨(e 0).prop.1, he₃.1.trans h23.symm⟩, ⟨(e 1).prop.1, he₂.1⟩,
        ⟨(e 2).prop.1, he₂.2⟩])
  have h0 : (e 0).val ∉ ({(e 1).val, (e 2).val} : Finset E(M₀.graph)) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (by decide), hne (by decide)⟩
  rw [Finset.sum_insert h0, Finset.sum_pair (hne (by decide))] at hs
  have := M₀.edgeIndex_pos (e 0).val
  change M₀.edgeIndex (e 0).val + (M₀.edgeIndex (e 1).val + M₀.edgeIndex (e 2).val) ≤
    M₀.vertexIndex A at hs
  omega

/-- Var26, §5.4, Configuration A (L1663–1864), E row, built in a copy `M₁ ≅ M₀` (through `φ`
fixing the tree and the vertices `[w₀, i]`) in which `E₀ ⊆ E_b` for the edge `e b` (`b = 1` for
`pair23`, `split3`; `b = 2` for `pair24`, `split4`; `hsub`). The member: on Base I
`DV19.GluingDatum.V2.exists_pair_member` with `B₂ = E₃` (then `E₀ = E_b` and `E_c = E₃`, so `e₀`,
`e_b` attach together and `e_c`, `e₃` together); on Base II
`DV19.GluingDatum.V2.exists_slot_member` with `Su = E_c`, `Sv = E₀` (`split3`, `split4`; `c ≠ b`
the other edge above `t₂`), or `Su = Sv = ∅` (`merge`). Its picture is pinned by
`DV19.GluingDatum.V2.T3.hasPictureVia_of_attach`. -/
theorem exists_member_of_copy (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {t₂ t₃ : E(T.contract {t.val})} (he₂ : (e 1).val.val.1 = t₂ ∧ (e 2).val.val.1 = t₂)
    (he₃ : (e 0).val.val.1 = t₃ ∧ (e 3).val.val.1 = t₃) (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (ℓ : Fin 4 → Fin m)
    (hℓ : ∀ i, ∃ hh : E(combinatorialType M.graph), h.edgeOver (e i).val.val ∈ hh.val ∧
      L.source hh = ℓ i)
    (σ : Shape) (hσ : σ ∈ listed fun i ↦ M₀.edgeIndex (e i).val)
    {M₁ : GluingDatum (T.contract {t.val}) d} (φ : M₀.Iso M₁)
    (hφe : ∀ s, φ.tree.edgeEquiv s = s) (hφv : ∀ y, φ.tree.vertexEquiv y = y)
    (hφw : ∀ i, φ.graphVertex ⟨contractVertex {t.val} u, Quotient.mk _ i⟩ =
      ⟨contractVertex {t.val} u, Quotient.mk _ i⟩)
    {i₀ : Fin d} (hA₀ : A.val = ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩)
    (hsub : ∀ b : Fin 4, ((σ = .pair23 ∨ σ = .split3) ∧ b = 1) ∨
        ((σ = .pair24 ∨ σ = .split4) ∧ b = 2) →
      ∀ k, φ.graphEdge (e 0).val.val = ⟨(e 0).val.val.1, Quotient.mk _ k⟩ →
        φ.graphEdge (e b).val.val = ⟨(e b).val.val.1, Quotient.mk _ k⟩) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧ ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = σ.sideAtU t₂ ∧
        N.HasPictureVia f A (picture e ℓ (L.source h₁) σ) := by
  classical
  -- the member, its side and the attach facts of the pin lemma suffice
  suffices key : ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧ (∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = σ.sideAtU t₂) ∧
      (∀ P : LocalPicture M₀ A m, N.HasPictureVia f A P → ∀ i j,
        (P.attach (e i) = P.attach (e j) ↔ (picture e ℓ (L.source h₁) σ).attach (e i) =
          (picture e ℓ (L.source h₁) σ).attach (e j))) ∧
      (∀ P : LocalPicture M₀ A m, N.HasPictureVia f A P → ∀ i,
        (σ = .split3 ∧ (i = 0 ∨ i = 2)) ∨ (σ = .split4 ∧ (i = 0 ∨ i = 1)) →
        (P.attach (e i)).val = 0 ∨ (P.attach (e i)).val = P.length) by
    obtain ⟨N, f, hN, hf, ⟨x, hx, hside⟩, hFp, hFe⟩ := key
    exact ⟨N, f, hN, hf, x, hx, hside, hasPictureVia_of_attach L huv hM h hg hH hw hA e he₂ he₃
      h₁ hh₁ ℓ hℓ N hN f hf σ hσ hFp hFe⟩
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  set C := W3.wClass M₁ hwV i₀ with hCdef
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have hsz := sizes huv hM h hg hH hw hA e he₂ he₃
  -- the edges `s i` of `T₀` below the `e i`
  set s : Fin 4 → E(T.contract {t.val}) := fun i ↦ (e i).val.val.1 with hsdef
  have hs2 : ∀ i : Fin 4, (i = 1 ∨ i = 2) → s i = t₂ := fun i hi ↦ by
    rcases hi with rfl | rfl
    exacts [he₂.1, he₂.2]
  have hs3 : ∀ i : Fin 4, (i = 0 ∨ i = 3) → s i = t₃ := fun i hi ↦ by
    rcases hi with rfl | rfl
    exacts [he₃.1, he₃.2]
  -- the vertex `A` and its four edges in the copy
  set A₁ : V(M₁.graph) := φ.toGraphIso.vertexEquiv A with hA₁
  have hA₁v : A₁.val = ⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩ := by
    rw [hA₁, Iso.toGraphIso_vertexEquiv_apply, hA₀, hφw]
  have hnd₁ : M₁.graph.ndEdges A₁.val = φ.toGraphIso.edgeEquiv '' M₀.graph.ndEdges A.val :=
    φ.ndEdges_vertexEquiv A
  have hjex : ∀ i, ∃ j, φ.graphEdge (e i).val.val = ⟨s i, Quotient.mk _ j⟩ := by
    intro i
    obtain ⟨j, hj⟩ := Quotient.exists_rep (e i).val.val.2
    have he' : (e i).val.val = ⟨(e i).val.val.1, Quotient.mk _ j⟩ := by rw [hj]
    exact ⟨φ.edgePerm _ j, (congrArg φ.graphEdge he').trans (φ.graphEdge_mk_of_eq (hφe _) j)⟩
  choose jj hjj using hjex
  have hφei : ∀ i, (φ.toGraphIso.edgeEquiv (e i).val).val = ⟨s i, Quotient.mk _ (jj i)⟩ :=
    fun i ↦ (Iso.toGraphIso_edgeEquiv_apply φ _).trans (hjj i)
  have hmemA₁ : ∀ i, φ.toGraphIso.edgeEquiv (e i).val ∈ M₁.graph.ndEdges A₁.val := fun i ↦
    hnd₁ ▸ ⟨(e i).val, (e i).prop, rfl⟩
  have hndj : ∀ i, ¬ M₁.graph.IsDanglingEdge ⟨s i, Quotient.mk _ (jj i)⟩ := fun i ↦ by
    have := (hmemA₁ i).2
    rwa [hφei] at this
  have hincA : ∀ i, M₁.graph.Inc ⟨s i, Quotient.mk _ (jj i)⟩ ⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩ :=
    fun i ↦ by
      have := (hmemA₁ i).1
      rwa [hφei, hA₁v] at this
  have hsw : ∀ i, (T.contract {t.val}).Inc (s i).val w := fun i ↦
    (W3.mem_wClass_of_graph_inc (hincA i)).1
  have hjC : ∀ i k, M₁.edgeRel (s i) (jj i) k → k ∈ C := fun i ↦
    (W3.mem_wClass_of_graph_inc (hincA i)).2
  have hjjC : ∀ i, jj i ∈ C := fun i ↦ hjC i _ ((M₁.edgeRel _).refl _)
  have hgE : ∀ i k, φ.graphEdge (e i).val.val = ⟨s i, Quotient.mk _ k⟩ ↔
      M₁.edgeRel (s i) (jj i) k := fun i k ↦ by
    rw [hjj i]
    exact ⟨fun h' ↦ Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2),
      fun h' ↦ congrArg (Sigma.mk _) (Quotient.sound h')⟩
  have hkk : ∀ i, {k | M₁.edgeRel (s i) (jj i) k}.ncard = M₀.edgeIndex (e i).val := fun i ↦ by
    rw [← φ.edgeIndex_toGraphIso, show φ.toGraphIso.edgeEquiv (e i).val =
      ⟨⟨s i, Quotient.mk _ (jj i)⟩, M₁.mem_edgeSet_graph' _⟩ from Subtype.ext (hφei i),
      edgeIndex_mk]
  have hCa : C.ncard = M₀.vertexIndex A := by
    rw [← φ.vertexIndex_toGraphIso, show φ.toGraphIso.vertexEquiv A =
      ⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, M₁.mem_vertexSet_graph _⟩ from Subtype.ext hA₁v,
      vertexIndex_mk]
    rfl
  -- different edges above one edge of `T₀` have disjoint classes
  have hEdisj : ∀ a b : Fin 4, a ≠ b → s a = s b → ∀ k, M₁.edgeRel (s a) (jj a) k →
      ¬ M₁.edgeRel (s b) (jj b) k := by
    intro a b hab hs k ha hb
    have hsig : ∀ x y : E(T.contract {t.val}), x = y →
        (⟨x, Quotient.mk _ k⟩ : Σ x : E(T.contract {t.val}), Quotient (M₁.edgeRel x)) =
          ⟨y, Quotient.mk _ k⟩ := by
      rintro x _ rfl
      rfl
    have h' : φ.toGraphIso.edgeEquiv (e a).val = φ.toGraphIso.edgeEquiv (e b).val :=
      Subtype.ext ((Iso.toGraphIso_edgeEquiv_apply φ _).trans (((hgE a k).mpr ha).trans
        ((hsig _ _ hs).trans (((hgE b k).mpr hb).symm.trans
          (Iso.toGraphIso_edgeEquiv_apply φ _).symm))))
    exact hab (e.injective (Subtype.ext (φ.toGraphIso.edgeEquiv.injective h')))
  -- the classes `E_i`, read with `t₂` and `t₃`; `E₁ ⊔ E₂ = A = E₀ ⊔ E₃`
  have hE : ∀ i k, (i = 1 ∨ i = 2) → (M₁.edgeRel (s i) (jj i) k ↔ M₁.edgeRel t₂ (jj i) k) :=
    fun i k hi ↦ by rw [hs2 i hi]
  have hE' : ∀ i k, (i = 0 ∨ i = 3) → (M₁.edgeRel (s i) (jj i) k ↔ M₁.edgeRel t₃ (jj i) k) :=
    fun i k hi ↦ by rw [hs3 i hi]
  have hd12 : ∀ k, M₁.edgeRel t₂ (jj 1) k → ¬ M₁.edgeRel t₂ (jj 2) k := fun k h1 h2 ↦
    hEdisj 1 2 (by decide) ((hs2 1 (.inl rfl)).trans (hs2 2 (.inr rfl)).symm) k
      ((hE 1 k (.inl rfl)).mpr h1) ((hE 2 k (.inr rfl)).mpr h2)
  have hd03 : ∀ k, M₁.edgeRel t₃ (jj 0) k → ¬ M₁.edgeRel t₃ (jj 3) k := fun k h1 h2 ↦
    hEdisj 0 3 (by decide) ((hs3 0 (.inl rfl)).trans (hs3 3 (.inr rfl)).symm) k
      ((hE' 0 k (.inl rfl)).mpr h1) ((hE' 3 k (.inr rfl)).mpr h2)
  have hcov : ∀ (a b : Fin 4) (x : E(T.contract {t.val})), s a = x → s b = x → a ≠ b →
      M₀.edgeIndex (e a).val + M₀.edgeIndex (e b).val = M₀.vertexIndex A →
      ∀ k ∈ C, M₁.edgeRel x (jj a) k ∨ M₁.edgeRel x (jj b) k := by
    intro a b x hax hbx hab hk k hkC
    have hsub' : {k | M₁.edgeRel (s a) (jj a) k} ∪ {k | M₁.edgeRel (s b) (jj b) k} ⊆ C :=
      Set.union_subset (fun k hk ↦ hjC a k hk) (fun k hk ↦ hjC b k hk)
    have heq := Set.eq_of_subset_of_ncard_le hsub' (by
      rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun k h1 h2 ↦
        hEdisj a b hab (hax.trans hbx.symm) k h1 h2), hkk, hkk, hCa]
      omega) (Set.toFinite _)
    rw [← heq] at hkC
    rcases hkC with h' | h'
    · left; rw [← hax]; exact h'
    · right; rw [← hbx]; exact h'
  have hcov12 : ∀ k ∈ C, M₁.edgeRel t₂ (jj 1) k ∨ M₁.edgeRel t₂ (jj 2) k :=
    hcov 1 2 t₂ (hs2 1 (.inl rfl)) (hs2 2 (.inr rfl)) (by decide) hsz.1
  have hcov03 : ∀ k ∈ C, M₁.edgeRel t₃ (jj 0) k ∨ M₁.edgeRel t₃ (jj 3) k :=
    hcov 0 3 t₃ (hs3 0 (.inl rfl)) (hs3 3 (.inr rfl)) (by decide) hsz.2
  have ht₃₂ : t₃ ≠ t₂ := fun h' ↦ by
    rcases hcov12 (jj 0) (hjjC 0) with h1 | h1
    · exact hEdisj 1 0 (by decide) ((hs2 1 (.inl rfl)).trans (h'.symm.trans
        (hs3 0 (.inl rfl)).symm)) (jj 0) ((hE 1 _ (.inl rfl)).mpr h1) ((M₁.edgeRel _).refl _)
    · exact hEdisj 2 0 (by decide) ((hs2 2 (.inr rfl)).trans (h'.symm.trans
        (hs3 0 (.inl rfl)).symm)) (jj 0) ((hE 2 _ (.inr rfl)).mpr h1) ((M₁.edgeRel _).refl _)
  have ht₂w : (T.contract {t.val}).Inc t₂.val w := hs2 1 (.inl rfl) ▸ hsw 1
  have ht₃w : (T.contract {t.val}).Inc t₃.val w := hs3 0 (.inl rfl) ▸ hsw 0
  have hI := W2.inc_iff_of_degree_two hw ht₂w ht₃w ht₃₂.symm
  have hjj2 : ∀ i, (i = 1 ∨ i = 2) → φ.graphEdge (e i).val.val = ⟨t₂, Quotient.mk _ (jj i)⟩ :=
    fun i hi ↦ by
      have := hjj i
      rw [hs2 i hi] at this
      exact this
  have hjj3 : ∀ i, (i = 0 ∨ i = 3) → φ.graphEdge (e i).val.val = ⟨t₃, Quotient.mk _ (jj i)⟩ :=
    fun i hi ↦ by
      have := hjj i
      rw [hs3 i hi] at this
      exact this
  have hndj2 : ∀ i, (i = 1 ∨ i = 2) → ¬ M₁.graph.IsDanglingEdge ⟨t₂, Quotient.mk _ (jj i)⟩ :=
    fun i hi ↦ by
      have := hndj i
      rw [hs2 i hi] at this
      exact this
  have hndj3 : ∀ i, (i = 0 ∨ i = 3) → ¬ M₁.graph.IsDanglingEdge ⟨t₃, Quotient.mk _ (jj i)⟩ :=
    fun i hi ↦ by
      have := hndj i
      rw [hs3 i hi] at this
      exact this
  have hk2 : ∀ i, (i = 1 ∨ i = 2) →
      {k | M₁.edgeRel t₂ (jj i) k}.ncard = M₀.edgeIndex (e i).val := fun i hi ↦ by
    rw [← hkk i, hs2 i hi]
  have hk3 : ∀ i, (i = 0 ∨ i = 3) →
      {k | M₁.edgeRel t₃ (jj i) k}.ncard = M₀.edgeIndex (e i).val := fun i hi ↦ by
    rw [← hkk i, hs3 i hi]
  -- `E₀ ⊆ E_b` in the copy
  have hsub₁ : ∀ b : Fin 4, ((σ = .pair23 ∨ σ = .split3) ∧ b = 1) ∨
      ((σ = .pair24 ∨ σ = .split4) ∧ b = 2) →
      ∀ k, M₁.edgeRel t₃ (jj 0) k → M₁.edgeRel t₂ (jj b) k := by
    intro b hb k hk
    have hb12 : b = 1 ∨ b = 2 := by
      rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [.inl rfl, .inr rfl]
    exact (hE b k hb12).mp ((hgE b k).mp (hsub b hb k ((hgE 0 k).mpr ((hE' 0 k (.inl rfl)).mpr
      hk))))
  -- Base I: `E₀ = E_b` and `E_c = E₃`; the member of `B₂ = E₃` with `jx = jj 0`, `jy = jj 3`
  have hbase1 : ∀ b c : Fin 4, (b = 1 ∧ c = 2) ∨ (b = 2 ∧ c = 1) →
      (∀ k, M₁.edgeRel t₃ (jj 0) k → M₁.edgeRel t₂ (jj b) k) →
      M₀.edgeIndex (e 0).val = M₀.edgeIndex (e b).val →
      ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
        CompatibleVia L N.labelling f ∧
        (∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧ N.side f x ∩ W4.edgesAt t u = ∅) ∧
        ∀ P : LocalPicture M₀ A m, N.HasPictureVia f A P → ∀ i j,
          (P.attach (e i) = P.attach (e j) ↔ ((i = c ∨ i = 3) ↔ (j = c ∨ j = 3))) := by
    intro b c hbc hsb hkb
    have hb12 : b = 1 ∨ b = 2 := by
      rcases hbc with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [.inl rfl, .inr rfl]
    have hc12 : c = 1 ∨ c = 2 := by
      rcases hbc with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [.inr rfl, .inl rfl]
    have hcovbc : ∀ k ∈ C, M₁.edgeRel t₂ (jj b) k ∨ M₁.edgeRel t₂ (jj c) k := by
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcov12
      · exact fun k hk ↦ (hcov12 k hk).symm
    have hdbc : ∀ k, M₁.edgeRel t₂ (jj b) k → ¬ M₁.edgeRel t₂ (jj c) k := by
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hd12
      · exact fun k h1 h2 ↦ hd12 k h2 h1
    have hE0b : ∀ k, M₁.edgeRel t₂ (jj b) k → M₁.edgeRel t₃ (jj 0) k := by
      have heq := Set.eq_of_subset_of_ncard_le (s := {k | M₁.edgeRel t₃ (jj 0) k})
        (t := {k | M₁.edgeRel t₂ (jj b) k}) (fun k hk ↦ hsb k hk)
        (by rw [hk3 0 (.inl rfl), hk2 b hb12, hkb]) (Set.toFinite _)
      intro k hk
      have : k ∈ {k | M₁.edgeRel t₂ (jj b) k} := hk
      rw [← heq] at this
      exact this
    have hEc3 : ∀ k, M₁.edgeRel t₂ (jj c) k → M₁.edgeRel t₃ (jj 3) k := fun k hk ↦ by
      rcases hcov03 k (hjC c k ((hE c k hc12).mpr hk)) with h' | h'
      · exact absurd hk (hdbc k (hsb k h'))
      · exact h'
    have hE3c : ∀ k, M₁.edgeRel t₃ (jj 3) k → M₁.edgeRel t₂ (jj c) k := fun k hk ↦ by
      rcases hcovbc k (hjC 3 k ((hE' 3 k (.inr rfl)).mpr hk)) with h' | h'
      · exact absurd hk (hd03 k (hE0b k h'))
      · exact h'
    set B₂ : Set (Fin d) := {k | M₁.edgeRel t₃ (jj 3) k} with hB₂
    have hB : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w → ∀ i ∈ C,
        ∀ j, M₁.edgeRel x i j → (i ∈ B₂ ↔ j ∈ B₂) := by
      intro x hx i _ j hij
      rcases (hI x).mp hx with rfl | rfl
      · exact ⟨fun hi' ↦ hEc3 _ ((M₁.edgeRel _).trans (hE3c _ hi') hij),
          fun hj' ↦ hEc3 _ ((M₁.edgeRel _).trans (hE3c _ hj') ((M₁.edgeRel _).symm hij))⟩
      · exact ⟨fun hi' ↦ (M₁.edgeRel _).trans hi' hij,
          fun hj' ↦ (M₁.edgeRel _).trans hj' ((M₁.edgeRel _).symm hij)⟩
    have hnd : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w →
        ¬ M₁.graph.IsDanglingEdge ⟨x, Quotient.mk _ (jj 0)⟩ ∧
          ¬ M₁.graph.IsDanglingEdge ⟨x, Quotient.mk _ (jj 3)⟩ := by
      intro x hx
      rcases (hI x).mp hx with rfl | rfl
      · rw [show (⟨x, Quotient.mk _ (jj 0)⟩ : Σ y : E(T.contract {t.val}),
            Quotient (M₁.edgeRel y)) = ⟨x, Quotient.mk _ (jj b)⟩ from congrArg (Sigma.mk _)
            (Quotient.sound ((M₁.edgeRel _).symm (hsb _ ((M₁.edgeRel _).refl _)))),
          show (⟨x, Quotient.mk _ (jj 3)⟩ : Σ y : E(T.contract {t.val}),
            Quotient (M₁.edgeRel y)) = ⟨x, Quotient.mk _ (jj c)⟩ from congrArg (Sigma.mk _)
            (Quotient.sound ((M₁.edgeRel _).symm (hE3c _ ((M₁.edgeRel _).refl _))))]
        exact ⟨hndj2 b hb12, hndj2 c hc12⟩
      · exact ⟨hndj3 0 (.inl rfl), hndj3 3 (.inr rfl)⟩
    obtain ⟨N, f, hN, hf, hx, hatt⟩ := exists_pair_member L huv hM h hg hH hw hA φ hφe hφv hφw
      hA₀ ht₂w ht₃w ht₃₂.symm (hjjC 0) (hjjC 3) (B₂ := B₂) (hd03 _ ((M₁.edgeRel _).refl _))
      ((M₁.edgeRel _).refl _) hB hnd
    refine ⟨N, f, hN, hf, hx, fun P hP i j ↦ ?_⟩
    rw [hatt P hP (e i) (e j) (s i) (s j) (jj i) (jj j) (hjj i) (hjj j)]
    have hl : ∀ l : Fin 4, l = 0 ∨ l = b ∨ l = c ∨ l = 3 := by
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro l <;> fin_cases l <;> simp
    have hm : ∀ l, jj l ∈ B₂ ↔ (l = c ∨ l = 3) := by
      intro l
      rcases hl l with rfl | rfl | rfl | rfl
      · exact iff_of_false (hd03 _ ((M₁.edgeRel _).refl _))
          (by rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      · exact iff_of_false (fun h' ↦ hd03 _ (hE0b _ ((M₁.edgeRel _).refl _)) h')
          (by rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      · exact iff_of_true (hEc3 _ ((M₁.edgeRel _).refl _)) (.inl rfl)
      · exact iff_of_true ((M₁.edgeRel _).refl _) (.inr rfl)
    rw [hm i, hm j]
  -- Base II: the old edges, and the edges at `w₀` other than `t₂`
  have hne₃ : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w → x ≠ t₂ → x = t₃ :=
    fun x hx hx2 ↦ ((hI x).mp hx).resolve_left hx2
  have hnS : t₃.val ∉ ({t₂.val} : Set β) := fun h' ↦ ht₃₂ (Subtype.ext h')
  -- the pairwise facts of a Base II member give the attach facts
  have hpairs : ∀ {Su Sv : Set (Fin d)} (P : LocalPicture M₀ A m),
      (∀ (ε ε' : M₀.graph.ndEdges A.val) (s s' : E(T.contract {t.val})) (j j' : Fin d),
        φ.graphEdge ε.val.val = ⟨s, Quotient.mk _ j⟩ →
        φ.graphEdge ε'.val.val = ⟨s', Quotient.mk _ j'⟩ →
        (s = t₂ → s' = t₂ → (P.attach ε = P.attach ε' ↔ (j ∈ Su ↔ j' ∈ Su))) ∧
        (s ≠ t₂ → s' ≠ t₂ → (P.attach ε = P.attach ε' ↔ (j ∈ Sv ↔ j' ∈ Sv))) ∧
        (s = t₂ → s' ≠ t₂ → P.attach ε ≠ P.attach ε')) →
      (P.attach (e 1) = P.attach (e 2) ↔ (jj 1 ∈ Su ↔ jj 2 ∈ Su)) ∧
      (P.attach (e 0) = P.attach (e 3) ↔ (jj 0 ∈ Sv ↔ jj 3 ∈ Sv)) ∧
      ∀ i j, (i = 1 ∨ i = 2) → (j = 0 ∨ j = 3) → P.attach (e i) ≠ P.attach (e j) := by
    intro Su Sv P hP
    refine ⟨(hP _ _ _ _ _ _ (hjj2 1 (.inl rfl)) (hjj2 2 (.inr rfl))).1 rfl rfl,
      (hP _ _ _ _ _ _ (hjj3 0 (.inl rfl)) (hjj3 3 (.inr rfl))).2.1 ht₃₂ ht₃₂,
      fun i j hi hj ↦ (hP _ _ _ _ _ _ (hjj2 i hi) (hjj3 j hj)).2.2 rfl ht₃₂⟩
  -- Base II, the splits: `Su = E_c`, `Sv = E₀ ⊆ E_b`, `z₀ ∈ E_b \ E₀`
  have hbase2 : ∀ b c : Fin 4, (b = 1 ∧ c = 2) ∨ (b = 2 ∧ c = 1) →
      (∀ k, M₁.edgeRel t₃ (jj 0) k → M₁.edgeRel t₂ (jj b) k) →
      M₀.edgeIndex (e 0).val < M₀.edgeIndex (e b).val →
      ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
        CompatibleVia L N.labelling f ∧
        (∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧ N.side f x ∩ W4.edgesAt t u = {t₂}) ∧
        ∀ P : LocalPicture M₀ A m, N.HasPictureVia f A P →
          (∀ i j, P.attach (e i) = P.attach (e j) ↔ i = j) ∧
          ∀ i, (i = 0 ∨ i = c) → (P.attach (e i)).val = 0 ∨ (P.attach (e i)).val = P.length := by
    intro b c hbc hsb hkb
    have hb12 : b = 1 ∨ b = 2 := by
      rcases hbc with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [.inl rfl, .inr rfl]
    have hc12 : c = 1 ∨ c = 2 := by
      rcases hbc with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [.inr rfl, .inl rfl]
    have hdbc : ∀ k, M₁.edgeRel t₂ (jj b) k → ¬ M₁.edgeRel t₂ (jj c) k := by
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hd12
      · exact fun k h1 h2 ↦ hd12 k h2 h1
    set Su : Set (Fin d) := {k | M₁.edgeRel t₂ (jj c) k} with hSudef
    set Sv : Set (Fin d) := {k | M₁.edgeRel t₃ (jj 0) k} with hSvdef
    have hdisj : Disjoint Su Sv := Set.disjoint_left.mpr fun k h1 h2 ↦ hdbc k (hsb k h2) h1
    obtain ⟨z₀, hz₀b, hz₀v⟩ : ∃ z ∈ {k | M₁.edgeRel t₂ (jj b) k}, z ∉ Sv :=
      Set.exists_mem_notMem_of_ncard_lt_ncard (by rw [hk3 0 (.inl rfl), hk2 b hb12]; exact hkb)
    have hz₀C : z₀ ∈ C := hjC b z₀ ((hE b z₀ hb12).mpr hz₀b)
    have hz₀u : z₀ ∉ Su := hdbc z₀ hz₀b
    have hjcSu : jj c ∈ Su := (M₁.edgeRel _).refl _
    have hj0Sv : jj 0 ∈ Sv := (M₁.edgeRel _).refl _
    have hjbSu : jj b ∉ Su := hdbc _ ((M₁.edgeRel _).refl _)
    have hj0Su : jj 0 ∉ Su := Set.disjoint_right.mp hdisj hj0Sv
    have hjcSv : jj c ∉ Sv := Set.disjoint_left.mp hdisj hjcSu
    have hj3Sv : jj 3 ∉ Sv := fun h' ↦ hd03 _ h' ((M₁.edgeRel _).refl _)
    have hU : ∀ i ∈ C, ∀ j ∈ C, M₁.edgeRel t₂ i j → (i ∈ Su ↔ j ∈ Su) := fun i _ j _ hij ↦
      ⟨fun hi' ↦ (M₁.edgeRel _).trans hi' hij,
        fun hj' ↦ (M₁.edgeRel _).trans hj' ((M₁.edgeRel _).symm hij)⟩
    have hV : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w → x ≠ t₂ →
        ∀ i ∈ C, ∀ j ∈ C, M₁.edgeRel x i j → (i ∈ Sv ↔ j ∈ Sv) := by
      intro x hx hx2 i _ j _ hij
      obtain rfl := hne₃ x hx hx2
      exact ⟨fun hi' ↦ (M₁.edgeRel _).trans hi' hij,
        fun hj' ↦ (M₁.edgeRel _).trans hj' ((M₁.edgeRel _).symm hij)⟩
    have hc := slotConditions (M₁ := M₁) (hw := hwV) (aE := t₂) (i₀ := i₀) (Su := Su) (Sv := Sv)
      hdisj hz₀C hz₀u hz₀v hU hV ht₂w ht₃w ht₃₂.symm hw
    have hlu : ∀ k ∈ Su, W3.SlotLiveT M₁ hwV t₂ i₀ Su.boolIndicator Sv.boolIndicator
        (tLabel Su Sv) k := fun k hk ↦
      .inl ⟨jj c, hjjC c, Set.boolIndicator_eq_boolIndicator_iff.mpr (iff_of_true hk hjcSu),
        hndj2 c hc12, fun k' _ hkk' ↦ .inl ((Set.boolIndicator_eq_boolIndicator_iff.mp hkk').mp hk),
        fun k' _ hkk' ↦ .inl (tLabel_eq_iff.mpr
          ⟨Set.boolIndicator_eq_boolIndicator_iff.mp hkk', iff_of_false
            (Set.disjoint_left.mp hdisj hk)
            (Set.disjoint_left.mp hdisj ((Set.boolIndicator_eq_boolIndicator_iff.mp hkk').mp hk))⟩)⟩
    have hlv : ∀ k ∈ Sv, W3.SlotLiveT M₁ hwV t₂ i₀ Su.boolIndicator Sv.boolIndicator
        (tLabel Su Sv) k := fun k hk ↦
      .inr ⟨jj 0, hjjC 0, Set.boolIndicator_eq_boolIndicator_iff.mpr (iff_of_true hk hj0Sv), t₃,
        ht₃w, ht₃₂, hndj3 0 (.inl rfl), fun k' _ hkk' x hx hx2 ↦ by
          obtain rfl := hne₃ x hx hx2
          exact .inl ⟨rfl, (Set.boolIndicator_eq_boolIndicator_iff.mp hkk').mp hk⟩,
        fun k' _ hkk' ↦ .inl (tLabel_eq_iff.mpr
          ⟨iff_of_false (Set.disjoint_right.mp hdisj hk) (Set.disjoint_right.mp hdisj
            ((Set.boolIndicator_eq_boolIndicator_iff.mp hkk').mp hk)),
            Set.boolIndicator_eq_boolIndicator_iff.mp hkk'⟩)⟩
    obtain ⟨N, f, hN, hf, hx, hatt⟩ := exists_slot_member L huv hM h hg hH hw hA φ
      hφe hφv hφw hA₀ ht₂w ht₃w ht₃₂.symm hc hdisj hz₀C hz₀u hz₀v
      (by
        have hne : tLabel Su Sv (jj 0) ≠ tLabel Su Sv z₀ := fun h' ↦
          hz₀v ((tLabel_eq_iff.mp h').2.mp hj0Sv)
        have hsub' : ({tLabel Su Sv (jj 0), tLabel Su Sv z₀} : Set (Bool × Bool)) ⊆
            tLabel Su Sv '' (C \ Su) := by
          rintro _ (rfl | rfl)
          exacts [⟨_, ⟨hjjC 0, hj0Su⟩, rfl⟩, ⟨_, ⟨hz₀C, hz₀u⟩, rfl⟩]
        have h2 := Set.ncard_le_ncard hsub' (Set.toFinite _)
        rw [Set.ncard_pair hne] at h2
        have h1 : 1 ≤ (Quotient.mk (M₁.edgeRel t₂) '' (C \ Su)).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, z₀, ⟨hz₀C, hz₀u⟩, rfl⟩
        exact le_trans (by norm_num : 3 ≤ 2 + 1) (add_le_add h2 h1))
      (by
        have hne : tLabel Su Sv (jj c) ≠ tLabel Su Sv z₀ := fun h' ↦
          hz₀u ((tLabel_eq_iff.mp h').1.mp hjcSu)
        have hsub' : ({tLabel Su Sv (jj c), tLabel Su Sv z₀} : Set (Bool × Bool)) ⊆
            tLabel Su Sv '' (C \ Sv) := by
          rintro _ (rfl | rfl)
          exacts [⟨_, ⟨hjjC c, hjcSv⟩, rfl⟩, ⟨_, ⟨hz₀C, hz₀v⟩, rfl⟩]
        have h2 := Set.ncard_le_ncard hsub' (Set.toFinite _)
        rw [Set.ncard_pair hne] at h2
        have h1 : 1 ≤ (Quotient.mk (M₁.edgeRel t₃) '' (C \ Sv)).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, z₀, ⟨hz₀C, hz₀v⟩, rfl⟩
        exact le_trans (by norm_num : 3 ≤ 2 + 1) (add_le_add h2 h1))
      (fun i _ ↦ by
        by_cases hi : i ∈ Su
        · exact ⟨jj c, hjjC c, iff_of_true hi hjcSu, hndj2 c hc12⟩
        · exact ⟨jj b, hjjC b, iff_of_false hi hjbSu, hndj2 b hb12⟩)
      (fun i _ ↦ by
        by_cases hi : i ∈ Sv
        · exact ⟨jj 0, hjjC 0, iff_of_true hi hj0Sv, hndj3 0 (.inl rfl)⟩
        · exact ⟨jj 3, hjjC 3, iff_of_false hi hj3Sv, hndj3 3 (.inr rfl)⟩)
      hlu hlv
      (fun hgen' ↦ by
        set R := W3.slotRegrowSetoids Su.boolIndicator Sv.boolIndicator (tLabel Su Sv) ht₂w hc
          with hRdef
        have : ((T.contract {t.val}).regrow w {t₂.val}).Loopless :=
          (regrowDatum R).isTree.loopless
        have : Finite V((regrowDatum R).graph) := by
          have := (regrowDatum R).finite_vertexSet.to_subtype
          rw [vertexSet_graph]; infer_instance
        have : Finite E((regrowDatum R).graph) := by
          have := (regrowDatum R).finite_edgeSet.to_subtype
          rw [edgeSet_graph]; infer_instance
        have hru : ∀ k ∈ C, k ∉ Su → R.ru z₀ k := fun k hk hku ↦
          (W3.slot_ru_iff ht₂w hc hz₀C).mpr
            ⟨hk, Set.boolIndicator_eq_boolIndicator_iff.mpr (iff_of_false hz₀u hku)⟩
        have hrv : ∀ k ∈ C, k ∉ Sv → R.rv z₀ k := fun k hk hkv ↦
          (W3.slot_rv_iff ht₂w hc hz₀C).mpr
            ⟨hk, Set.boolIndicator_eq_boolIndicator_iff.mpr (iff_of_false hz₀v hkv)⟩
        have hnd : ∀ (y : E(T.contract {t.val})) (j : Fin d),
            ¬ M₁.graph.IsDanglingEdge ⟨y, Quotient.mk _ j⟩ →
            ¬ (regrowDatum R).graph.IsDanglingEdge
              ⟨⟨some y.val, (some_mem_edgeSet_regrow hwV).mpr y.prop⟩, Quotient.mk _ j⟩ :=
          fun y j hn h' ↦ hn ((isDanglingEdge_regrowDatum_some_iff R hgen' y.prop _ j).mp h')
        refine chain_subset_singleton_of_isLink (regrowDatum R).connected_graph
          ((regrowDatum R).isLink_mk (regrow_isLink_none_some_none hwV) z₀)
          (inc_regrow_some_some_self R ht₂w rfl (hru _ (hjjC b) hjbSu))
          (inc_regrowNewEdge_some_self R (hru _ (hjjC 0) hj0Su))
          (regrowNewEdge_mk_ne_some R _ _ _).symm (regrowNewEdge_mk_ne_some R _ _ _).symm ?_
          (hnd t₂ _ (hndj2 b hb12)) (W3.SlotLiveT.spec ht₂w hc hgen' (hjjC 0) (hlv _ hj0Sv)).1
          (inc_regrow_some_none R ht₃w hnS (hrv _ (hjjC 3) hj3Sv))
          (inc_regrowNewEdge_none R (hrv _ (hjjC c) hjcSv))
          (regrowNewEdge_mk_ne_some R _ _ _).symm (regrowNewEdge_mk_ne_some R _ _ _).symm ?_
          (hnd t₃ _ (hndj3 3 (.inr rfl)))
          (W3.SlotLiveT.spec ht₂w hc hgen' (hjjC c) (hlu _ hjcSu)).1
        · intro h'
          have h2 := Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
          change R.rt (jj 0) z₀ at h2
          obtain ⟨-, h3⟩ := (W3.slot_rt_iff ht₂w hc (hjjC 0)).mp h2
          exact hz₀v ((tLabel_eq_iff.mp h3).2.mp hj0Sv)
        · intro h'
          have h2 := Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
          change R.rt (jj c) z₀ at h2
          obtain ⟨-, h3⟩ := (W3.slot_rt_iff ht₂w hc (hjjC c)).mp h2
          exact hz₀u ((tLabel_eq_iff.mp h3).1.mp hjcSu))
    refine ⟨N, f, hN, hf, hx, fun P hP ↦ ⟨fun i j ↦ ?_, fun i hi ↦ ?_⟩⟩
    · obtain ⟨h12, h03, hx'⟩ := hpairs P (hatt P hP).1
      have h12' : P.attach (e 1) ≠ P.attach (e 2) := fun h' ↦ by
        have := h12.mp h'
        rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hjbSu (this.mpr hjcSu)
        · exact hjbSu (this.mp hjcSu)
      have h03' : P.attach (e 0) ≠ P.attach (e 3) := fun h' ↦ hj3Sv ((h03.mp h').mp hj0Sv)
      constructor
      · intro h'
        by_contra hij
        fin_cases i <;> fin_cases j <;> simp at hij
        all_goals first
          | exact h12' h'
          | exact h12' h'.symm
          | exact h03' h'
          | exact h03' h'.symm
          | exact hx' _ _ (by decide) (by decide) h'
          | exact hx' _ _ (by decide) (by decide) h'.symm
      · rintro rfl
        rfl
    · rcases hi with hi | hi <;> rw [hi]
      · exact (hatt P hP).2 (e 0) t₃ (jj 0) (hjj3 0 (.inl rfl)) (.inr ⟨ht₃₂, hj0Sv⟩)
      · exact (hatt P hP).2 (e c) t₂ (jj c) (hjj2 c hc12) (.inl ⟨rfl, hjcSu⟩)
  -- Base II, the double merge: `Su = Sv = ∅`, `z₀ = jj 1`
  have hmerge : ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧
      (∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧ N.side f x ∩ W4.edgesAt t u = {t₂}) ∧
      ∀ P : LocalPicture M₀ A m, N.HasPictureVia f A P → ∀ i j,
        (P.attach (e i) = P.attach (e j) ↔ ((i = 1 ∨ i = 2) ↔ (j = 1 ∨ j = 2))) := by
    have hc := slotConditions (M₁ := M₁) (hw := hwV) (aE := t₂) (i₀ := i₀)
      (Su := (∅ : Set (Fin d))) (Sv := ∅) (Set.disjoint_empty ∅) (hjjC 1) (Set.notMem_empty _)
      (Set.notMem_empty _)
      (fun _ _ _ _ _ ↦ iff_of_false (Set.notMem_empty _) (Set.notMem_empty _))
      (fun _ _ _ _ _ _ _ _ ↦ iff_of_false (Set.notMem_empty _) (Set.notMem_empty _)) ht₂w ht₃w
      ht₃₂.symm hw
    obtain ⟨N, f, hN, hf, hx, hatt⟩ := exists_slot_member L huv hM h hg hH hw hA φ
      hφe hφv hφw hA₀ ht₂w ht₃w ht₃₂.symm hc (Set.disjoint_empty ∅) (hjjC 1)
      (Set.notMem_empty _) (Set.notMem_empty _)
      (by
        have h1 : 1 ≤ (tLabel ∅ ∅ '' (C \ ∅)).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, jj 1, ⟨hjjC 1, Set.notMem_empty _⟩, rfl⟩
        have hne : Quotient.mk (M₁.edgeRel t₂) (jj 1) ≠ Quotient.mk _ (jj 2) := fun h' ↦
          hd12 (jj 2) (Quotient.exact h') ((M₁.edgeRel _).refl _)
        have hsub' : ({Quotient.mk _ (jj 1), Quotient.mk _ (jj 2)} :
            Set (Quotient (M₁.edgeRel t₂))) ⊆ Quotient.mk (M₁.edgeRel t₂) '' (C \ ∅) := by
          rintro _ (rfl | rfl)
          exacts [⟨_, ⟨hjjC 1, Set.notMem_empty _⟩, rfl⟩, ⟨_, ⟨hjjC 2, Set.notMem_empty _⟩, rfl⟩]
        have h2 := Set.ncard_le_ncard hsub' (Set.toFinite _)
        rw [Set.ncard_pair hne] at h2
        exact le_trans (by norm_num : 3 ≤ 1 + 2) (add_le_add h1 h2))
      (by
        have h1 : 1 ≤ (tLabel ∅ ∅ '' (C \ ∅)).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, jj 1, ⟨hjjC 1, Set.notMem_empty _⟩, rfl⟩
        have hne : Quotient.mk (M₁.edgeRel t₃) (jj 0) ≠ Quotient.mk _ (jj 3) := fun h' ↦
          hd03 (jj 3) (Quotient.exact h') ((M₁.edgeRel _).refl _)
        have hsub' : ({Quotient.mk _ (jj 0), Quotient.mk _ (jj 3)} :
            Set (Quotient (M₁.edgeRel t₃))) ⊆ Quotient.mk (M₁.edgeRel t₃) '' (C \ ∅) := by
          rintro _ (rfl | rfl)
          exacts [⟨_, ⟨hjjC 0, Set.notMem_empty _⟩, rfl⟩, ⟨_, ⟨hjjC 3, Set.notMem_empty _⟩, rfl⟩]
        have h2 := Set.ncard_le_ncard hsub' (Set.toFinite _)
        rw [Set.ncard_pair hne] at h2
        exact le_trans (by norm_num : 3 ≤ 1 + 2) (add_le_add h1 h2))
      (fun _ _ ↦ ⟨jj 1, hjjC 1, iff_of_false (Set.notMem_empty _) (Set.notMem_empty _),
        hndj2 1 (.inl rfl)⟩)
      (fun _ _ ↦ ⟨jj 0, hjjC 0, iff_of_false (Set.notMem_empty _) (Set.notMem_empty _),
        hndj3 0 (.inl rfl)⟩)
      (fun k hk ↦ absurd hk (Set.notMem_empty k)) (fun k hk ↦ absurd hk (Set.notMem_empty k))
      (fun hgen' ↦ by
        set R := W3.slotRegrowSetoids (∅ : Set (Fin d)).boolIndicator
          (∅ : Set (Fin d)).boolIndicator (tLabel ∅ ∅) ht₂w hc with hRdef
        have : ((T.contract {t.val}).regrow w {t₂.val}).Loopless :=
          (regrowDatum R).isTree.loopless
        have : Finite V((regrowDatum R).graph) := by
          have := (regrowDatum R).finite_vertexSet.to_subtype
          rw [vertexSet_graph]; infer_instance
        have : Finite E((regrowDatum R).graph) := by
          have := (regrowDatum R).finite_edgeSet.to_subtype
          rw [edgeSet_graph]; infer_instance
        have hru : ∀ k ∈ C, R.ru (jj 1) k := fun k hk ↦
          (W3.slot_ru_iff ht₂w hc (hjjC 1)).mpr ⟨hk, Set.boolIndicator_eq_boolIndicator_iff.mpr
            (iff_of_false (Set.notMem_empty _) (Set.notMem_empty _))⟩
        have hrv : ∀ k ∈ C, R.rv (jj 1) k := fun k hk ↦
          (W3.slot_rv_iff ht₂w hc (hjjC 1)).mpr ⟨hk, Set.boolIndicator_eq_boolIndicator_iff.mpr
            (iff_of_false (Set.notMem_empty _) (Set.notMem_empty _))⟩
        have hnd : ∀ (y : E(T.contract {t.val})) (j : Fin d),
            ¬ M₁.graph.IsDanglingEdge ⟨y, Quotient.mk _ j⟩ →
            ¬ (regrowDatum R).graph.IsDanglingEdge
              ⟨⟨some y.val, (some_mem_edgeSet_regrow hwV).mpr y.prop⟩, Quotient.mk _ j⟩ :=
          fun y j hn h' ↦ hn ((isDanglingEdge_regrowDatum_some_iff R hgen' y.prop _ j).mp h')
        refine chain_subset_singleton_of_isLink (regrowDatum R).connected_graph
          ((regrowDatum R).isLink_mk (regrow_isLink_none_some_none hwV) (jj 1))
          (inc_regrow_some_some_self R ht₂w rfl (hru _ (hjjC 1)))
          (inc_regrow_some_some_self R ht₂w rfl (hru _ (hjjC 2))) ?_
          (regrowNewEdge_mk_ne_some R _ _ _).symm (regrowNewEdge_mk_ne_some R _ _ _).symm
          (hnd t₂ _ (hndj2 1 (.inl rfl))) (hnd t₂ _ (hndj2 2 (.inr rfl)))
          (inc_regrow_some_none R ht₃w hnS (hrv _ (hjjC 0)))
          (inc_regrow_some_none R ht₃w hnS (hrv _ (hjjC 3))) ?_
          (regrowNewEdge_mk_ne_some R _ _ _).symm (regrowNewEdge_mk_ne_some R _ _ _).symm
          (hnd t₃ _ (hndj3 0 (.inl rfl))) (hnd t₃ _ (hndj3 3 (.inr rfl)))
        · intro h'
          have h2 := Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
          change regrowEdgeRel M₁ w {t₂.val} R.rt
            ⟨some t₂.val, (some_mem_edgeSet_regrow hwV).mpr t₂.prop⟩ (jj 1) (jj 2) at h2
          rw [regrowEdgeRel_some _ t₂.prop] at h2
          exact hd12 (jj 2) h2 ((M₁.edgeRel _).refl _)
        · intro h'
          have h2 := Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
          change regrowEdgeRel M₁ w {t₂.val} R.rt
            ⟨some t₃.val, (some_mem_edgeSet_regrow hwV).mpr t₃.prop⟩ (jj 0) (jj 3) at h2
          rw [regrowEdgeRel_some _ t₃.prop] at h2
          exact hd03 (jj 3) h2 ((M₁.edgeRel _).refl _))
    refine ⟨N, f, hN, hf, hx, fun P hP ↦ ?_⟩
    obtain ⟨h12, h03, hx'⟩ := hpairs P (hatt P hP).1
    have hF : ∀ i, P.attach (e i) = if i = 1 ∨ i = 2 then P.attach (e 1) else P.attach (e 0) := by
      intro i
      fin_cases i
      exacts [rfl, rfl, (h12.mpr Iff.rfl).symm, (h03.mpr Iff.rfl).symm]
    have h10 : P.attach (e 1) ≠ P.attach (e 0) := hx' 1 0 (.inl rfl) (.inl rfl)
    intro i j
    rw [hF i, hF j]
    by_cases hi : i = 1 ∨ i = 2 <;> by_cases hj : j = 1 ∨ j = 2
    · rw [ite_eq_left hi, ite_eq_left hj]
      exact iff_of_true rfl (iff_of_true hi hj)
    · rw [ite_eq_left hi, ite_eq_right hj]
      exact iff_of_false h10 fun h' ↦ hj (h'.mp hi)
    · rw [ite_eq_right hi, ite_eq_left hj]
      exact iff_of_false (Ne.symm h10) fun h' ↦ hi (h'.mpr hj)
    · rw [ite_eq_right hi, ite_eq_right hj]
      exact iff_of_true rfl (iff_of_false hi hj)
  -- the shapes
  rcases σ with _ | _ | _ | _ | _ <;>
    simp only [listed, Finset.mem_filter, Finset.mem_univ, true_and, Shape.Occurs] at hσ
  · obtain ⟨N, f, hN, hf, hx, hatt⟩ := hbase1 1 2 (.inl ⟨rfl, rfl⟩)
      (hsub₁ 1 (.inl ⟨.inl rfl, rfl⟩)) hσ.1
    refine ⟨N, f, hN, hf, hx, fun P hP i j ↦ ?_, fun P hP i hi ↦ ?_⟩
    · rw [hatt P hP i j]
      simp only [picture, Equiv.symm_apply_apply]
      revert i j
      decide
    · simp at hi
  · obtain ⟨N, f, hN, hf, hx, hatt⟩ := hbase1 2 1 (.inr ⟨rfl, rfl⟩)
      (hsub₁ 2 (.inr ⟨.inl rfl, rfl⟩)) hσ.1
    refine ⟨N, f, hN, hf, hx, fun P hP i j ↦ ?_, fun P hP i hi ↦ ?_⟩
    · rw [hatt P hP i j]
      simp only [picture, Equiv.symm_apply_apply]
      revert i j
      decide
    · simp at hi
  · obtain ⟨N, f, hN, hf, hx, hatt⟩ := hbase2 1 2 (.inl ⟨rfl, rfl⟩)
      (hsub₁ 1 (.inl ⟨.inr rfl, rfl⟩)) hσ
    refine ⟨N, f, hN, hf, hx, fun P hP i j ↦ ?_, fun P hP i hi ↦ ?_⟩
    · rw [(hatt P hP).1 i j]
      simp only [picture, Equiv.symm_apply_apply]
      revert i j
      decide
    · refine (hatt P hP).2 i ?_
      simpa using hi
  · obtain ⟨N, f, hN, hf, hx, hatt⟩ := hbase2 2 1 (.inr ⟨rfl, rfl⟩)
      (hsub₁ 2 (.inr ⟨.inr rfl, rfl⟩)) hσ
    refine ⟨N, f, hN, hf, hx, fun P hP i j ↦ ?_, fun P hP i hi ↦ ?_⟩
    · rw [(hatt P hP).1 i j]
      simp only [picture, Equiv.symm_apply_apply]
      revert i j
      decide
    · refine (hatt P hP).2 i ?_
      simpa using hi
  · obtain ⟨N, f, hN, hf, hx, hatt⟩ := hmerge
    refine ⟨N, f, hN, hf, hx, fun P hP i j ↦ ?_, fun P hP i hi ↦ ?_⟩
    · rw [hatt P hP i j]
      simp only [picture, Equiv.symm_apply_apply]
      revert i j
      decide
    · simp at hi

/-- Var26, §5.4, Configuration A (L1663–1864), E row: for every listed shape `σ` there is a member
of `P*(M₀)`, with a compatible identification `f`, whose side at an end `x` of its contracted edge
is that of `σ` at `u` (none on Base I, `t₂` on Base II), and whose picture at `A` is
`DV19.GluingDatum.V2.T3.picture e ℓ λ(h₁) σ`. Here `ℓ i` is the label of the edge of `H(M)`
through the lift of `e i`. The ordering `k₂ ≤ k₃ ≤ k₄` is not needed. -/
theorem exists_member_of_listed (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {t₂ t₃ : E(T.contract {t.val})} (he₂ : (e 1).val.val.1 = t₂ ∧ (e 2).val.val.1 = t₂)
    (he₃ : (e 0).val.val.1 = t₃ ∧ (e 3).val.val.1 = t₃) (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (ℓ : Fin 4 → Fin m)
    (hℓ : ∀ i, ∃ hh : E(combinatorialType M.graph), h.edgeOver (e i).val.val ∈ hh.val ∧
      L.source hh = ℓ i)
    (σ : Shape) (hσ : σ ∈ listed fun i ↦ M₀.edgeIndex (e i).val) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧ ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = σ.sideAtU t₂ ∧
        N.HasPictureVia f A (picture e ℓ (L.source h₁) σ) := by
  classical
  have ht₂₃ := ne_of_isLimit huv hM h hg hH hw hA e he₂ he₃
  -- `A = [w₀, i₀]`, the vertex of Lemma 5.1
  obtain ⟨A', hAW, -, -, hA'B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A' := by
    by_contra hne
    have := (hA'B A hne).1
    omega
  rcases A with ⟨⟨x, c⟩, hAmem⟩
  change x = contractVertex {t.val} u at hAW
  subst hAW
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  -- the double merge needs no relabelling
  by_cases hm : σ = .merge
  · subst hm
    refine exists_member_of_copy L huv hM h hg hH hw hA e he₂ he₃ h₁ hh₁ ℓ hℓ .merge hσ
      (Iso.refl M₀) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl fun b hb ↦ ?_
    rcases hb with ⟨h' | h', -⟩ | ⟨h' | h', -⟩ <;> cases h'
  -- otherwise `E₀ ⊆ E_b` after relabelling beyond `t₂` (`b = 1` or `2`, `k₂ ≤ k_b`)
  obtain ⟨b, hb12, hbσ, hkb⟩ : ∃ b : Fin 4, (b = 1 ∨ b = 2) ∧
      (((σ = .pair23 ∨ σ = .split3) ∧ b = 1) ∨ ((σ = .pair24 ∨ σ = .split4) ∧ b = 2)) ∧
      M₀.edgeIndex (e 0).val ≤ M₀.edgeIndex (e b).val := by
    cases σ <;> simp only [listed, Finset.mem_filter, Finset.mem_univ, true_and,
      Shape.Occurs] at hσ
    · exact ⟨1, .inl rfl, .inl ⟨.inl rfl, rfl⟩, hσ.1.le⟩
    · exact ⟨2, .inr rfl, .inr ⟨.inl rfl, rfl⟩, hσ.1.le⟩
    · exact ⟨1, .inl rfl, .inl ⟨.inr rfl, rfl⟩, hσ.le⟩
    · exact ⟨2, .inr rfl, .inr ⟨.inr rfl, rfl⟩, hσ.le⟩
    · exact absurd rfl hm
  have hbσ' : ∀ b' : Fin 4, (((σ = .pair23 ∨ σ = .split3) ∧ b' = 1) ∨
      ((σ = .pair24 ∨ σ = .split4) ∧ b' = 2)) → b' = b := by
    intro b' hb'
    rcases hbσ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hb' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    all_goals first
      | rfl
      | (exfalso
         rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> cases h2)
  -- the edges of `T₀` below the `e i`, and the classes `E_i ⊆ A` in `M₀`
  set s : Fin 4 → E(T.contract {t.val}) := fun i ↦ (e i).val.val.1 with hsdef
  have hsb : s b = t₂ := by
    rcases hb12 with rfl | rfl
    exacts [he₂.1, he₂.2]
  have hs0b : s 0 ≠ s b := by
    rw [hsb]
    exact he₃.1.trans_ne ht₂₃.symm
  have hsw : ∀ i, (T.contract {t.val}).Inc (s i).val (contractVertex {t.val} u).val :=
    fun i ↦ M₀.toDTMorphism.map_inc (x := ⟨_, hAmem⟩) (e i).prop.1
  have hjex : ∀ i, ∃ j, (e i).val.val = ⟨(e i).val.val.1, Quotient.mk _ j⟩ := fun i ↦ by
    obtain ⟨j, hj⟩ := Quotient.exists_rep (e i).val.val.2
    exact ⟨j, by rw [hj]⟩
  choose j₀ hj₀ using hjex
  set C := W3.wClass M₀ (contractVertex {t.val} u).prop i₀ with hCdef
  have hEC : ∀ i, {k | M₀.edgeRel (s i) (j₀ i) k} ⊆ C := fun i k hk ↦ by
    have := (e i).prop.1
    rw [hj₀ i] at this
    exact (W3.mem_wClass_of_graph_inc (hw := (contractVertex {t.val} u).prop) this).2 k hk
  have hkk : ∀ i, {k | M₀.edgeRel (s i) (j₀ i) k}.ncard = M₀.edgeIndex (e i).val := fun i ↦ by
    rw [show (e i).val = ⟨⟨(e i).val.val.1, Quotient.mk _ (j₀ i)⟩, M₀.mem_edgeSet_graph' _⟩ from
      Subtype.ext (hj₀ i), edgeIndex_mk]
  have hkbC : M₀.edgeIndex (e b).val ≤ C.ncard := by
    rw [← hkk]
    exact Set.ncard_le_ncard (hEC b) (Set.toFinite _)
  obtain ⟨X, h0X, hXC, hXn⟩ := Set.exists_subsuperset_card_eq (hEC 0)
    (n := M₀.edgeIndex (e b).val) (by rw [hkk]; exact hkb) hkbC
  obtain ⟨σb, hσb, hσbE⟩ := V4.exists_perm_symm_mem_iff (hEC b) hXC (by rw [hkk, hXn])
  -- the copy: `M₀` relabelled beyond `t₂`
  obtain ⟨yb, hyb⟩ := hsw b
  have hwyb : (T.contract {t.val}).IsLink (s b).val (contractVertex {t.val} u).val
      (⟨yb, hyb.right_mem⟩ : V(T.contract {t.val})).val := hyb
  set φ := relabelBranchIso hwyb hσb with hφdef
  have hπb : φ.edgePerm (s b) = σb := relabelBranchIso_edgePerm_self hwyb hσb
  have hπ0 : φ.edgePerm (s 0) = 1 := relabelBranchIso_edgePerm_of_inc hwyb hσb (hsw 0) hs0b
  have hφe : ∀ s', φ.tree.edgeEquiv s' = s' := relabelBranchIso_tree_edgeEquiv hwyb hσb
  have hG : ∀ l k, φ.graphEdge (e l).val.val = ⟨(e l).val.val.1, Quotient.mk _ k⟩ ↔
      M₀.edgeRel (s l) (j₀ l) ((φ.edgePerm (s l)).symm k) := by
    intro l k
    have h1 : φ.graphEdge (e l).val.val =
        ⟨(e l).val.val.1, Quotient.mk _ (φ.edgePerm (e l).val.val.1 (j₀ l))⟩ :=
      (congrArg φ.graphEdge (hj₀ l)).trans (φ.graphEdge_mk_of_eq (hφe _) _)
    have h3 := φ.edgeRel_iff (e l).val.val.1 (j₀ l) ((φ.edgePerm (e l).val.val.1).symm k)
    rw [hφe, Equiv.apply_symm_apply] at h3
    rw [h1, h3]
    exact ⟨fun h' ↦ Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2),
      fun h' ↦ congrArg (Sigma.mk _) (Quotient.sound h')⟩
  refine exists_member_of_copy L huv hM h hg hH hw hA e he₂ he₃ h₁ hh₁ ℓ hℓ σ hσ φ hφe
    (relabelBranchIso_tree_vertexEquiv hwyb hσb) (relabelBranchIso_graphVertex_left hwyb hσb) rfl
    fun b' hb' k hk ↦ ?_
  obtain rfl := hbσ' b' hb'
  rw [hG] at hk ⊢
  rw [hπ0] at hk
  rw [hπb]
  exact (hσbE k).mpr (h0X hk)

end T3

namespace T2

/-- Var26, §5.4, Configuration B (L1874–1879), E row, built in a copy `M₁ ≅ M₀` (through `φ`
fixing the tree and the vertices `[w₀, i]`): for the shape `σ` in which `e a`, `e b` merge above
`u` and `e c` crosses `t₁`, the member is `DV19.GluingDatum.V2.exists_slot_member` with
`Su = E_c` and `Sv = ∅` (no relabelling is needed: the classes `E₀`, `E₁`, `E₂` of the three edges
above `t₂` are disjoint, and `E₃ = A`). Its picture at `A` is
`DV19.GluingDatum.V2.T2.picture e ℓ λ(h₁) σ`: by
`DV19.GluingDatum.V2.T2.exists_shape_of_hasPictureVia` it is the picture of some shape, and the
attach partition (`e a`, `e b` together, `e c` apart) singles out `σ`. -/
theorem exists_member_of_copy (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {t₂ : E(T.contract {t.val})}
    (he₂ : (e 0).val.val.1 = t₂ ∧ (e 1).val.val.1 = t₂ ∧ (e 2).val.val.1 = t₂)
    (h₁ : E(combinatorialType M.graph)) (hh₁ : h₁.val ⊆ M.edgesAbove t) (ℓ : Fin 4 → Fin m)
    (hℓ : ∀ i, ∃ hh : E(combinatorialType M.graph), h.edgeOver (e i).val.val ∈ hh.val ∧
      L.source hh = ℓ i)
    (σ : Shape) {M₁ : GluingDatum (T.contract {t.val}) d} (φ : M₀.Iso M₁)
    (hφe : ∀ s, φ.tree.edgeEquiv s = s) (hφv : ∀ y, φ.tree.vertexEquiv y = y)
    (hφw : ∀ i, φ.graphVertex ⟨contractVertex {t.val} u, Quotient.mk _ i⟩ =
      ⟨contractVertex {t.val} u, Quotient.mk _ i⟩)
    {i₀ : Fin d} (hA₀ : A.val = ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧ ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = {t₂} ∧
        N.HasPictureVia f A (picture e ℓ (L.source h₁) σ) := by
  classical
  -- the shape: `e a`, `e b` merge, `e c` crosses; the attach partition singles it out
  obtain ⟨a, b, c, ha3, hb3, hc3, hab, hac, hbc, hσ⟩ : ∃ a b c : Fin 4, a ≠ 3 ∧ b ≠ 3 ∧ c ≠ 3 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ σ' : Shape, (picture e ℓ (L.source h₁) σ').attach (e a) =
          (picture e ℓ (L.source h₁) σ').attach (e b) →
        (picture e ℓ (L.source h₁) σ').attach (e a) ≠
          (picture e ℓ (L.source h₁) σ').attach (e c) → σ' = σ := by
    cases σ
    · refine ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
        fun σ' h1 h2 ↦ ?_⟩
      cases σ'
      all_goals first
        | rfl
        | (simp only [picture, Equiv.symm_apply_apply] at h1 h2; revert h1 h2; decide)
    · refine ⟨0, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide,
        fun σ' h1 h2 ↦ ?_⟩
      cases σ'
      all_goals first
        | rfl
        | (simp only [picture, Equiv.symm_apply_apply] at h1 h2; revert h1 h2; decide)
    · refine ⟨1, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide,
        fun σ' h1 h2 ↦ ?_⟩
      cases σ'
      all_goals first
        | rfl
        | (simp only [picture, Equiv.symm_apply_apply] at h1 h2; revert h1 h2; decide)
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  set C := W3.wClass M₁ hwV i₀ with hCdef
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have hdng₁ : M₁.toDTMorphism.DanglingNoGlue := φ.danglingNoGlue hdng₀
  have hdang := w4DanglingEdge_of_danglingNoGlue (w := w) hdng₁
  have hsz := sizes huv hM h hg hH hw hA e he₂
  have hAnd : ¬ M₀.graph.IsDanglingVertex A.val := by
    refine not_isDanglingVertex_of_inc ?_ (e 0).prop.1
    rw [edgeSet_deleteDangling]
    exact ⟨(e 0).val.prop, (e 0).prop.2⟩
  -- the edges `s i` of `T₀` below the `e i`: `s 0 = s 1 = s 2 = t₂`
  set s : Fin 4 → E(T.contract {t.val}) := fun i ↦ (e i).val.val.1 with hsdef
  have hs2 : ∀ i : Fin 4, i ≠ 3 → s i = t₂ := fun i hi ↦ by
    fin_cases i
    exacts [he₂.1, he₂.2.1, he₂.2.2, absurd rfl hi]
  -- the vertex `A` and its four edges in the copy
  set A₁ : V(M₁.graph) := φ.toGraphIso.vertexEquiv A with hA₁
  have hA₁v : A₁.val = ⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩ := by
    rw [hA₁, Iso.toGraphIso_vertexEquiv_apply, hA₀, hφw]
  have hnd₁ : M₁.graph.ndEdges A₁.val = φ.toGraphIso.edgeEquiv '' M₀.graph.ndEdges A.val :=
    φ.ndEdges_vertexEquiv A
  have hjex : ∀ i, ∃ j, φ.graphEdge (e i).val.val = ⟨s i, Quotient.mk _ j⟩ := by
    intro i
    obtain ⟨j, hj⟩ := Quotient.exists_rep (e i).val.val.2
    have he' : (e i).val.val = ⟨(e i).val.val.1, Quotient.mk _ j⟩ := by rw [hj]
    exact ⟨φ.edgePerm _ j, (congrArg φ.graphEdge he').trans (φ.graphEdge_mk_of_eq (hφe _) j)⟩
  choose jj hjj using hjex
  have hφei : ∀ i, (φ.toGraphIso.edgeEquiv (e i).val).val = ⟨s i, Quotient.mk _ (jj i)⟩ :=
    fun i ↦ (Iso.toGraphIso_edgeEquiv_apply φ _).trans (hjj i)
  have hmemA₁ : ∀ i, φ.toGraphIso.edgeEquiv (e i).val ∈ M₁.graph.ndEdges A₁.val := fun i ↦
    hnd₁ ▸ ⟨(e i).val, (e i).prop, rfl⟩
  have hndj : ∀ i, ¬ M₁.graph.IsDanglingEdge ⟨s i, Quotient.mk _ (jj i)⟩ := fun i ↦ by
    have := (hmemA₁ i).2
    rwa [hφei] at this
  have hincA : ∀ i, M₁.graph.Inc ⟨s i, Quotient.mk _ (jj i)⟩ ⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩ :=
    fun i ↦ by
      have := (hmemA₁ i).1
      rwa [hφei, hA₁v] at this
  have hsw : ∀ i, (T.contract {t.val}).Inc (s i).val w := fun i ↦
    (W3.mem_wClass_of_graph_inc (hincA i)).1
  have hjC : ∀ i k, M₁.edgeRel (s i) (jj i) k → k ∈ C := fun i ↦
    (W3.mem_wClass_of_graph_inc (hincA i)).2
  have hjjC : ∀ i, jj i ∈ C := fun i ↦ hjC i _ ((M₁.edgeRel _).refl _)
  have hgE : ∀ i k, φ.graphEdge (e i).val.val = ⟨s i, Quotient.mk _ k⟩ ↔
      M₁.edgeRel (s i) (jj i) k := fun i k ↦ by
    rw [hjj i]
    exact ⟨fun h' ↦ Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2),
      fun h' ↦ congrArg (Sigma.mk _) (Quotient.sound h')⟩
  -- every other edge of `G₁` at `A` is dangling
  have hdj : ∀ x : E(T.contract {t.val}), (T.contract {t.val}).Inc x.val w → ∀ k ∈ C,
      (∀ l, s l = x → ¬ M₁.edgeRel (s l) (jj l) k) →
      M₁.graph.IsDanglingEdge ⟨x, Quotient.mk _ k⟩ := by
    intro x hx k hk hnr
    by_contra hnd
    have hmem : (⟨⟨x, Quotient.mk _ k⟩, M₁.mem_edgeSet_graph' _⟩ : E(M₁.graph)) ∈
        M₁.graph.ndEdges A₁.val := by
      refine ⟨?_, hnd⟩
      rw [hA₁v]
      exact W3.graph_inc_of_mem_wClass hx hk
    rw [hnd₁] at hmem
    obtain ⟨y, hy, hye⟩ := hmem
    obtain ⟨l, hl⟩ := e.surjective ⟨y, hy⟩
    obtain rfl : y = (e l).val := by rw [hl]
    have h2 := congrArg Subtype.val hye
    rw [hφei] at h2
    obtain ⟨h3, h4⟩ := Sigma.mk.inj_iff.mp h2
    subst h3
    exact hnr l rfl (Quotient.exact (eq_of_heq h4))
  have hkk : ∀ i, {k | M₁.edgeRel (s i) (jj i) k}.ncard = M₀.edgeIndex (e i).val := fun i ↦ by
    rw [← φ.edgeIndex_toGraphIso, show φ.toGraphIso.edgeEquiv (e i).val =
      ⟨⟨s i, Quotient.mk _ (jj i)⟩, M₁.mem_edgeSet_graph' _⟩ from Subtype.ext (hφei i),
      edgeIndex_mk]
  have hCa : C.ncard = M₀.vertexIndex A := by
    rw [← φ.vertexIndex_toGraphIso, show φ.toGraphIso.vertexEquiv A =
      ⟨⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩, M₁.mem_vertexSet_graph _⟩ from Subtype.ext hA₁v,
      vertexIndex_mk]
    rfl
  have hEC : ∀ i, {k | M₁.edgeRel (s i) (jj i) k} ⊆ C := fun i k hk ↦ hjC i k hk
  -- different edges above one edge of `T₀` have disjoint classes
  have hEdisj : ∀ a b : Fin 4, a ≠ b → s a = s b → ∀ k, M₁.edgeRel (s a) (jj a) k →
      ¬ M₁.edgeRel (s b) (jj b) k := by
    intro a b hab hs k ha hb
    have hsig : ∀ x y : E(T.contract {t.val}), x = y →
        (⟨x, Quotient.mk _ k⟩ : Σ x : E(T.contract {t.val}), Quotient (M₁.edgeRel x)) =
          ⟨y, Quotient.mk _ k⟩ := by
      rintro x _ rfl
      rfl
    have h' : φ.toGraphIso.edgeEquiv (e a).val = φ.toGraphIso.edgeEquiv (e b).val :=
      Subtype.ext ((Iso.toGraphIso_edgeEquiv_apply φ _).trans (((hgE a k).mpr ha).trans
        ((hsig _ _ hs).trans (((hgE b k).mpr hb).symm.trans
          (Iso.toGraphIso_edgeEquiv_apply φ _).symm))))
    exact hab (e.injective (Subtype.ext (φ.toGraphIso.edgeEquiv.injective h')))
  -- `e 3` lies above the other edge `t₃` at `w₀`, and `E₃ = A` (`k₅ = |A|`)
  have hE3 : {k | M₁.edgeRel (s 3) (jj 3) k} = C :=
    Set.eq_of_subset_of_ncard_le (hEC 3) (by rw [hkk, hCa]; exact hsz.1.ge) (Set.toFinite _)
  have ht₃ : s 3 ≠ t₂ := fun h3 ↦ by
    have h03 : jj 0 ∈ {k | M₁.edgeRel (s 3) (jj 3) k} := hE3.symm ▸ hjjC 0
    exact hEdisj 0 3 (by decide) ((hs2 0 (by decide)).trans h3.symm) (jj 0)
      ((M₁.edgeRel _).refl _) h03
  have ht₂w : (T.contract {t.val}).Inc t₂.val w := by
    rw [← hs2 0 (by decide)]
    exact hsw 0
  -- the classes `E_i` of the edges above `t₂`, read with `t₂`
  have hjj2 : ∀ i, i ≠ 3 → φ.graphEdge (e i).val.val = ⟨t₂, Quotient.mk _ (jj i)⟩ :=
    fun i hi ↦ by
      have := hjj i
      rw [hs2 i hi] at this
      exact this
  have hndj2 : ∀ i, i ≠ 3 → ¬ M₁.graph.IsDanglingEdge ⟨t₂, Quotient.mk _ (jj i)⟩ :=
    fun i hi ↦ by
      have := hndj i
      rw [hs2 i hi] at this
      exact this
  have hEdisj2 : ∀ a b : Fin 4, a ≠ 3 → b ≠ 3 → a ≠ b → ∀ k, M₁.edgeRel t₂ (jj a) k →
      ¬ M₁.edgeRel t₂ (jj b) k := by
    intro a b ha hb hab k h1 h2
    have := hEdisj a b hab ((hs2 a ha).trans (hs2 b hb).symm) k
    rw [hs2 a ha, hs2 b hb] at this
    exact this h1 h2
  -- gluing inside `A` above `t₂`: only on the classes `E_l`
  have hglue : ∀ i j, i ∈ C → M₁.edgeRel t₂ i j →
      (∃ l, l ≠ 3 ∧ M₁.edgeRel t₂ (jj l) i ∧ M₁.edgeRel t₂ (jj l) j) ∨ i = j := by
    intro i j hi hij
    rcases hdang t₂ ht₂w i j hij with h' | h'
    · exact .inr h'
    · have : ∃ l, s l = t₂ ∧ M₁.edgeRel (s l) (jj l) i := by
        by_contra hno
        exact h' (hdj t₂ ht₂w i hi fun l hl hr ↦ hno ⟨l, hl, hr⟩)
      obtain ⟨l, hl, h1⟩ := this
      have hl3 : l ≠ 3 := fun h3 ↦ ht₃ (h3 ▸ hl)
      rw [hl] at h1
      exact .inl ⟨l, hl3, h1, (M₁.edgeRel _).trans h1 hij⟩
  -- the slot: `Su = E_c`, `Sv = ∅`, `z₀ = jj a`
  set Su : Set (Fin d) := {k | M₁.edgeRel t₂ (jj c) k} with hSudef
  have hjcSu : jj c ∈ Su := (M₁.edgeRel _).refl _
  have hz₀u : jj a ∉ Su := hEdisj2 a c ha3 hc3 hac (jj a) ((M₁.edgeRel _).refl _)
  have hjbu : jj b ∉ Su := hEdisj2 b c hb3 hc3 hbc (jj b) ((M₁.edgeRel _).refl _)
  have hU : ∀ i ∈ C, ∀ j ∈ C, M₁.edgeRel t₂ i j → (i ∈ Su ↔ j ∈ Su) := by
    intro i hi j _ hij
    rcases hglue i j hi hij with ⟨l, hl3, h1, h2⟩ | rfl
    · by_cases hlc : l = c
      · subst hlc
        exact iff_of_true h1 h2
      · exact iff_of_false (hEdisj2 l c hl3 hc3 hlc i h1) (hEdisj2 l c hl3 hc3 hlc j h2)
    · exact Iff.rfl
  have hc := slotConditions (M₁ := M₁) (hw := hwV) (aE := t₂) (i₀ := i₀) (Su := Su)
    (Sv := ∅) (Set.disjoint_empty Su) (hjjC a) hz₀u (Set.notMem_empty _) hU
    (fun _ _ _ _ _ _ _ _ ↦ iff_of_false (Set.notMem_empty _) (Set.notMem_empty _)) ht₂w
    (hsw 3) ht₃.symm hw
  have hlu : ∀ k ∈ Su, W3.SlotLiveT M₁ hwV t₂ i₀ Su.boolIndicator
      (∅ : Set (Fin d)).boolIndicator (tLabel Su ∅) k := fun k hk ↦
    .inl ⟨jj c, hjjC c, Set.boolIndicator_eq_boolIndicator_iff.mpr (iff_of_true hk hjcSu),
      hndj2 c hc3, fun k' _ hkk' ↦ .inl ((Set.boolIndicator_eq_boolIndicator_iff.mp hkk').mp hk),
      fun k' _ hkk' ↦ .inl (tLabel_eq_iff.mpr
        ⟨Set.boolIndicator_eq_boolIndicator_iff.mp hkk', Iff.rfl⟩)⟩
  obtain ⟨N, f, hN, hf, ⟨x, hx, hside⟩, hatt⟩ := exists_slot_member L huv hM h hg hH hw hA φ
    hφe hφv hφw hA₀ ht₂w (hsw 3) ht₃.symm hc (Set.disjoint_empty Su) (hjjC a) hz₀u
    (Set.notMem_empty _)
    (by
      have h1 : 1 ≤ (tLabel Su ∅ '' (C \ Su)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, jj a, ⟨hjjC a, hz₀u⟩, rfl⟩
      have hne : Quotient.mk (M₁.edgeRel t₂) (jj a) ≠ Quotient.mk _ (jj b) := fun h' ↦
        hEdisj2 b a hb3 ha3 hab.symm (jj b) ((M₁.edgeRel _).refl _) (Quotient.exact h')
      have hsub : ({Quotient.mk _ (jj a), Quotient.mk _ (jj b)} :
          Set (Quotient (M₁.edgeRel t₂))) ⊆ Quotient.mk (M₁.edgeRel t₂) '' (C \ Su) := by
        rintro _ (rfl | rfl)
        exacts [⟨_, ⟨hjjC a, hz₀u⟩, rfl⟩, ⟨_, ⟨hjjC b, hjbu⟩, rfl⟩]
      have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair hne] at h2
      exact le_trans (by norm_num : 3 ≤ 1 + 2) (add_le_add h1 h2))
    (by
      have hne : tLabel Su ∅ (jj a) ≠ tLabel Su ∅ (jj c) := fun h' ↦
        hz₀u ((tLabel_eq_iff.mp h').1.mpr hjcSu)
      have hsub : ({tLabel Su ∅ (jj a), tLabel Su ∅ (jj c)} : Set (Bool × Bool)) ⊆
          tLabel Su ∅ '' (C \ ∅) := by
        rintro _ (rfl | rfl)
        exacts [⟨_, ⟨hjjC a, Set.notMem_empty _⟩, rfl⟩, ⟨_, ⟨hjjC c, Set.notMem_empty _⟩, rfl⟩]
      have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair hne] at h2
      have h1 : 1 ≤ (Quotient.mk (M₁.edgeRel (s 3)) '' (C \ ∅)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, jj 3, ⟨hjjC 3, Set.notMem_empty _⟩, rfl⟩
      exact le_trans (by norm_num : 3 ≤ 2 + 1) (add_le_add h2 h1))
    (fun i _ ↦ by
      by_cases hi : i ∈ Su
      · exact ⟨jj c, hjjC c, iff_of_true hi hjcSu, hndj2 c hc3⟩
      · exact ⟨jj a, hjjC a, iff_of_false hi hz₀u, hndj2 a ha3⟩)
    (fun _ _ ↦ ⟨jj 3, hjjC 3, iff_of_false (Set.notMem_empty _) (Set.notMem_empty _), hndj 3⟩)
    hlu (fun k hk ↦ absurd hk (Set.notMem_empty k))
    (fun hgen' ↦ by
      set R := W3.slotRegrowSetoids Su.boolIndicator (∅ : Set (Fin d)).boolIndicator
        (tLabel Su ∅) ht₂w hc with hRdef
      have : ((T.contract {t.val}).regrow w {t₂.val}).Loopless :=
        (regrowDatum R).isTree.loopless
      have : Finite V((regrowDatum R).graph) := by
        have := (regrowDatum R).finite_vertexSet.to_subtype
        rw [vertexSet_graph]; infer_instance
      have : Finite E((regrowDatum R).graph) := by
        have := (regrowDatum R).finite_edgeSet.to_subtype
        rw [edgeSet_graph]; infer_instance
      have hru : ∀ k ∈ C, k ∉ Su → R.ru (jj a) k := fun k hk hku ↦
        (W3.slot_ru_iff ht₂w hc (hjjC a)).mpr
          ⟨hk, Set.boolIndicator_eq_boolIndicator_iff.mpr (iff_of_false hz₀u hku)⟩
      have hrv : ∀ k ∈ C, R.rv (jj a) k := fun k hk ↦
        (W3.slot_rv_iff ht₂w hc (hjjC a)).mpr ⟨hk, Set.boolIndicator_eq_boolIndicator_iff.mpr
          (iff_of_false (Set.notMem_empty _) (Set.notMem_empty _))⟩
      have hnS : (s 3).val ∉ ({t₂.val} : Set β) := fun h' ↦ ht₃ (Subtype.ext h')
      have hnd : ∀ (y : E(T.contract {t.val})) (j : Fin d),
          ¬ M₁.graph.IsDanglingEdge ⟨y, Quotient.mk _ j⟩ →
          ¬ (regrowDatum R).graph.IsDanglingEdge
            ⟨⟨some y.val, (some_mem_edgeSet_regrow hwV).mpr y.prop⟩, Quotient.mk _ j⟩ :=
        fun y j hn h' ↦ hn ((isDanglingEdge_regrowDatum_some_iff R hgen' y.prop _ j).mp h')
      refine chain_subset_singleton_of_isLink (regrowDatum R).connected_graph
        ((regrowDatum R).isLink_mk (regrow_isLink_none_some_none hwV) (jj a))
        (inc_regrow_some_some_self R ht₂w rfl (hru _ (hjjC a) hz₀u))
        (inc_regrow_some_some_self R ht₂w rfl (hru _ (hjjC b) hjbu)) ?_
        (regrowNewEdge_mk_ne_some R _ _ _).symm (regrowNewEdge_mk_ne_some R _ _ _).symm
        (hnd t₂ _ (hndj2 a ha3)) (hnd t₂ _ (hndj2 b hb3))
        (inc_regrow_some_none R (hsw 3) hnS (hrv _ (hjjC 3)))
        (inc_regrowNewEdge_none R (hrv _ (hjjC c)))
        (regrowNewEdge_mk_ne_some R _ _ _).symm (regrowNewEdge_mk_ne_some R _ _ _).symm ?_
        (hnd (s 3) _ (hndj 3)) (W3.SlotLiveT.spec ht₂w hc hgen' (hjjC c) (hlu _ hjcSu)).1
      · intro h'
        have h2 := Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
        change regrowEdgeRel M₁ w {t₂.val} R.rt
          ⟨some t₂.val, (some_mem_edgeSet_regrow hwV).mpr t₂.prop⟩ (jj a) (jj b) at h2
        rw [regrowEdgeRel_some _ t₂.prop] at h2
        exact hEdisj2 b a hb3 ha3 hab.symm (jj b) ((M₁.edgeRel _).refl _) h2
      · intro h'
        have h2 := Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
        change R.rt (jj c) (jj a) at h2
        obtain ⟨-, h3⟩ := (W3.slot_rt_iff ht₂w hc (hjjC c)).mp h2
        exact hz₀u ((tLabel_eq_iff.mp h3).1.mp hjcSu))
  refine ⟨N, f, hN, hf, x, hx, hside, ?_⟩
  -- the picture: some shape, and the attach partition gives `σ`
  obtain ⟨P, hP⟩ := CompatibleMember.exists_hasPictureVia hM hg A hAnd N hN f
  obtain ⟨σ', -, -, -, hPσ⟩ := exists_shape_of_hasPictureVia L huv hM h hg hH hw hA e he₂ h₁ hh₁
    ℓ hℓ N hN f hf hP
  have hPab : P.attach (e a) = P.attach (e b) :=
    (((hatt P hP).1 (e a) (e b) t₂ t₂ (jj a) (jj b) (hjj2 a ha3) (hjj2 b hb3)).1 rfl rfl).mpr
      (iff_of_false hz₀u hjbu)
  have hPac : P.attach (e a) ≠ P.attach (e c) := fun h' ↦
    hz₀u (((((hatt P hP).1 (e a) (e c) t₂ t₂ (jj a) (jj c) (hjj2 a ha3) (hjj2 c hc3)).1 rfl
      rfl).mp h').mpr hjcSu)
  rcases hPσ with h' | h'
  · obtain rfl : σ' = σ := hσ σ' (h' ▸ hPab) (h' ▸ hPac)
    rw [← h']
    exact hP
  · obtain rfl : σ' = σ := by
      refine hσ σ' ?_ ?_
      · rw [← h']
        exact congrArg Fin.rev hPab
      · rw [← h']
        exact fun h'' ↦ hPac (Fin.rev_injective h'')
    rw [← h']
    exact hP.reverse

/-- Var26, §5.4, Configuration B (L1874–1879), E row: for every shape `σ` there is a member of
`P*(M₀)`, with a compatible identification `f`, which puts `t₂` at an end `x` of its contracted
edge and has the picture `DV19.GluingDatum.V2.T2.picture e ℓ λ(h₁) σ` at `A`. No ordering of the
sizes is needed, and `e 3` lies above the other edge `t₃` by no-return. -/
theorem exists_member_of_shape (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {t₂ : E(T.contract {t.val})}
    (he₂ : (e 0).val.val.1 = t₂ ∧ (e 1).val.val.1 = t₂ ∧ (e 2).val.val.1 = t₂)
    (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (ℓ : Fin 4 → Fin m)
    (hℓ : ∀ i, ∃ hh : E(combinatorialType M.graph), h.edgeOver (e i).val.val ∈ hh.val ∧
      L.source hh = ℓ i)
    (σ : Shape) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧ ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ W4.edgesAt t u = {t₂} ∧
        N.HasPictureVia f A (picture e ℓ (L.source h₁) σ) := by
  classical
  -- `A = [w₀, i₀]`, the vertex of Lemma 5.1; no relabelling is needed
  obtain ⟨A', hAW, -, -, hA'B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A' := by
    by_contra hne
    have := (hA'B A hne).1
    omega
  rcases A with ⟨⟨x, c⟩, hAmem⟩
  change x = contractVertex {t.val} u at hAW
  subst hAW
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  exact exists_member_of_copy L huv hM h hg hH hw hA e he₂ h₁ hh₁ ℓ hℓ σ (Iso.refl M₀)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

end T2

end V2

end GluingDatum

end DV19
