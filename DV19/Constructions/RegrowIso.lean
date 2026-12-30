/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.NormalForm
public import DV19.Gluing.SingletonBranch

/-!
# Isomorphisms of regrown gluing datums

DV19, §6.7, for the uniqueness of the members of `P*(M₀)` (Lemma 83, the U rows). Two gluing
datums `D₁`, `D₂` on `T₀.regrow w S` that agree off `w` with `M₁`, `M₂` on `T₀`, where `ψ : M₁ ≅
M₂` lies over the identity of `T₀`, are isomorphic as soon as one finds permutations `ρ_u`,
`ρ_v`, `ρ_t` of the sheets over the new cells and, for each edge `e` at `w`, a permutation `τ_e`
keeping every relation of `M₂` beyond `e`, compatible at the incidences of the new cells
(`DV19.GluingDatum.nonempty_iso_of_regrow`). The isomorphism is `ρ` over the new cells and `τ_e ∘
ψ` beyond `e` (gluing-level architecture, step N2).

* `Graph.eq_of_beyond_of_beyond` (ForMathlib/Graph/Beyond): in a forest, a vertex lies beyond at
  most one edge at `w`.
* `DV19.GluingDatum.branchPermAt`, `DV19.GluingDatum.branchPermEdge`: `τ_e` over the cells beyond
  the edge `e` at `w`, the identity elsewhere.
* `DV19.GluingDatum.gluePerm`: a permutation glued class by class.
* `DV19.GluingDatum.exists_iso_of_regrow`: the assembly of the isomorphism, with its edge
  permutations; `DV19.GluingDatum.nonempty_iso_of_regrow`.
* `DV19.GluingDatum.isDanglingEdge_of_beyond`,
  `DV19.GluingDatum.branchPermEdge_apply_of_not_isDanglingEdge`: moves of dangling sheets fix the
  non-dangling edges.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β}

variable {d : ℕ}

open scoped Classical in
/-- The permutation `τ_e` over a vertex `z` of `T` beyond the edge `e` at `w`; the identity if `z`
lies beyond no edge at `w`. -/
noncomputable def branchPermAt (T : Graph α β) (w : α) (τ : E(T) → Equiv.Perm (Fin d)) (z : α) :
    Equiv.Perm (Fin d) :=
  if h : ∃ e : E(T), ∃ y, T.IsLink e.val w y ∧ Beyond T e.val y z then τ h.choose else 1

open scoped Classical in
/-- The permutation `τ_e` over an edge `b` of `T` with an end beyond the edge `e` at `w` (`b = e`
included); the identity otherwise. -/
noncomputable def branchPermEdge (T : Graph α β) (w : α) (τ : E(T) → Equiv.Perm (Fin d))
    (b : β) : Equiv.Perm (Fin d) :=
  if h : ∃ e : E(T), ∃ y z, T.IsLink e.val w y ∧ T.Inc b z ∧ Beyond T e.val y z then
    τ h.choose else 1

theorem branchPermAt_eq (hT : T.IsForest) {w : α} (τ : E(T) → Equiv.Perm (Fin d)) {e : E(T)}
    {y z : α} (hl : T.IsLink e.val w y) (hz : Beyond T e.val y z) :
    branchPermAt T w τ z = τ e := by
  have h : ∃ e : E(T), ∃ y, T.IsLink e.val w y ∧ Beyond T e.val y z := ⟨e, y, hl, hz⟩
  rw [branchPermAt, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨y', hl', hz'⟩ := h.choose_spec
  rw [Subtype.ext (eq_of_beyond_of_beyond hT hl' hl hz' hz)]

theorem branchPermAt_eq_one {w : α} (τ : E(T) → Equiv.Perm (Fin d)) {z : α}
    (h : ¬ ∃ e : E(T), ∃ y, T.IsLink e.val w y ∧ Beyond T e.val y z) :
    branchPermAt T w τ z = 1 := by
  rw [branchPermAt, dite_eq_right_of_eq_false (eq_false h)]

theorem branchPermEdge_eq (hT : T.IsForest) {w : α} (τ : E(T) → Equiv.Perm (Fin d)) {e : E(T)}
    {y a : α} {b : β} (hl : T.IsLink e.val w y) (hba : T.Inc b a) (ha : a ≠ w)
    (hz : Beyond T e.val y a) : branchPermEdge T w τ b = τ e := by
  have h : ∃ e : E(T), ∃ y z, T.IsLink e.val w y ∧ T.Inc b z ∧ Beyond T e.val y z :=
    ⟨e, y, a, hl, hba, hz⟩
  rw [branchPermEdge, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨y', z', hl', hbz', hz'⟩ := h.choose_spec
  rw [Subtype.ext (eq_of_beyond_of_beyond hT hl' hl
    (beyond_of_inc_of_beyond hl' hba ha hbz' hz') hz)]

/-- Over the cells beyond `e = wy`, `branchPermEdge` agrees with `branchPermAt`. -/
theorem branchPermEdge_eq_branchPermAt (hT : T.IsForest) {w : α} (τ : E(T) → Equiv.Perm (Fin d))
    {b : β} {a : α} (hba : T.Inc b a) (ha : a ≠ w) :
    branchPermEdge T w τ b = branchPermAt T w τ a := by
  by_cases h : ∃ e : E(T), ∃ y, T.IsLink e.val w y ∧ Beyond T e.val y a
  · obtain ⟨e, y, hl, hz⟩ := h
    rw [branchPermEdge_eq hT τ hl hba ha hz, branchPermAt_eq hT τ hl hz]
  · have h' : ¬ ∃ e : E(T), ∃ y z, T.IsLink e.val w y ∧ T.Inc b z ∧ Beyond T e.val y z := by
      rintro ⟨e, y, z, hl, hbz, hz⟩
      exact h ⟨e, y, hl, beyond_of_inc_of_beyond hl hba ha hbz hz⟩
    rw [branchPermAt_eq_one τ h, branchPermEdge, dite_eq_right_of_eq_false (eq_false h')]

/-- Gluing permutations class by class: if `σ j` depends only on the class of `j` under
`r'` pulled back along `π`, and `σ j` keeps `j` in the class of `π j`, then `j ↦ σ j j` is a
permutation. -/
noncomputable def gluePerm (r' : Setoid (Fin d)) (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin d)) (hσ : ∀ j k, r' (π j) (π k) → σ j = σ k)
    (hcl : ∀ j, r' (π j) (σ j j)) : Equiv.Perm (Fin d) :=
  Equiv.ofBijective (fun j ↦ σ j j) (Finite.injective_iff_bijective.mp fun j k hjk ↦ by
    have hjk' : r' (π j) (π k) := r'.iseqv.trans (hcl j)
      (r'.iseqv.trans (by rw [show σ j j = σ k k from hjk]) (r'.iseqv.symm (hcl k)))
    have h := hσ j k hjk'
    exact (σ j).injective (by rw [show σ j k = σ k k by rw [h]]; exact hjk))

theorem gluePerm_apply (r' : Setoid (Fin d)) (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin d)) (hσ) (hcl) (j : Fin d) :
    gluePerm r' π σ hσ hcl j = σ j j := rfl

/-- An isomorphism over the identity of the tree keeps the sheets together at each incidence:
`π_v(j)` and `π_t(j)` lie in one class of `∼'_v`. -/
theorem Iso.vertexRel_vertexPerm_edgePerm {M₁ M₂ : GluingDatum T d} (ψ : M₁.Iso M₂)
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e) (v : V(T))
    (t : E(T)) (h : T.Inc t.val v.val) (j : Fin d) :
    M₂.vertexRel v (ψ.vertexPerm v j) (ψ.edgePerm t j) := by
  have := (ψ.subset_iff v t h j j).mp ((M₁.setOf_edgeRel_subset_iff h j j).mpr
    ((M₁.vertexRel v).iseqv.refl j))
  rw [hψv, hψe] at this
  exact (M₂.setOf_edgeRel_subset_iff h _ _).mp this

section Assembly

variable [T.Loopless] {w : α} (hw : w ∈ V(T)) {S : Set β}

/-- The vertex `u = some w` of `T.regrow w S`. -/
abbrev regrowU : V(T.regrow w S) := ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩

/-- The vertex `v = none` of `T.regrow w S`. -/
abbrev regrowV : V(T.regrow w S) := ⟨none, Graph.none_mem_vertexSet_regrow⟩

/-- The new edge `t₁ = none` of `T.regrow w S`. -/
abbrev regrowT : E(T.regrow w S) := ⟨none, Graph.none_mem_edgeSet_regrow hw⟩

/-- DV19, §6.7 (uniqueness of members): two gluing datums `D₁`, `D₂` on `T.regrow w S` that agree
off `w` with `M₁`, `M₂` on `T` are isomorphic, given an isomorphism `ψ : M₁ ≅ M₂` over the
identity of `T`, permutations `ρ_u`, `ρ_v`, `ρ_t` over the new cells that carry the relations of
`D₁` to those of `D₂`, and for each edge `e` at `w` a permutation `τ_e` that keeps every relation
of `M₂` beyond `e`, such that at each incidence of a new cell the sheets stay together:
`ρ_u(j) ∼ τ_e(ψ_e(j))` over `u` for `e ∈ S`, the same over `v` for `e ∉ S`, and `ρ_t(j)` with
`ρ_u(j)` over `u` and with `ρ_v(j)` over `v`. The isomorphism is `ρ` over the new cells and
`τ_e ∘ ψ` beyond `e`. -/
theorem exists_iso_of_regrow (hT : T.IsForest) {M₁ M₂ : GluingDatum T d} (ψ : M₁.Iso M₂)
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e)
    {D₁ D₂ : GluingDatum (T.regrow w S) d}
    (hD₁v : ∀ z : V(T), z.val ≠ w →
      D₁.vertexRel ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ = M₁.vertexRel z)
    (hD₂v : ∀ z : V(T), z.val ≠ w →
      D₂.vertexRel ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ = M₂.vertexRel z)
    (hD₁e : ∀ s : E(T),
      D₁.edgeRel ⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩ = M₁.edgeRel s)
    (hD₂e : ∀ s : E(T),
      D₂.edgeRel ⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩ = M₂.edgeRel s)
    (τ : E(T) → Equiv.Perm (Fin d))
    (hτv : ∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ z : V(T), Beyond T e.val y z.val →
      (M₂.vertexRel z).comap (τ e) = M₂.vertexRel z)
    (hτe : ∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ (s : E(T)) (z : V(T)),
      T.Inc s.val z.val → Beyond T e.val y z.val → (M₂.edgeRel s).comap (τ e) = M₂.edgeRel s)
    (ρu ρv ρt : Equiv.Perm (Fin d))
    (hρu : ∀ i j, D₁.vertexRel (regrowU hw) i j ↔ D₂.vertexRel (regrowU hw) (ρu i) (ρu j))
    (hρv : ∀ i j, D₁.vertexRel regrowV i j ↔ D₂.vertexRel regrowV (ρv i) (ρv j))
    (hρt : ∀ i j, D₁.edgeRel (regrowT hw) i j ↔ D₂.edgeRel (regrowT hw) (ρt i) (ρt j))
    (hSu : ∀ e : E(T), T.Inc e.val w → e.val ∈ S → ∀ j,
      D₂.vertexRel (regrowU hw) (ρu j) (τ e (ψ.edgePerm e j)))
    (hSv : ∀ e : E(T), T.Inc e.val w → e.val ∉ S → ∀ j,
      D₂.vertexRel regrowV (ρv j) (τ e (ψ.edgePerm e j)))
    (htu : ∀ j, D₂.vertexRel (regrowU hw) (ρu j) (ρt j))
    (htv : ∀ j, D₂.vertexRel regrowV (ρv j) (ρt j)) :
    ∃ φ : D₁.Iso D₂, (∀ e, φ.tree.edgeEquiv e = e) ∧
      ∀ (b : β) (hb : some b ∈ E(T.regrow w S)) (k : Fin d),
        φ.edgePerm ⟨some b, hb⟩ k =
          branchPermEdge T w τ b (ψ.edgePerm ⟨b, (some_mem_edgeSet_regrow hw).mp hb⟩ k) := by
  classical
  -- `ψ` keeps the sheets together at each incidence of `T`.
  have hψinc := ψ.vertexRel_vertexPerm_edgePerm hψv hψe
  let πv : V(T.regrow w S) → Equiv.Perm (Fin d) := fun c ↦
    match c with
    | ⟨none, _⟩ => ρv
    | ⟨some a, h⟩ => if a = w then ρu else
        branchPermAt T w τ a * ψ.vertexPerm ⟨a, some_mem_vertexSet_regrow.mp h⟩
  let πe : E(T.regrow w S) → Equiv.Perm (Fin d) := fun c ↦
    match c with
    | ⟨none, _⟩ => ρt
    | ⟨some b, h⟩ => branchPermEdge T w τ b * ψ.edgePerm ⟨b, (some_mem_edgeSet_regrow hw).mp h⟩
  refine ⟨Iso.ofPerms D₁ D₂ πv πe ?_ ?_ ?_, fun e ↦ ?_, fun _ _ _ ↦ rfl⟩
  rotate_left 3
  · change (Graph.Iso.refl _).edgeEquiv e = e
    rw [Graph.Iso.refl_edgeEquiv, Equiv.refl_apply]
  · rintro ⟨_ | a, ha⟩ i j
    · exact hρv i j
    · by_cases haw : a = w
      · subst haw
        simp only [πv, ↓reduceIte]
        exact hρu i j
      · have haV : a ∈ V(T) := some_mem_vertexSet_regrow.mp ha
        simp only [πv, haw, ↓reduceIte, Equiv.Perm.mul_apply]
        rw [hD₁v ⟨a, haV⟩ haw, hD₂v ⟨a, haV⟩ haw, ψ.vertexRel_iff, hψv]
        by_cases hb : ∃ e : E(T), ∃ y, T.IsLink e.val w y ∧ Beyond T e.val y a
        · obtain ⟨e, y, hl, hz⟩ := hb
          rw [branchPermAt_eq hT τ hl hz, ← Setoid.comap_rel (τ e) (M₂.vertexRel _),
            hτv e y hl ⟨a, haV⟩ hz]
        · rw [branchPermAt_eq_one τ hb]
          rfl
  · rintro ⟨_ | b, hb⟩ i j
    · exact hρt i j
    · have hbE : b ∈ E(T) := (some_mem_edgeSet_regrow hw).mp hb
      simp only [πe, Equiv.Perm.mul_apply]
      rw [hD₁e ⟨b, hbE⟩, hD₂e ⟨b, hbE⟩, ψ.edgeRel_iff, hψe]
      by_cases hbr : ∃ e : E(T), ∃ y z, T.IsLink e.val w y ∧ T.Inc b z ∧ Beyond T e.val y z
      · have hspec := hbr.choose_spec
        obtain ⟨y, z, hl, hbz, hz⟩ := hspec
        have hpe : branchPermEdge T w τ b = τ hbr.choose := by
          rw [branchPermEdge, dite_eq_left_of_eq_true (eq_true hbr)]
        rw [hpe, ← Setoid.comap_rel (τ hbr.choose) (M₂.edgeRel _),
          hτe _ y hl ⟨b, hbE⟩ ⟨z, hbz.vertex_mem⟩ hbz hz]
      · rw [branchPermEdge, dite_eq_right_of_eq_false (eq_false hbr)]
        rfl
  · rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ hinc j
    · exact htv j
    · obtain ⟨hbw, hbS⟩ := regrow_inc_some_none.mp hinc
      have hbE : b ∈ E(T) := (some_mem_edgeSet_regrow hw).mp hb
      obtain ⟨y, hl⟩ := hbw
      simp only [πv, πe, Equiv.Perm.mul_apply]
      rw [branchPermEdge_eq (e := ⟨b, hbE⟩) hT τ hl hl.inc_right hl.ne.symm
        (beyond_self hl.right_mem)]
      exact hSv ⟨b, hbE⟩ hl.inc_left hbS j
    · obtain ⟨-, haw | haw⟩ := regrow_inc_none.mp hinc
      · cases haw
        simp only [πv, πe, ↓reduceIte]
        exact htu j
      · cases haw
    · obtain ⟨hba, hS⟩ := regrow_inc_some_some.mp hinc
      have hbE : b ∈ E(T) := (some_mem_edgeSet_regrow hw).mp hb
      have haV : a ∈ V(T) := some_mem_vertexSet_regrow.mp ha
      by_cases haw : a = w
      · subst haw
        obtain ⟨y, hl⟩ := hba
        simp only [πv, πe, ↓reduceIte, Equiv.Perm.mul_apply]
        rw [branchPermEdge_eq (e := ⟨b, hbE⟩) hT τ hl hl.inc_right hl.ne.symm
          (beyond_self hl.right_mem)]
        exact hSu ⟨b, hbE⟩ hl.inc_left (hS rfl) j
      · simp only [πv, πe, haw, ↓reduceIte, Equiv.Perm.mul_apply]
        rw [hD₂v ⟨a, haV⟩ haw, branchPermEdge_eq_branchPermAt hT τ hba haw]
        have h0 := hψinc ⟨a, haV⟩ ⟨b, hbE⟩ hba j
        by_cases hbr : ∃ e : E(T), ∃ y, T.IsLink e.val w y ∧ Beyond T e.val y a
        · obtain ⟨e, y, hl, hz⟩ := hbr
          rw [branchPermAt_eq hT τ hl hz, ← Setoid.comap_rel (τ e) (M₂.vertexRel _),
            hτv e y hl ⟨a, haV⟩ hz]
          exact h0
        · rw [branchPermAt_eq_one τ hbr]
          exact h0

/-- `nonempty_iso_of_regrow`: the assembly of `exists_iso_of_regrow`, forgetting the
permutations. -/
theorem nonempty_iso_of_regrow (hT : T.IsForest) {M₁ M₂ : GluingDatum T d} (ψ : M₁.Iso M₂)
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e)
    {D₁ D₂ : GluingDatum (T.regrow w S) d}
    (hD₁v : ∀ z : V(T), z.val ≠ w →
      D₁.vertexRel ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ = M₁.vertexRel z)
    (hD₂v : ∀ z : V(T), z.val ≠ w →
      D₂.vertexRel ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ = M₂.vertexRel z)
    (hD₁e : ∀ s : E(T),
      D₁.edgeRel ⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩ = M₁.edgeRel s)
    (hD₂e : ∀ s : E(T),
      D₂.edgeRel ⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩ = M₂.edgeRel s)
    (τ : E(T) → Equiv.Perm (Fin d))
    (hτv : ∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ z : V(T), Beyond T e.val y z.val →
      (M₂.vertexRel z).comap (τ e) = M₂.vertexRel z)
    (hτe : ∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ (s : E(T)) (z : V(T)),
      T.Inc s.val z.val → Beyond T e.val y z.val → (M₂.edgeRel s).comap (τ e) = M₂.edgeRel s)
    (ρu ρv ρt : Equiv.Perm (Fin d))
    (hρu : ∀ i j, D₁.vertexRel (regrowU hw) i j ↔ D₂.vertexRel (regrowU hw) (ρu i) (ρu j))
    (hρv : ∀ i j, D₁.vertexRel regrowV i j ↔ D₂.vertexRel regrowV (ρv i) (ρv j))
    (hρt : ∀ i j, D₁.edgeRel (regrowT hw) i j ↔ D₂.edgeRel (regrowT hw) (ρt i) (ρt j))
    (hSu : ∀ e : E(T), T.Inc e.val w → e.val ∈ S → ∀ j,
      D₂.vertexRel (regrowU hw) (ρu j) (τ e (ψ.edgePerm e j)))
    (hSv : ∀ e : E(T), T.Inc e.val w → e.val ∉ S → ∀ j,
      D₂.vertexRel regrowV (ρv j) (τ e (ψ.edgePerm e j)))
    (htu : ∀ j, D₂.vertexRel (regrowU hw) (ρu j) (ρt j))
    (htv : ∀ j, D₂.vertexRel regrowV (ρv j) (ρt j)) :
    Nonempty (D₁.Iso D₂) :=
  let ⟨φ, _⟩ := exists_iso_of_regrow hw hT ψ hψv hψe hD₁v hD₂v hD₁e hD₂e τ hτv hτe ρu ρv ρt hρu hρv
    hρt hSu hSv htu htv
  ⟨φ⟩

omit [T.Loopless] in
/-- Beyond a dangling edge `[t, k]`, `t = wy`, whose end `[w, k]` is not dangling, every edge
`[e, k]` with an end beyond `t` is dangling. -/
theorem isDanglingEdge_of_beyond (M : GluingDatum T d) {t : E(T)} {w' y : V(T)}
    (hwy : T.IsLink t.val w'.val y.val) {k : Fin d}
    (hd : M.graph.IsDanglingEdge ⟨t, Quotient.mk _ k⟩)
    (hw' : ¬ M.graph.IsDanglingVertex ⟨w', Quotient.mk _ k⟩) {e : E(T)} {x : V(T)}
    (he : T.Inc e.val x.val) (hx : Beyond T t.val y.val x.val) :
    M.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  obtain ⟨K, hK, hmem⟩ := M.exists_isTree_mem_of_isDanglingEdge hwy hd hw'
  have hdx := isDanglingVertex_of_mem_vertexSet_isTree M.connected_graph hd (M.isLink_mk hwy k)
    hK (hmem x hx)
  obtain ⟨z, hz⟩ := he
  exact hdx.2 _ (M.isLink_mk (t := e) (w := ⟨z, hz.right_mem⟩) hz k).inc_left

omit [T.Loopless] in
/-- The moves `τ_e` that move only dangling sheets `[e, k]` with `[w, k]` not dangling fix every
sheet `m` of an edge `b` with `[b, m]` not dangling. -/
theorem branchPermEdge_apply_of_not_isDanglingEdge {M : GluingDatum T d}
    {τ : E(T) → Equiv.Perm (Fin d)}
    (hmoved : ∀ (e : E(T)) k, τ e k ≠ k →
      M.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
        ¬ M.graph.IsDanglingVertex ⟨⟨w, hw⟩, Quotient.mk _ k⟩)
    (b : E(T)) {m : Fin d} (hnd : ¬ M.graph.IsDanglingEdge ⟨b, Quotient.mk _ m⟩) :
    branchPermEdge T w τ b.val m = m := by
  classical
  unfold branchPermEdge
  split_ifs with h
  · by_contra hm
    obtain ⟨hd, hwd⟩ := hmoved _ m hm
    obtain ⟨y, z, hl, hbz, hz⟩ := h.choose_spec
    exact hnd (isDanglingEdge_of_beyond M (w' := ⟨w, hw⟩) (y := ⟨y, hl.right_mem⟩) hl hd hwd
      (x := ⟨z, hbz.vertex_mem⟩) hbz hz)
  · rfl

end Assembly

end GluingDatum

end DV19
