/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Gluing.Quotient
public import DV19.Morphism.Iso
public import DV19.ForMathlib.Graph.DeleteVertex
public import DV19.ForMathlib.Graph.Leaf
public import DV19.Background.CombinatorialType
public import DV19.ForMathlib.Finsum

/-!
# From a DT-morphism to a gluing datum (Construction 43)

DV19, Construction 43 and Lemma 46 (surjectivity): a degree-`d` DT-morphism `φ : G → T` from a
finite connected graph to a finite tree is isomorphic to `φ_M` for a gluing datum `M` with base
tree `T`. The paper: "Choose a leaf `v` of `T` and a map `χ_v` … such that `|χ_v(A)| = m_φ(A)` and
`im(χ_v)` is a partition of `[d]`; … for every pair of incident elements … `χ_{x'}(X') ⊂ χ_x(X)`",
walking around `T`, "possible since `φ` satisfies the balancing condition".

Here the maps `χ` are *sheet labellings*: over each vertex `v` of `T` an equivalence
`ψV v : [d] ≃ Σ_{A ∈ φ⁻¹(v)} [m(A)]`, over each edge `t` an equivalence
`ψE t : [d] ≃ Σ_{e ∈ φ⁻¹(t)} [m(e)]`, such that the block of each edge lies in the block of its end,
at both ends. At one edge, balancing gives the matching (`DV19.DTMorphism.exists_sheetEquiv`);
along the tree, leaf by leaf (`DV19.DTMorphism.exists_sheets_of_le`). The gluing relations are
the kernels of the block maps (`DV19.DTMorphism.sheetDatum`): refinement is the block condition,
connectedness comes from `G` (`DV19.DTMorphism.sheet_connectedness`), and the RH-condition is that
of `φ`, since inside the block of `A` the classes of `∼_t` are the edges at `A` above `t`
(`DV19.DTMorphism.sheet_rh`). A class goes to the vertex or edge owning its block
(`DV19.DTMorphism.nonempty_iso_sheetDatum`).

Not in Mathlib or Tau Ceti (gluing datums are DV19's, Gluing/Basic).

## Main definitions

* `DV19.DTMorphism.sheetDatum`.

## Main statements

* `DV19.DTMorphism.exists_sheets_of_le`, `DV19.DTMorphism.nonempty_iso_sheetDatum`; Lemma 46 is
  `DV19.DTMorphism.exists_gluingDatum_iso` (Gluing/Iso).
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]
  (φ : DTMorphism G T)

/-- An edge of `G` has exactly one end above each end `u` of its image. -/
theorem existsUnique_end (e : E(G)) {u : V(T)} (hu : T.Inc (φ.edgeMap e).val u.val) :
    ∃! A : V(G), G.Inc e.val A.val ∧ φ.vertexMap A = u := by
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet e.prop
  have hl := φ.map_isLink (e := e) (x := ⟨x, hxy.left_mem⟩) (y := ⟨y, hxy.right_mem⟩) hxy
  have hne : (φ.vertexMap ⟨x, hxy.left_mem⟩).val ≠ (φ.vertexMap ⟨y, hxy.right_mem⟩).val :=
    fun h ↦ T.not_isLoopAt _ _ (h ▸ hl : T.IsLink _ _ _)
  have key : ∀ A : V(G), G.Inc e.val A.val → A = ⟨x, hxy.left_mem⟩ ∨ A = ⟨y, hxy.right_mem⟩ :=
    fun A hA ↦ (hA.eq_or_eq_of_isLink hxy).imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)
  rcases hu.eq_or_eq_of_isLink hl with h | h
  · refine ⟨⟨x, hxy.left_mem⟩, ⟨hxy.inc_left, Subtype.ext h.symm⟩, ?_⟩
    rintro A ⟨hAe, hAu⟩
    rcases key A hAe with rfl | rfl
    · rfl
    · exact absurd (h.symm.trans (congrArg Subtype.val hAu).symm) hne
  · refine ⟨⟨y, hxy.right_mem⟩, ⟨hxy.inc_right, Subtype.ext h.symm⟩, ?_⟩
    rintro A ⟨hAe, hAu⟩
    rcases key A hAe with rfl | rfl
    · exact absurd ((congrArg Subtype.val hAu).trans h) hne
    · rfl

/-- The end of the edge `e` above an end `u` of its image. -/
noncomputable def endAbove (e : E(G)) {u : V(T)} (hu : T.Inc (φ.edgeMap e).val u.val) : V(G) :=
  (φ.existsUnique_end e hu).choose

theorem endAbove_spec (e : E(G)) {u : V(T)} (hu : T.Inc (φ.edgeMap e).val u.val) :
    G.Inc e.val (φ.endAbove e hu).val ∧ φ.vertexMap (φ.endAbove e hu) = u :=
  (φ.existsUnique_end e hu).choose_spec.1

theorem endAbove_eq (e : E(G)) {u : V(T)} (hu : T.Inc (φ.edgeMap e).val u.val) {A : V(G)}
    (hA : G.Inc e.val A.val) (hAu : φ.vertexMap A = u) : φ.endAbove e hu = A :=
  ((φ.existsUnique_end e hu).choose_spec.2 A ⟨hA, hAu⟩).symm

variable [Finite V(G)] [Finite E(G)]

open scoped Classical in
/-- DV19, Construction 43, step (3), at one edge `t` and one of its ends `u`: the sheets above `t`
(the index-`m(e)` blocks of the edges `e` above `t`) match the sheets above `u` (the blocks of the
vertices `A` above `u`), each edge block going into the block of its end above `u`. This is the
balancing condition: the blocks of the edges at `A` above `t` add up to `m(A)`. -/
theorem exists_sheetEquiv (t : E(T)) {u : V(T)} (hu : T.Inc t.val u.val) :
    ∃ ε : (Σ e : {e : E(G) // φ.edgeMap e = t}, Fin (φ.edgeIndex e.val)) ≃
        Σ A : {A : V(G) // φ.vertexMap A = u}, Fin (φ.vertexIndex A.val),
      ∀ x, G.Inc x.1.val.val (ε x).1.val.val := by
  have : Fintype E(G) := Fintype.ofFinite _
  have : Fintype V(G) := Fintype.ofFinite _
  have hu' : ∀ e : {e : E(G) // φ.edgeMap e = t}, T.Inc (φ.edgeMap e.val).val u.val :=
    fun e ↦ by rw [e.prop]; exact hu
  set f : (Σ e : {e : E(G) // φ.edgeMap e = t}, Fin (φ.edgeIndex e.val)) →
      {A : V(G) // φ.vertexMap A = u} :=
    fun x ↦ ⟨φ.endAbove x.1.val (hu' x.1), (φ.endAbove_spec x.1.val (hu' x.1)).2⟩ with hf
  have hiff : ∀ (A : {A : V(G) // φ.vertexMap A = u}) (x : Σ e : {e : E(G) // φ.edgeMap e = t},
      Fin (φ.edgeIndex e.val)), f x = A ↔ G.Inc x.1.val.val A.val.val := fun A x ↦
    ⟨fun h ↦ h ▸ (φ.endAbove_spec x.1.val (hu' x.1)).1, fun h ↦
      Subtype.ext (φ.endAbove_eq x.1.val (hu' x.1) h A.prop)⟩
  have hcard : ∀ A : {A : V(G) // φ.vertexMap A = u},
      Fintype.card {x // f x = A} = Fintype.card {y : Σ A : {A : V(G) // φ.vertexMap A = u},
        Fin (φ.vertexIndex A.val) // y.1 = A} := by
    intro A
    rw [Fintype.card_congr (Equiv.sigmaSubtype A), Fintype.card_fin,
      Fintype.card_congr (Equiv.subtypeEquivRight (hiff A)),
      Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun e : {e : E(G) // φ.edgeMap e = t} ↦
        Fin (φ.edgeIndex e.val)) (fun e ↦ G.Inc e.val.val A.val.val)), Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [φ.balancing A.val t (by rw [A.prop]; exact hu), ← finsum_subtype_eq_finsum_cond,
      finsum_eq_sum_of_fintype]
    exact Fintype.sum_equiv
      { toFun := fun e ↦ ⟨e.val.val, e.prop, e.val.prop⟩
        invFun := fun e ↦ ⟨⟨e.val, e.prop.2⟩, e.prop.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
  refine ⟨Equiv.ofFiberEquiv (f := f) (g := Sigma.fst) fun A ↦ Fintype.equivOfCardEq (hcard A),
    fun x ↦ ?_⟩
  have hmap := Equiv.ofFiberEquiv_map (f := f) (g := Sigma.fst)
    (fun A ↦ Fintype.equivOfCardEq (hcard A)) x
  rw [hmap]
  exact (φ.endAbove_spec x.1.val (hu' x.1)).1

open scoped Classical in
/-- DV19, Construction 43: the sheets of a degree-`d` DT-morphism over a tree. Over each vertex
`v` of `T`, `ψV v` cuts `[d]` into blocks of sizes `m(A)` for the vertices `A` above `v`; over each
edge `t`, `ψE t` cuts it into blocks of sizes `m(e)` for the edges `e` above `t`; and each edge
block lies in the block of its end, at both ends. Built leaf by leaf (`exists_sheetEquiv`): here
for every connected subforest `K` of `T`, by induction on its number of vertices. -/
theorem exists_sheets_of_le [Finite V(T)] [Finite E(T)] {d : ℕ} (hd : φ.HasDegree d)
    (n : ℕ) (K : Graph α' β') (hKT : K ≤ T) (hKf : K.IsForest) (hKc : K.Connected)
    (hn : V(K).ncard = n) :
    ∃ (ψV : ∀ v : V(T), Fin d ≃ Σ A : {A : V(G) // φ.vertexMap A = v}, Fin (φ.vertexIndex A.val))
      (ψE : ∀ t : E(T), Fin d ≃ Σ e : {e : E(G) // φ.edgeMap e = t}, Fin (φ.edgeIndex e.val)),
      ∀ (t : E(T)) (u w : V(T)), K.IsLink t.val u.val w.val → ∀ i,
        G.Inc (ψE t i).1.val.val (ψV u i).1.val.val := by
  have : Fintype E(G) := Fintype.ofFinite _
  have : Fintype V(G) := Fintype.ofFinite _
  -- some sheets over each vertex and each edge
  have hV0 : ∀ v : V(T), Nonempty (Fin d ≃
      Σ A : {A : V(G) // φ.vertexMap A = v}, Fin (φ.vertexIndex A.val)) := fun v ↦ by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [← hd v, degreeAt, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  have hE0 : ∀ t : E(T), Nonempty (Fin d ≃
      Σ e : {e : E(G) // φ.edgeMap e = t}, Fin (φ.edgeIndex e.val)) := fun t ↦ by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet t.prop
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [← hd ⟨a, hab.left_mem⟩, φ.degreeAt_eq_finsum_edgeIndex (w := ⟨b, hab.right_mem⟩) hab,
      ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  induction n using Nat.strong_induction_on generalizing K with
  | _ n ih =>
  have : Finite V(K) := ((Set.toFinite V(T)).subset hKT.vertexSet_mono).to_subtype
  have : Finite E(K) := ((Set.toFinite E(T)).subset hKT.edgeSet_mono).to_subtype
  by_cases hE : E(K).Nonempty
  swap
  · refine ⟨fun v ↦ (hV0 v).some, fun t ↦ (hE0 t).some, fun t u w h ↦ absurd ⟨t.val, h.edge_mem⟩ hE⟩
  -- a leaf `x` of `K`, with its edge `f` to `z`
  obtain ⟨f, x, z, hfxz, hxz, huniq⟩ := hKf.exists_leaf hE
  have hinc : K.incidenceSet x = {f} := by
    ext g
    exact ⟨fun hg ↦ huniq g hg, fun hg ↦ hg ▸ hfxz.inc_left⟩
  set K' := K.deleteVerts {x} with hK'
  have hK'K : K' ≤ K := deleteVerts_le
  have hK'c : K'.Connected := hKc.deleteVerts_leaf hinc hfxz (Ne.symm hxz)
  have hK'n : V(K').ncard < n := by
    rw [← hn, hK', vertexSet_deleteVerts]
    exact Set.ncard_sdiff_singleton_lt_of_mem hfxz.left_mem (Set.toFinite _)
  obtain ⟨ψV, ψE, hψ⟩ := ih _ hK'n K' (hK'K.trans hKT) (hKf.anti hK'K) hK'c rfl
  -- extend across `f`
  have hfT : T.IsLink f x z := hKT.isLink_mono hfxz
  set t₀ : E(T) := ⟨f, hfT.edge_mem⟩
  set x₀ : V(T) := ⟨x, hfT.left_mem⟩
  set z₀ : V(T) := ⟨z, hfT.right_mem⟩
  obtain ⟨εz, hεz⟩ := φ.exists_sheetEquiv t₀ (u := z₀) hfT.inc_right
  obtain ⟨εx, hεx⟩ := φ.exists_sheetEquiv t₀ (u := x₀) hfT.inc_left
  have hzx : z₀ ≠ x₀ := fun h ↦ hxz (congrArg Subtype.val h).symm
  refine ⟨Function.update ψV x₀ (((ψV z₀).trans εz.symm).trans εx),
    Function.update ψE t₀ ((ψV z₀).trans εz.symm), fun t u w h i ↦ ?_⟩
  by_cases ht : t = t₀
  · subst ht
    rw [Function.update_self]
    rcases h.left_eq_or_eq hfxz with hu | hu
    · have hux : u = x₀ := Subtype.ext hu
      subst hux
      rw [Function.update_self]
      exact hεx _
    · have huz : u = z₀ := Subtype.ext hu
      subst huz
      rw [Function.update_of_ne hzx]
      have := hεz (εz.symm (ψV z₀ i))
      rwa [Equiv.apply_symm_apply] at this
  · rw [Function.update_of_ne ht]
    have hux : u ≠ x₀ := fun hux ↦ ht (Subtype.ext (huniq t.val (by
      have := h.inc_left; rw [hux] at this; exact this)))
    have hwx : w.val ≠ x := fun hwx ↦ ht (Subtype.ext (huniq t.val (by
      have := h.inc_right; rw [hwx] at this; exact this)))
    rw [Function.update_of_ne hux]
    refine hψ t u w ?_ i
    rw [hK', deleteVerts_isLink]
    exact ⟨h, fun hu ↦ hux (Subtype.ext hu), hwx⟩

omit [Finite V(G)] [Finite E(G)] in
/-- Two vertices of `G` above the same vertex of `T` and at the same edge are equal. -/
theorem eq_of_inc_of_vertexMap_eq {e : E(G)} {A A' : V(G)} (hA : G.Inc e.val A.val)
    (hA' : G.Inc e.val A'.val) (h : φ.vertexMap A = φ.vertexMap A') : A = A' := by
  obtain ⟨y, hy⟩ := hA
  have hu : T.Inc (φ.edgeMap e).val (φ.vertexMap A).val :=
    (φ.map_isLink (e := e) (x := A) (y := ⟨y, hy.right_mem⟩) hy).inc_left
  exact (φ.existsUnique_end e hu).unique ⟨⟨y, hy⟩, rfl⟩ ⟨hA', h.symm⟩

section Sheets

variable {d : ℕ}
  {ψV : ∀ v : V(T), Fin d ≃ Σ A : {A : V(G) // φ.vertexMap A = v}, Fin (φ.vertexIndex A.val)}
  {ψE : ∀ t : E(T), Fin d ≃ Σ e : {e : E(G) // φ.edgeMap e = t}, Fin (φ.edgeIndex e.val)}

omit [Finite V(G)] [Finite E(G)] in
/-- Over an end `u` of `t`, the sheets in one edge block lie in one vertex block. -/
theorem sheet_vertex_eq
    (hψ : ∀ (t : E(T)) (u w : V(T)), T.IsLink t.val u.val w.val → ∀ i,
      G.Inc (ψE t i).1.val.val (ψV u i).1.val.val)
    {t : E(T)} {u : V(T)} (hu : T.Inc t.val u.val) {i j : Fin d}
    (hij : (ψE t i).1 = (ψE t j).1) : (ψV u i).1 = (ψV u j).1 := by
  obtain ⟨w, hw⟩ := hu
  have hi := hψ t u ⟨w, hw.right_mem⟩ hw i
  have hj := hψ t u ⟨w, hw.right_mem⟩ hw j
  rw [hij] at hi
  exact Subtype.ext (φ.eq_of_inc_of_vertexMap_eq hi hj
    (((ψV u i).1.prop).trans ((ψV u j).1.prop).symm))

omit [Finite V(G)] [Finite E(G)] in
/-- Every vertex `A` of `G` owns a sheet over `φ(A)`. -/
theorem exists_sheet_vertex (ψV : ∀ v : V(T), Fin d ≃ Σ A : {A : V(G) // φ.vertexMap A = v},
    Fin (φ.vertexIndex A.val)) (A : V(G)) :
    ∃ i, ∀ (w : V(T)) (h : φ.vertexMap A = w), (ψV w i).1 = ⟨A, h⟩ := by
  refine ⟨(ψV (φ.vertexMap A)).symm ⟨⟨A, rfl⟩, ⟨0, φ.vertexIndex_pos A⟩⟩, ?_⟩
  rintro w rfl
  simp

omit [Finite V(G)] [Finite E(G)] in
/-- Every edge `e` of `G` owns a sheet over `φ(e)`. -/
theorem exists_sheet_edge (ψE : ∀ t : E(T), Fin d ≃ Σ e : {e : E(G) // φ.edgeMap e = t},
    Fin (φ.edgeIndex e.val)) (e : E(G)) :
    ∃ i, ∀ (s : E(T)) (h : φ.edgeMap e = s), (ψE s i).1 = ⟨e, h⟩ := by
  refine ⟨(ψE (φ.edgeMap e)).symm ⟨⟨e, rfl⟩, ⟨0, φ.edgeIndex_pos e⟩⟩, ?_⟩
  rintro s rfl
  simp

omit [Finite V(G)] [Finite E(G)] in
/-- DV19, Construction 43: the gluing relations of the sheets are connected, since `G` is. -/
theorem sheet_connectedness
    (hψ : ∀ (t : E(T)) (u w : V(T)), T.IsLink t.val u.val w.val → ∀ i,
      G.Inc (ψE t i).1.val.val (ψV u i).1.val.val) (hG : G.Connected)
    (p q : (V(T) ⊕ E(T)) × Fin d) :
    Relation.EqvGen (GluingStep T (fun v ↦ Setoid.ker fun i ↦ (ψV v i).1)
      (fun t ↦ Setoid.ker fun i ↦ (ψE t i).1)) p q := by
  set R := Relation.EqvGen (GluingStep T (fun v ↦ Setoid.ker fun i ↦ (ψV v i).1)
      (fun t ↦ Setoid.ker fun i ↦ (ψE t i).1)) with hR
  choose iA hiA using φ.exists_sheet_vertex ψV
  choose ie hie using φ.exists_sheet_edge ψE
  -- a sheet over `v` is joined to the sheet chosen for its class
  have hv : ∀ v i, R (Sum.inl v, i) (Sum.inl (φ.vertexMap (ψV v i).1.val), iA (ψV v i).1.val) := by
    intro v i
    refine .rel _ _ ⟨((ψV v i).1.prop).symm, ?_⟩
    rw [Setoid.ker_def, hiA _ _ (ψV v i).1.prop]
  -- the two ends of an edge
  have hlink : ∀ (e : E(G)) (A B : V(G)), G.IsLink e.val A.val B.val →
      R (Sum.inl (φ.vertexMap A), iA A) (Sum.inl (φ.vertexMap B), iA B) := by
    intro e A B hAB
    have hT := φ.map_isLink (e := e) (x := A) (y := B) hAB
    set k := ie e
    have hk := hie e (φ.edgeMap e) rfl
    have hend : ∀ (C : V(G)) (u : V(T)), G.Inc e.val C.val → φ.vertexMap C = u →
        T.Inc (φ.edgeMap e).val u.val → (ψV u k).1.val = C := by
      rintro C u hC rfl ⟨w, hw⟩
      have h1 := hψ (φ.edgeMap e) (φ.vertexMap C) ⟨w, hw.right_mem⟩ hw k
      rw [hk] at h1
      exact φ.eq_of_inc_of_vertexMap_eq h1 hC (ψV _ k).1.prop
    have hA := hend A _ hAB.inc_left rfl hT.inc_left
    have hB := hend B _ hAB.inc_right rfl hT.inc_right
    have h1 := hv (φ.vertexMap A) k
    have h2 := hv (φ.vertexMap B) k
    rw [hA] at h1
    rw [hB] at h2
    exact .trans _ _ _ (.symm _ _ h1) (.trans _ _ _
      (.rel _ (Sum.inr (φ.edgeMap e), k) ⟨hT.inc_left, rfl⟩)
      (.trans _ _ _ (.rel (Sum.inr (φ.edgeMap e), k) (Sum.inl (φ.vertexMap B), k)
        ⟨hT.inc_right, rfl⟩) h2))
  -- all owners are joined, as `G` is connected
  obtain ⟨a₀, ha₀⟩ := hG.nonempty
  have hall : ∀ A : V(G), R (Sum.inl (φ.vertexMap ⟨a₀, ha₀⟩), iA ⟨a₀, ha₀⟩)
      (Sum.inl (φ.vertexMap A), iA A) := by
    intro A
    have hmem := (hG.reachable ha₀ A.prop).mem_of_forall_isLink (S := {a | ∃ h : a ∈ V(G),
      R (Sum.inl (φ.vertexMap ⟨a₀, ha₀⟩), iA ⟨a₀, ha₀⟩)
        (Sum.inl (φ.vertexMap ⟨a, h⟩), iA ⟨a, h⟩)}) ⟨ha₀, .refl _⟩
      fun e a b hab ⟨ha, hr⟩ ↦ ⟨hab.right_mem, .trans _ _ _ hr
        (hlink ⟨e, hab.edge_mem⟩ ⟨a, ha⟩ ⟨b, hab.right_mem⟩ hab)⟩
    obtain ⟨_, hr⟩ := hmem
    exact hr
  -- every point is joined to a chosen sheet
  have hpt : ∀ p : (V(T) ⊕ E(T)) × Fin d, ∃ A : V(G),
      R p (Sum.inl (φ.vertexMap A), iA A) := by
    rintro ⟨v | t, i⟩
    · exact ⟨_, hv v i⟩
    · obtain ⟨u, w, huw⟩ := exists_isLink_of_mem_edgeSet t.prop
      exact ⟨_, .trans _ _ _ (.rel _ (Sum.inl ⟨u, huw.left_mem⟩, i) ⟨huw.inc_left, rfl⟩)
        (hv _ i)⟩
  obtain ⟨A, hpA⟩ := hpt p
  obtain ⟨B, hqB⟩ := hpt q
  exact .trans _ _ _ hpA (.trans _ _ _ (.symm _ _ (hall A)) (.trans _ _ _ (hall B)
    (.symm _ _ hqB)))

open scoped Classical in
omit [Finite V(G)] [Finite E(G)] in
/-- Inside the block of `A` over `v`, the classes of `∼_t` (for `t` at `v`) are the edges of `G`
at `A` above `t`. -/
theorem ncard_sheet_classes [Fintype E(G)]
    (hψ : ∀ (t : E(T)) (u w : V(T)), T.IsLink t.val u.val w.val → ∀ i,
      G.Inc (ψE t i).1.val.val (ψV u i).1.val.val)
    {v : V(T)} {t : E(T)} (ht : T.Inc t.val v.val) (i : Fin d) :
    (Quotient.mk (Setoid.ker fun j ↦ (ψE t j).1) ''
        {j | (Setoid.ker fun j ↦ (ψV v j).1) i j}).ncard =
      (Finset.univ.filter fun e : E(G) ↦
        G.Inc e.val (ψV v i).1.val.val ∧ φ.edgeMap e = t).card := by
  set A := (ψV v i).1 with hA
  set fE : Fin d → {e : E(G) // φ.edgeMap e = t} := fun j ↦ (ψE t j).1 with hfE
  set S := {j | (Setoid.ker fun j ↦ (ψV v j).1) i j} with hS
  obtain ⟨w, hw⟩ := ht
  have hψv : ∀ j, G.Inc (ψE t j).1.val.val (ψV v j).1.val.val := hψ t v ⟨w, hw.right_mem⟩ hw
  -- the classes of `∼_t` inject into the edges above `t`
  set g : Quotient (Setoid.ker fE) → {e : E(G) // φ.edgeMap e = t} :=
    Quotient.lift fE fun _ _ h ↦ Setoid.ker_def.mp h with hg
  have hginj : Function.Injective g := by
    intro a b hab
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound (Setoid.ker_def.mpr hab)
  have himg : g '' (Quotient.mk _ '' S) = fE '' S := by
    rw [Set.image_image]
    rfl
  have hfES : fE '' S = {e' | G.Inc e'.val.val A.val.val} := by
    ext e'
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : (ψV v i).1 = (ψV v j).1 := Setoid.ker_def.mp hj
      have := hψv j
      rw [← hj'] at this
      exact this
    · intro he'
      obtain ⟨j, hj⟩ := φ.exists_sheet_edge ψE e'.val
      have hje := hj t e'.prop
      refine ⟨j, ?_, by simp only [hfE, hje]⟩
      change (Setoid.ker fun j ↦ (ψV v j).1) i j
      rw [Setoid.ker_def]
      have h1 := hψv j
      rw [hje] at h1
      exact Subtype.ext (φ.eq_of_inc_of_vertexMap_eq he' h1 ((A.prop).trans ((ψV v j).1.prop).symm))
  rw [← Set.ncard_image_of_injective _ hginj, himg, hfES,
    ← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
    Finset.coe_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩, fun ⟨h₂, h₁⟩ ↦ ⟨h₁, h₂⟩⟩

omit [Finite V(G)] [Finite E(G)] in
/-- The block of `A = ψV v i` has `m(A)` sheets. -/
theorem ncard_sheet_block (v : V(T)) (i : Fin d) :
    {j | (Setoid.ker fun j ↦ (ψV v j).1) i j}.ncard = φ.vertexIndex (ψV v i).1.val := by
  rw [← Nat.card_coe_set_eq]
  have e₁ : {j | (Setoid.ker fun j ↦ (ψV v j).1) i j} ≃
      {x : Σ A : {A : V(G) // φ.vertexMap A = v}, Fin (φ.vertexIndex A.val) // x.1 = (ψV v i).1} :=
    { toFun := fun j ↦ ⟨ψV v j.val, (Setoid.ker_def.mp j.prop).symm⟩
      invFun := fun x ↦ ⟨(ψV v).symm x.val, by
        change (Setoid.ker fun j ↦ (ψV v j).1) i _
        rw [Setoid.ker_def, Equiv.apply_symm_apply, x.prop]⟩
      left_inv := fun j ↦ by simp
      right_inv := fun x ↦ by simp }
  rw [Nat.card_congr (e₁.trans (Equiv.sigmaSubtype _)), Nat.card_eq_fintype_card,
    Fintype.card_fin]

open scoped Classical in
omit [Finite V(G)] in
/-- DV19, Construction 43: the RH-condition of the sheets is that of `φ`. Inside the block of `A`
over `v`, the classes of `∼_t` are the edges at `A` above `t`, so `∑_t k_t = val A`. -/
theorem sheet_rh
    (hψ : ∀ (t : E(T)) (u w : V(T)), T.IsLink t.val u.val w.val → ∀ i,
      G.Inc (ψE t i).1.val.val (ψV u i).1.val.val) [Finite E(T)] (v : V(T)) (i : Fin d) :
    ((∑ᶠ (t : E(T)) (_ : T.Inc t.val v.val),
        (Quotient.mk (Setoid.ker fun j ↦ (ψE t j).1) ''
          {j | (Setoid.ker fun j ↦ (ψV v j).1) i j}).ncard : ℕ) : ℤ) - 2 ≥
      ({j | (Setoid.ker fun j ↦ (ψV v j).1) i j}.ncard : ℤ) * ((T.degree v.val : ℤ) - 2) := by
  have : Fintype E(G) := Fintype.ofFinite _
  have : Fintype E(T) := Fintype.ofFinite _
  set A := (ψV v i).1.val with hA
  have hAv : φ.vertexMap A = v := (ψV v i).1.prop
  have hsum : (∑ᶠ (t : E(T)) (_ : T.Inc t.val v.val),
      (Quotient.mk (Setoid.ker fun j ↦ (ψE t j).1) ''
        {j | (Setoid.ker fun j ↦ (ψV v j).1) i j}).ncard) = G.degree A.val := by
    rw [finsum_congr fun t ↦ finsum_congr fun ht ↦ φ.ncard_sheet_classes hψ ht i,
      degree_eq_incidenceCount, incidenceCount_def]
    have hdeg : (G.incidenceSet A.val).ncard =
        (Finset.univ.filter fun e : E(G) ↦ G.Inc e.val A.val).card := by
      rw [Set.card_filter_subtype_eq_ncard E(G) (fun e ↦ G.Inc e A.val)]
      congr 1
      ext e
      exact ⟨fun h ↦ ⟨h.edge_mem, h⟩, fun h ↦ h.2⟩
    rw [hdeg, Finset.card_eq_sum_card_fiberwise (f := φ.edgeMap)
      (t := Finset.univ.filter fun t : E(T) ↦ T.Inc t.val v.val) fun e he ↦ by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he ⊢
        obtain ⟨y, hy⟩ := he
        have := (φ.map_isLink (e := e) (x := A) (y := ⟨y, hy.right_mem⟩) hy).inc_left
        rwa [hAv] at this]
    rw [finsum_eq_sum_of_fintype]
    simp only [finsum_eq_if]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_filter]
    rfl
  rw [hsum, φ.ncard_sheet_block v i]
  have hrh := φ.rh A
  rw [hAv] at hrh
  rw [ge_iff_le, mul_comm]
  exact sub_nonneg.mp hrh

omit [Finite V(G)] [Finite E(G)] in
/-- The block of `e = ψE t i` has `m(e)` sheets. -/
theorem ncard_sheet_block_edge (t : E(T)) (i : Fin d) :
    {j | (Setoid.ker fun j ↦ (ψE t j).1) i j}.ncard = φ.edgeIndex (ψE t i).1.val := by
  rw [← Nat.card_coe_set_eq]
  have e₁ : {j | (Setoid.ker fun j ↦ (ψE t j).1) i j} ≃
      {x : Σ e : {e : E(G) // φ.edgeMap e = t}, Fin (φ.edgeIndex e.val) // x.1 = (ψE t i).1} :=
    { toFun := fun j ↦ ⟨ψE t j.val, (Setoid.ker_def.mp j.prop).symm⟩
      invFun := fun x ↦ ⟨(ψE t).symm x.val, by
        change (Setoid.ker fun j ↦ (ψE t j).1) i _
        rw [Setoid.ker_def, Equiv.apply_symm_apply, x.prop]⟩
      left_inv := fun j ↦ by simp
      right_inv := fun x ↦ by simp }
  rw [Nat.card_congr (e₁.trans (Equiv.sigmaSubtype _)), Nat.card_eq_fintype_card,
    Fintype.card_fin]

end Sheets

variable {d : ℕ}

open scoped Classical in
/-- DV19, Construction 43. The gluing datum of a sheet labelling `(ψV, ψE)` of `φ`: `i ∼_v j`
when the sheets `i` and `j` over `v` lie in the block of the same vertex of `G`, and `i ∼_t j`
when they lie in the block of the same edge. -/
noncomputable def sheetDatum [Finite V(T)] [Finite E(T)] (hT : T.IsTree) (hd₀ : 0 < d)
    (ψV : ∀ v : V(T), Fin d ≃ Σ A : {A : V(G) // φ.vertexMap A = v}, Fin (φ.vertexIndex A.val))
    (ψE : ∀ t : E(T), Fin d ≃ Σ e : {e : E(G) // φ.edgeMap e = t}, Fin (φ.edgeIndex e.val))
    (hψ : ∀ (t : E(T)) (u w : V(T)), T.IsLink t.val u.val w.val → ∀ i,
      G.Inc (ψE t i).1.val.val (ψV u i).1.val.val) (hG : G.Connected) : GluingDatum T d where
  vertexRel v := Setoid.ker fun i ↦ (ψV v i).1
  edgeRel t := Setoid.ker fun i ↦ (ψE t i).1
  isTree := hT
  finite_vertexSet := Set.toFinite _
  finite_edgeSet := Set.toFinite _
  pos := hd₀
  refinement _ _ h := Setoid.le_def.mpr fun hij ↦
    Setoid.ker_def.mpr (φ.sheet_vertex_eq hψ h (Setoid.ker_def.mp hij))
  connectedness := φ.sheet_connectedness hψ hG
  rh v i := φ.sheet_rh hψ v i


open scoped Classical in
omit [Finite V(G)] in
/-- DV19, Construction 43: `φ` is isomorphic to the DT-morphism of the gluing datum of its sheets.
A vertex `[v, i]` of `W/∼` goes to the vertex of `G` whose block contains the sheet `i` over `v`,
an edge `[t, i]` to the edge whose block contains `i` over `t`; the indices are the block sizes. -/
theorem nonempty_iso_sheetDatum [Finite V(T)] [Finite E(T)] (hT : T.IsTree) (hd₀ : 0 < d)
    (ψV : ∀ v : V(T), Fin d ≃ Σ A : {A : V(G) // φ.vertexMap A = v}, Fin (φ.vertexIndex A.val))
    (ψE : ∀ t : E(T), Fin d ≃ Σ e : {e : E(G) // φ.edgeMap e = t}, Fin (φ.edgeIndex e.val))
    (hψ : ∀ (t : E(T)) (u w : V(T)), T.IsLink t.val u.val w.val → ∀ i,
      G.Inc (ψE t i).1.val.val (ψV u i).1.val.val) (hG : G.Connected) :
    Nonempty (φ.Iso (φ.sheetDatum hT hd₀ ψV ψE hψ hG).toDTMorphism) := by
  set M := φ.sheetDatum hT hd₀ ψV ψE hψ hG with hM
  -- the vertex and the edge of `G` of a class
  set FV : V(M.graph) → V(G) := fun x ↦ (ψV x.val.1 x.val.2.out).1.val with hFV
  set FE : E(M.graph) → E(G) := fun e ↦ (ψE e.val.1 e.val.2.out).1.val with hFE
  have hFV' : ∀ (x : V(M.graph)) (i : Fin d), Quotient.mk _ i = x.val.2 →
      (ψV x.val.1 i).1 = (ψV x.val.1 x.val.2.out).1 := fun x i hi ↦ by
    have : Quotient.mk (M.vertexRel x.val.1) i = Quotient.mk _ x.val.2.out := by
      rw [hi, Quotient.out_eq]
    have h2 : (Setoid.ker fun i ↦ (ψV x.val.1 i).1) i x.val.2.out := Quotient.exact this
    exact Setoid.ker_def.mp h2
  have hFE' : ∀ (e : E(M.graph)) (i : Fin d), Quotient.mk _ i = e.val.2 →
      (ψE e.val.1 i).1 = (ψE e.val.1 e.val.2.out).1 := fun e i hi ↦ by
    have : Quotient.mk (M.edgeRel e.val.1) i = Quotient.mk _ e.val.2.out := by
      rw [hi, Quotient.out_eq]
    have h2 : (Setoid.ker fun i ↦ (ψE e.val.1 i).1) i e.val.2.out := Quotient.exact this
    exact Setoid.ker_def.mp h2
  choose iA hiA using φ.exists_sheet_vertex ψV
  choose ie hie using φ.exists_sheet_edge ψE
  have hFVinj : Function.Injective FV := by
    intro x y h
    obtain ⟨⟨v, q⟩, hx⟩ := x
    obtain ⟨⟨w, r⟩, hy⟩ := y
    have hvw : v = w := ((ψV v q.out).1.prop).symm.trans ((congrArg φ.vertexMap h).trans
      (ψV w r.out).1.prop)
    subst hvw
    have h' : (ψV v q.out).1 = (ψV v r.out).1 := Subtype.ext h
    have hqr : q = r := by
      rw [← Quotient.out_eq q, ← Quotient.out_eq r]
      exact Quotient.sound (Setoid.ker_def.mpr h')
    subst hqr
    rfl
  have hFVsurj : Function.Surjective FV := fun A ↦ by
    refine ⟨⟨⟨φ.vertexMap A, Quotient.mk _ (iA A)⟩, M.mem_vertexSet_graph _⟩, ?_⟩
    have := hFV' ⟨⟨φ.vertexMap A, Quotient.mk _ (iA A)⟩, M.mem_vertexSet_graph _⟩ (iA A) rfl
    simp only [hFV, ← this, hiA A _ rfl]
  have hFEinj : Function.Injective FE := by
    intro x y h
    obtain ⟨⟨t, q⟩, hx⟩ := x
    obtain ⟨⟨s, r⟩, hy⟩ := y
    have hts : t = s := ((ψE t q.out).1.prop).symm.trans ((congrArg φ.edgeMap h).trans
      (ψE s r.out).1.prop)
    subst hts
    have h' : (ψE t q.out).1 = (ψE t r.out).1 := Subtype.ext h
    have hqr : q = r := by
      rw [← Quotient.out_eq q, ← Quotient.out_eq r]
      exact Quotient.sound (Setoid.ker_def.mpr h')
    subst hqr
    rfl
  have hFEsurj : Function.Surjective FE := fun e ↦ by
    refine ⟨⟨⟨φ.edgeMap e, Quotient.mk _ (ie e)⟩, by simp⟩, ?_⟩
    have := hFE' ⟨⟨φ.edgeMap e, Quotient.mk _ (ie e)⟩, by simp⟩ (ie e) rfl
    simp only [hFE, ← this, hie e _ rfl]
  -- links
  have hlink : ∀ (e : E(M.graph)) (x y : V(M.graph)),
      G.IsLink (FE e).val (FV x).val (FV y).val ↔ M.graph.IsLink e.val x.val y.val := by
    rintro ⟨⟨t, qe⟩, he⟩ ⟨⟨u, qa⟩, hx⟩ ⟨⟨w, qb⟩, hy⟩
    rw [M.graph_isLink]
    constructor
    · intro hl
      have hT' := φ.map_isLink (e := FE ⟨⟨t, qe⟩, he⟩) (x := FV ⟨⟨u, qa⟩, hx⟩)
        (y := FV ⟨⟨w, qb⟩, hy⟩) hl
      simp only [hFE, hFV, (ψE t qe.out).1.prop, (ψV u qa.out).1.prop, (ψV w qb.out).1.prop] at hT'
      refine ⟨hT', qe.out, Quotient.out_eq _, ?_, ?_⟩
      · rw [← Quotient.out_eq qa]
        refine Quotient.sound (Setoid.ker_def.mpr (Subtype.ext ?_))
        exact φ.eq_of_inc_of_vertexMap_eq (hψ t u w hT' qe.out) hl.inc_left
          (((ψV u _).1.prop).trans ((ψV u qa.out).1.prop).symm)
      · rw [← Quotient.out_eq qb]
        refine Quotient.sound (Setoid.ker_def.mpr (Subtype.ext ?_))
        exact φ.eq_of_inc_of_vertexMap_eq (hψ t w u hT'.symm qe.out) hl.inc_right
          (((ψV w _).1.prop).trans ((ψV w qb.out).1.prop).symm)
    · rintro ⟨hT', i, hie', hia, hib⟩
      have h1 := hFE' ⟨⟨t, qe⟩, he⟩ i hie'
      have h2 := hFV' ⟨⟨u, qa⟩, hx⟩ i hia
      have h3 := hFV' ⟨⟨w, qb⟩, hy⟩ i hib
      have hia' := hψ t u w hT' i
      have hib' := hψ t w u hT'.symm i
      simp only [hFE, hFV] at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      have hne : (ψV u i).1.val.val ≠ (ψV w i).1.val.val := fun h ↦ hT'.ne (by
        have := congrArg φ.vertexMap (Subtype.ext h : (ψV u i).1.val = (ψV w i).1.val)
        rw [(ψV u i).1.prop, (ψV w i).1.prop] at this
        exact congrArg Subtype.val this)
      obtain ⟨z, hz⟩ := hia'
      rcases hib'.eq_or_eq_of_isLink hz with h | h
      · exact absurd h.symm hne
      · rwa [← h] at hz
  set ι : M.graph.Iso G :=
    { vertexEquiv := Equiv.ofBijective FV ⟨hFVinj, hFVsurj⟩
      edgeEquiv := Equiv.ofBijective FE ⟨hFEinj, hFEsurj⟩
      map_isLink_iff := hlink } with hι
  have hsrcV : ∀ A : V(G), (ι.symm.vertexEquiv A).val.1 = φ.vertexMap A := fun A ↦ by
    have h := ι.vertexEquiv.apply_symm_apply A
    rw [Iso.symm_vertexEquiv]
    set x := ι.vertexEquiv.symm A
    have hx : FV x = A := h
    rw [← hx]
    exact ((ψV x.val.1 x.val.2.out).1.prop).symm
  have hsrcE : ∀ e : E(G), (ι.symm.edgeEquiv e).val.1 = φ.edgeMap e := fun e ↦ by
    have h := ι.edgeEquiv.apply_symm_apply e
    rw [Iso.symm_edgeEquiv]
    set x := ι.edgeEquiv.symm e
    have hx : FE x = e := h
    rw [← hx]
    exact ((ψE x.val.1 x.val.2.out).1.prop).symm
  refine ⟨⟨ι.symm, Iso.refl T, fun A ↦ ?_, fun e ↦ ?_, fun A ↦ ?_, fun e ↦ ?_⟩⟩
  · rw [Iso.refl_vertexEquiv, Equiv.refl_apply]
    exact (hsrcV A).symm
  · rw [Iso.refl_edgeEquiv, Equiv.refl_apply]
    exact (hsrcE e).symm
  · have hx : FV (ι.symm.vertexEquiv A) = A := by
      rw [Iso.symm_vertexEquiv]
      exact ι.vertexEquiv.apply_symm_apply A
    set x := ι.symm.vertexEquiv A
    change {i | Quotient.mk _ i = x.val.2}.ncard = _
    have hset : {i | Quotient.mk (M.vertexRel x.val.1) i = x.val.2} =
        {j | (Setoid.ker fun j ↦ (ψV x.val.1 j).1) x.val.2.out j} := by
      ext j
      simp only [Set.mem_ofPred_eq]
      rw [Setoid.ker_def]
      constructor
      · intro hj
        exact (hFV' x j hj).symm
      · intro hj
        rw [← Quotient.out_eq x.val.2]
        exact Quotient.sound (Setoid.ker_def.mpr hj.symm)
    rw [hset, φ.ncard_sheet_block, ← hx]
  · have hx : FE (ι.symm.edgeEquiv e) = e := by
      rw [Iso.symm_edgeEquiv]
      exact ι.edgeEquiv.apply_symm_apply e
    set x := ι.symm.edgeEquiv e
    change {i | Quotient.mk _ i = x.val.2}.ncard = _
    have hset : {i | Quotient.mk (M.edgeRel x.val.1) i = x.val.2} =
        {j | (Setoid.ker fun j ↦ (ψE x.val.1 j).1) x.val.2.out j} := by
      ext j
      simp only [Set.mem_ofPred_eq]
      rw [Setoid.ker_def]
      constructor
      · intro hj
        exact (hFE' x j hj).symm
      · intro hj
        rw [← Quotient.out_eq x.val.2]
        exact Quotient.sound (Setoid.ker_def.mpr hj.symm)
    rw [hset, φ.ncard_sheet_block_edge, ← hx]

end DTMorphism

end DV19
