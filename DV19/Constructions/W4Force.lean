/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W4Unique
public import DV19.Constructions.AuxR0
public import DV19.Constructions.W4
public import DV19.Background.DanglingBridge

/-!
# Case {w4}: the relations of a member are forced

DV19, §6.7, Case {w4} with Case {aux-r0}: the tree `T^(q)` of a member determines its relations.
Through the isomorphism `f : M₀ ≅ N.limit` of limits, the member's relations over the ends `x`,
`y` of its contracted edge are the {w4} relations `w4ru`, `w4rv` of the limit pulled back to `T₀`
(`M₁ = N.limit.comap f.tree`), and over the contracted edge their meet (step N3).

## Main definitions and statements

* `DV19.GluingDatum.Iso.toComap`: `M ≅ M'.comap f.tree` over the identity of the tree.
* `DV19.GluingDatum.Iso.injOn_ndEdges`: distinct directions above distinct edges, along an
  isomorphism.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β α' β' : Type*} {T : Graph α β} {T' : Graph α' β'} {d : ℕ}

/-- An isomorphism `f : M ≅ M'` as an isomorphism `M ≅ M'.comap f.tree` over the identity of `T`,
with the permutations of `f`. -/
noncomputable def Iso.toComap {M : GluingDatum T d} {M' : GluingDatum T' d} (f : M.Iso M') :
    M.Iso (M'.comap f.tree M.isTree) :=
  Iso.ofPerms M _ f.vertexPerm f.edgePerm (fun v i j ↦ f.vertexRel_iff v i j)
    (fun t i j ↦ f.edgeRel_iff t i j) fun v t h j ↦ by
      have := (f.subset_iff v t h j j).mp ((M.setOf_edgeRel_subset_iff h j j).mpr
        ((M.vertexRel v).iseqv.refl j))
      exact (M'.setOf_edgeRel_subset_iff ((f.tree.map_inc_iff t v).mpr h) _ _).mp this

theorem Iso.toComap_tree_vertexEquiv {M : GluingDatum T d} {M' : GluingDatum T' d}
    (f : M.Iso M') (v : V(T)) : f.toComap.tree.vertexEquiv v = v := by
  simp [Iso.toComap, Iso.ofPerms]

theorem Iso.toComap_tree_edgeEquiv {M : GluingDatum T d} {M' : GluingDatum T' d}
    (f : M.Iso M') (e : E(T)) : f.toComap.tree.edgeEquiv e = e := by
  simp [Iso.toComap, Iso.ofPerms]

theorem Iso.toComap_vertexPerm {M : GluingDatum T d} {M' : GluingDatum T' d} (f : M.Iso M')
    (v : V(T)) : f.toComap.vertexPerm v = f.vertexPerm v := rfl

theorem Iso.toComap_edgePerm {M : GluingDatum T d} {M' : GluingDatum T' d} (f : M.Iso M')
    (e : E(T)) : f.toComap.edgePerm e = f.edgePerm e := rfl

/-- Distinct directions above distinct edges is invariant under isomorphism: `f` carries the
non-dangling edges at `A` to those at `f(A)`, over the edges `τ(φ(e))`. -/
theorem Iso.injOn_ndEdges [T.Loopless] [T'.Loopless] {M : GluingDatum T d}
    {M' : GluingDatum T' d} (f : M.Iso M') (A : V(M.graph))
    (h : Set.InjOn M.toDTMorphism.edgeMap (M.graph.ndEdges A.val)) :
    Set.InjOn M'.toDTMorphism.edgeMap
      (M'.graph.ndEdges (f.toGraphIso.vertexEquiv A).val) := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have hG := M.connected_graph
  have hmem : ∀ e', e' ∈ M'.graph.ndEdges (f.toGraphIso.vertexEquiv A).val →
      ∃ e, e ∈ M.graph.ndEdges A.val ∧ f.toGraphIso.edgeEquiv e = e' := by
    rintro e' ⟨he'i, he'd⟩
    obtain ⟨e, rfl⟩ := f.toGraphIso.edgeEquiv.surjective e'
    exact ⟨e, ⟨(f.toGraphIso.map_inc_iff e A).mp he'i, fun hd ↦ he'd
      ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff hG e).mpr hd)⟩, rfl⟩
  intro e₁' he₁ e₂' he₂ heq
  obtain ⟨e₁, hn₁, rfl⟩ := hmem e₁' he₁
  obtain ⟨e₂, hn₂, rfl⟩ := hmem e₂' he₂
  have h' : f.tree.edgeEquiv (M.toDTMorphism.edgeMap e₁) =
      f.tree.edgeEquiv (M.toDTMorphism.edgeMap e₂) := heq
  rw [h hn₁ hn₂ (f.tree.edgeEquiv.injective h')]

theorem sigma_vertex_congr {M : GluingDatum T d} {v₁ v₂ : V(T)} (h : v₁ = v₂) (k : Fin d) :
    (⟨v₁, Quotient.mk _ k⟩ : Σ v : V(T), Quotient (M.vertexRel v)) = ⟨v₂, Quotient.mk _ k⟩ := by
  subst h
  rfl

/-- Two directions on a side correspond along an isomorphism over the identity of the tree. -/
theorem twoDir_iff_of_iso' [T.Loopless] {M M' : GluingDatum T d} (ψ : M.Iso M')
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e) {w : α}
    (hw : w ∈ V(T)) (X : Set β) (i : Fin d) :
    TwoDir (M₀ := M) hw X i ↔ TwoDir (M₀ := M') hw X (ψ.vertexPerm ⟨w, hw⟩ i) := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have hG := M.connected_graph
  set A : V(M.graph) := ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M.mem_vertexSet_graph _⟩
  have hA : (ψ.toGraphIso.vertexEquiv A).val =
      ⟨⟨w, hw⟩, Quotient.mk _ (ψ.vertexPerm ⟨w, hw⟩ i)⟩ := by
    rw [ψ.toGraphIso_vertexEquiv_apply, ψ.graphVertex_mk, sigma_vertex_congr (hψv _)]
  have himg : dirsOn (M₀ := M') hw X (ψ.vertexPerm ⟨w, hw⟩ i) =
      ψ.toGraphIso.edgeEquiv '' dirsOn (M₀ := M) hw X i := by
    ext e'
    obtain ⟨e, rfl⟩ := ψ.toGraphIso.edgeEquiv.surjective e'
    have hmap : M'.toDTMorphism.edgeMap (ψ.toGraphIso.edgeEquiv e) =
        M.toDTMorphism.edgeMap e := by
      change ψ.tree.edgeEquiv (M.toDTMorphism.edgeMap e) = _
      exact hψe _
    rw [Set.mem_image_equiv]
    simp only [dirsOn, Set.mem_ofPred_eq, Graph.ndEdges, hmap, Equiv.symm_apply_apply]
    rw [← hA, ψ.toGraphIso.map_inc_iff, ψ.toGraphIso.isDanglingEdge_edgeEquiv_iff hG]
  unfold TwoDir
  rw [himg, Set.ncard_image_of_injective _ ψ.toGraphIso.edgeEquiv.injective]

/-- The index of the edge `[s, q]` is the size of the class of `q` under `∼_s`. -/
theorem edgeIndex_mk' {M : GluingDatum T d} (s : E(T)) (q : Fin d)
    (h : ⟨s, Quotient.mk _ q⟩ ∈ E(M.graph)) :
    M.edgeIndex ⟨⟨s, Quotient.mk _ q⟩, h⟩ = {k | M.edgeRel s q k}.ncard := by
  simp only [edgeIndex]
  congr 1
  ext k
  exact ⟨fun h ↦ (M.edgeRel s).iseqv.symm (Quotient.exact h), fun h ↦
    Quotient.sound ((M.edgeRel s).iseqv.symm h)⟩

/-- The vertex `[v, π_v⁻¹(j)]` goes to `[τ(v), j]`. -/
theorem Iso.toGraphIso_vertexEquiv_symm_mk {T' : Graph α' β'} {M : GluingDatum T d}
    {M' : GluingDatum T' d} (f : M.Iso M') (v : V(T)) (j : Fin d) :
    f.toGraphIso.vertexEquiv ⟨⟨v, Quotient.mk _ ((f.vertexPerm v).symm j)⟩,
      M.mem_vertexSet_graph _⟩ =
      ⟨⟨f.tree.vertexEquiv v, Quotient.mk _ j⟩, M'.mem_vertexSet_graph _⟩ := by
  apply Subtype.ext
  rw [f.toGraphIso_vertexEquiv_apply, f.graphVertex_mk, Equiv.apply_symm_apply]

end GluingDatum

namespace GluingDatum

namespace W4

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ} {L : M.Labelling m m}

/-- DV19, §6.7: the facts of `class_facts` for any vertex `A₀` of `G₀` with `r₀(A₀) = 0`: its
directions lie above distinct edges, `nd(A₀) ∈ {0, 2, 3}`, and with `nd(A₀) = 2` both directions
have index `|A₀|` (Lemma 54: `0 = 2|A₀| - k - k'`, `k, k' ≤ |A₀|`). -/
theorem class_facts_of_r_eq_zero (h : M₀.IsLimit M) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (A₀ : V(M₀.graph)) (hnd₃ : M₀.graph.ndDegree A₀.val ∈ ({0, 2, 3} : Set ℕ))
    (hr : M₀.toDTMorphism.r A₀ = 0) :
    Set.InjOn M₀.toDTMorphism.edgeMap (M₀.graph.ndEdges A₀.val) ∧
      M₀.graph.ndDegree A₀.val ≠ 1 ∧ M₀.graph.ndDegree A₀.val ≤ 3 ∧
      (M₀.graph.ndDegree A₀.val = 2 → ∀ e ∈ M₀.graph.ndEdges A₀.val,
        M₀.edgeIndex e = M₀.vertexIndex A₀) := by
  classical
  have hnd := hnd₃
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnd
  refine ⟨h.injOn_ndEdges_of_r_eq_zero' hM hg A₀ hnd₃ hr, by omega, by omega, fun h2 e he ↦ ?_⟩
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  obtain ⟨x, y, hxy, hxy'⟩ := Set.ncard_eq_two.mp
    (show (M₀.graph.ndEdges A₀.val).ncard = 2 by rw [← ndDegree_eq_ncard_ndEdges]; exact h2)
  have hreq := DTMorphism.r_eq_of_ndEdges_eq_pair M₀.toDTMorphism hdngM₀ hxy hxy'
  rw [hr] at hreq
  have hxm : x ∈ M₀.graph.ndEdges A₀.val := by rw [hxy']; exact Set.mem_insert _ _
  have hym : y ∈ M₀.graph.ndEdges A₀.val := by rw [hxy']; exact Set.mem_insert_of_mem _ rfl
  have hkx := M₀.toDTMorphism.edgeIndex_le_vertexIndex (A := A₀) hxm.1
  have hky := M₀.toDTMorphism.edgeIndex_le_vertexIndex (A := A₀) hym.1
  have hcx : (M₀.toDTMorphism.edgeIndex x : ℤ) = M₀.edgeIndex x := rfl
  have hcy : (M₀.toDTMorphism.edgeIndex y : ℤ) = M₀.edgeIndex y := rfl
  have hcA : (M₀.toDTMorphism.vertexIndex A₀ : ℤ) = M₀.vertexIndex A₀ := rfl
  have hkx' : M₀.edgeIndex x ≤ M₀.vertexIndex A₀ := hkx
  have hky' : M₀.edgeIndex y ≤ M₀.vertexIndex A₀ := hky
  rw [hxy'] at he
  rcases he with rfl | rfl <;> omega

/-- DV19, §6.7, {aux-r0}: above a non-dangling vertex `A₀ = [w₀, i]` with `r₀(A₀) = 0` every
member has a picture with at most one edge ({aux-r0-nd2}, {aux-r0-nd3}). -/
theorem exists_picture (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) (i : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
      M₀.mem_vertexSet_graph _⟩ = 0)
    (hnd : ¬ M₀.graph.IsDanglingVertex
      (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))) :
    ∃ P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ m,
      N.HasPictureVia f _ P ∧ P.length ≤ 1 := by
  obtain ⟨-, -, hnd3, -⟩ := class_facts_of_r_eq_zero h hM hg _ (h.ndDegree_mem hM hg hH _) hr
  dsimp only at hnd3
  obtain ⟨P, hP⟩ := IsLimit.exists_hasPictureVia_of_r_eq_zero h huv hM hg _ rfl hr hnd hnd3 N hN f
  refine ⟨P, hP, ?_⟩
  have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph
    (M₀.mem_vertexSet_graph _) hnd
  rcases (show M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 2 ∨
    M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 3 by omega) with h2' | h3'
  · exact (IsLimit.aux_r0_nd2 h huv hM hg _ rfl hr h2' N hN f hf hP).1
  · obtain ⟨-, -, hlen, -⟩ := IsLimit.aux_r0_nd3 h huv hM hg _ rfl hr h3' N hN f hf hP
    omega

/-- DV19, §6.7: the relation of a member over its contracted edge `xy` is `∼x ⊓ ∼y`, when every
non-dangling vertex above `w₀` has a picture. Two distinct sheets together over `x` and over `y`
lie on non-dangling vertices, so their edges over `xy` are non-dangling edges of the picture with
the same ends, hence the same edge of the path. -/
theorem edgeRel_edge_eq_inf (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hpic : ∀ i : Fin d, ¬ M₀.graph.IsDanglingVertex
      (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) →
      ∃ P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ m, N.HasPictureVia f _ P)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) :
    N.datum.edgeRel N.edge = N.datum.vertexRel x ⊓ N.datum.vertexRel y := by
  classical
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hcmN := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy
  refine le_antisymm (le_inf (N.datum.refinement x N.edge hxy.inc_left)
    (N.datum.refinement y N.edge hxy.inc_right)) ?_
  rintro j k ⟨hjx, hjy⟩
  by_contra hne
  have hjk : j ≠ k := fun h' ↦ hne (h' ▸ (N.datum.edgeRel N.edge).iseqv.refl j)
  -- the vertices `[x, j]`, `[y, j]` are not dangling (a dangling class is a single sheet)
  have hdx : ¬ N.datum.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ := fun hd ↦
    hjk (eq_of_vertexRel_of_isDanglingVertex N.datum hdngN hd hjx).symm
  have hdy : ¬ N.datum.graph.IsDanglingVertex ⟨y, Quotient.mk _ j⟩ := fun hd ↦
    hjk (eq_of_vertexRel_of_isDanglingVertex N.datum hdngN hd hjy).symm
  have hdx' : ¬ N.datum.graph.IsDanglingVertex ⟨x, Quotient.mk _ k⟩ := by
    rwa [show (Quotient.mk (N.datum.vertexRel x) k) = Quotient.mk _ j from
      (Quotient.sound hjx).symm]
  have hdy' : ¬ N.datum.graph.IsDanglingVertex ⟨y, Quotient.mk _ k⟩ := by
    rwa [show (Quotient.mk (N.datum.vertexRel y) k) = Quotient.mk _ j from
      (Quotient.sound hjy).symm]
  have hEj := not_isDanglingEdge_of_isLink N.datum.connected_graph (N.datum.isLink_mk hxy j) hdx
    hdy
  have hEk := not_isDanglingEdge_of_isLink N.datum.connected_graph (N.datum.isLink_mk hxy k) hdx'
    hdy'
  -- the vertex `A₀` of `G₀` that `[x, j]` contracts to
  set A'' : V(N.limit.graph) :=
    ⟨⟨contractVertex {N.edge.val} x, Quotient.mk _ j⟩, N.limit.mem_vertexSet_graph _⟩
  have hsup : N.limit.vertexRel (contractVertex {N.edge.val} x) =
      N.datum.vertexRel x ⊔ N.datum.vertexRel y := by
    rw [N.isLimit.vertexRel_eq, iSup_contractVertex_eq_sup _ hxy]
  have hcon : ∀ l, N.datum.vertexRel x j l →
      N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ l⟩, N.datum.mem_vertexSet_graph _⟩ A'' := by
    intro l hl
    refine ⟨rfl, fun i' hi' ↦ Quotient.sound ?_⟩
    have : N.datum.vertexRel x i' j :=
      (N.datum.vertexRel x).iseqv.trans (Quotient.exact hi') ((N.datum.vertexRel x).iseqv.symm hl)
    rw [hsup]
    exact le_sup_left (a := N.datum.vertexRel x) this
  obtain ⟨A₀, hA₀f⟩ := f.toGraphIso.vertexEquiv.surjective A''
  have hA₀1 : f.tree.vertexEquiv A₀.val.1 = f.tree.vertexEquiv (contractVertex {t.val} u) := by
    rw [hfw]
    exact congrArg (fun A : V(N.limit.graph) ↦ A.val.1) hA₀f
  rcases A₀ with ⟨⟨z, c⟩, hzc⟩
  obtain rfl : z = contractVertex {t.val} u := f.tree.vertexEquiv.injective hA₀1
  obtain ⟨i, rfl⟩ := Quotient.exists_rep c
  have hndA : ¬ M₀.graph.IsDanglingVertex (⟨contractVertex {t.val} u, Quotient.mk _ i⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) := by
    intro hd
    have h1 := (N.isDanglingVertex_vertexEquiv_iff f ⟨⟨_, Quotient.mk _ i⟩, hzc⟩).mpr hd
    rw [hA₀f] at h1
    exact hdx (((N.isLimit).isDanglingVertex_iff hgN A'').mp h1 _
      (hcon j ((N.datum.vertexRel x).iseqv.refl j)))
  obtain ⟨P, B, e, hBi, -, -, her, hl, -⟩ := hpic i hndA
  have hmem : ∀ l, N.datum.vertexRel x j l → ¬ N.datum.graph.IsDanglingEdge
      (⟨N.edge, Quotient.mk _ l⟩ : Σ s : E(N.tree), Quotient (N.datum.edgeRel s)) →
      (⟨⟨N.edge, Quotient.mk _ l⟩, N.datum.mem_edgeSet_graph' _⟩ : E(N.datum.graph)) ∈
        Set.range e := fun l hl hnd ↦ by
    refine (her _).mpr ⟨⟨rfl, ⟨⟨x, Quotient.mk _ l⟩, N.datum.mem_vertexSet_graph _⟩,
      (N.datum.isLink_mk hxy l).inc_left, ?_⟩, hnd⟩
    rw [show (⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩, hzc⟩ : V(M₀.graph)) = _ from rfl,
      hA₀f]
    exact hcon l hl
  obtain ⟨i₁, hi₁⟩ := hmem j ((N.datum.vertexRel x).iseqv.refl j) hEj
  obtain ⟨i₂, hi₂⟩ := hmem k hjx hEk
  -- the edges `e i₁`, `e i₂` of the path have the same ends `[x, j]`, `[y, j]`
  have hi : i₁ = i₂ := by
    have h1 := hl i₁
    have h2 := hl i₂
    rw [hi₁] at h1
    rw [hi₂] at h2
    have l1 := N.datum.isLink_mk hxy j
    have l2 := N.datum.isLink_mk hxy k
    rw [show (Quotient.mk (N.datum.vertexRel x) k) = Quotient.mk _ j from
        (Quotient.sound hjx).symm,
      show (Quotient.mk (N.datum.vertexRel y) k) = Quotient.mk _ j from
        (Quotient.sound hjy).symm] at l2
    have hv : ∀ {a b : Fin (P.length + 1)}, (B a).val = (B b).val → a.val = b.val :=
      fun hab ↦ congrArg Fin.val (hBi (Subtype.ext hab))
    refine Fin.ext ?_
    rcases h1.eq_and_eq_or_eq_and_eq l1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
      rcases h2.eq_and_eq_or_eq_and_eq l2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · simpa using hv (a1.trans a2.symm)
    · have c1 := hv (a1.trans b2.symm)
      have c2 := hv (b1.trans a2.symm)
      simp only [Fin.val_castSucc, Fin.val_succ] at c1 c2
      omega
    · have c1 := hv (a1.trans b2.symm)
      have c2 := hv (b1.trans a2.symm)
      simp only [Fin.val_castSucc, Fin.val_succ] at c1 c2
      omega
    · simpa using hv (a1.trans a2.symm)
  rw [hi, hi₂] at hi₁
  have h' := congrArg (fun E : E(N.datum.graph) ↦ E.val) hi₁
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
  exact hne (Quotient.exact h'.symm)

omit [Fintype E(T)] in
/-- A picture vertex `B` attached to a direction `ε` of `A₀` lies over the end `x` of the
contracted edge exactly when the edge of `T₀` under `ε` is on the side of `x`. -/
theorem fst_eq_iff_mem_side (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hg : M₀.graph.genus = M.graph.genus) (hcm : M.toDTMorphism.IsChangeMinimal)
    (N : CompatibleMember L M₀) (hN : N.datum.toDTMorphism.IsChangeMinimal) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val) {A₀ : V(M₀.graph)}
    (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u) {B : V(N.datum.graph)}
    (hB : N.limit.ContractsTo N.datum B (f.toGraphIso.vertexEquiv A₀)) {ε : E(M₀.graph)}
    (hε : M₀.graph.Inc ε.val A₀.val)
    (hinc : ∀ (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
      f.graphEdge ε.val = ⟨s, Quotient.mk _ j⟩ →
      N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ B.val) :
    B.val.1 = x ↔ M₀.toDTMorphism.edgeMap ε ∈ N.side f x := by
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hcm hN f hxy
  have hA' : N.limit.toDTMorphism.vertexMap (f.toGraphIso.vertexEquiv A₀) =
      contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hA₀, hfw]
  obtain ⟨⟨s₀, c⟩, hε'⟩ := ε
  obtain ⟨j₀, rfl⟩ := Quotient.exists_rep c
  have hBi := (N.datum.graph_inc.mp (hinc _ _ (f.graphEdge_mk s₀ j₀))).1
  have hs₀ : (T.contract {t.val}).Inc s₀.val (contractVertex {t.val} u).val := by
    rw [← hA₀]
    exact (M₀.graph_inc.mp hε).1
  change B.val.1 = x ↔ s₀ ∈ N.side f x
  constructor
  · intro hx
    rw [← hx]
    exact hBi
  · intro hs
    rcases IsLimit.fst_eq_or_eq_of_contractsTo (M₀ := N.limit) (M := N.datum) hxy hA' hB with
      hx | hy
    · exact hx
    · rw [hy] at hBi
      exact absurd hs ((N.mem_side_iff_not_mem_side h huv hg hcm hN f hxy hs₀).mp hBi)

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A vertex `[x, l]` over the end `x`, with `l ∼x j`, contracts to `[f(w₀), j]`. -/
theorem contractsTo_mk (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (hfw : f.tree.vertexEquiv (contractVertex {t.val} u) = contractVertex {N.edge.val} x)
    {j l : Fin d} (hl : N.datum.vertexRel x j l) :
    N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ l⟩, N.datum.mem_vertexSet_graph _⟩
      ⟨⟨f.tree.vertexEquiv (contractVertex {t.val} u), Quotient.mk _ j⟩,
        N.limit.mem_vertexSet_graph _⟩ := by
  refine ⟨hfw.symm, fun i' hi' ↦ Quotient.sound ?_⟩
  have : N.datum.vertexRel x i' j :=
    (N.datum.vertexRel x).iseqv.trans (Quotient.exact hi') ((N.datum.vertexRel x).iseqv.symm hl)
  change N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) i' j
  rw [hfw, N.isLimit.vertexRel_eq, iSup_contractVertex_eq_sup _ hxy]
  exact le_sup_left (a := N.datum.vertexRel x) this

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A vertex over `x` contracting to `[f(w₀), j]` whose size is that of the class of `j` is the
whole class: `x` relates `j` to every sheet of it. -/
theorem vertexRel_of_contractsTo (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
    {x : V(N.tree)} {j : Fin d} {B : V(N.datum.graph)}
    (hB : N.limit.ContractsTo N.datum B
      ⟨⟨f.tree.vertexEquiv (contractVertex {t.val} u), Quotient.mk _ j⟩,
        N.limit.mem_vertexSet_graph _⟩) (hBx : B.val.1 = x)
    (hsz : N.datum.vertexIndex B =
      {k | N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) j k}.ncard)
    {k : Fin d} (hk : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) j k) :
    N.datum.vertexRel x j k := by
  obtain ⟨⟨x', c⟩, hBm⟩ := B
  obtain rfl : x' = x := hBx
  obtain ⟨j₀, rfl⟩ := Quotient.exists_rep c
  set R := N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
  have hsub : {k | N.datum.vertexRel x' j₀ k} ⊆ {k | R j k} := fun k hk ↦
    R.iseqv.symm (Quotient.exact (hB.2 k (Quotient.sound ((N.datum.vertexRel x').iseqv.symm hk))))
  rw [vertexIndex_mk] at hsz
  have heq := Set.eq_of_subset_of_ncard_le hsub hsz.ge (Set.toFinite _)
  have hj : j ∈ {k | N.datum.vertexRel x' j₀ k} := heq ▸ R.iseqv.refl j
  have hk' : k ∈ {k | N.datum.vertexRel x' j₀ k} := heq ▸ hk
  exact (N.datum.vertexRel x').iseqv.trans ((N.datum.vertexRel x').iseqv.symm hj) hk'

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The size of the class `[f(w₀), j]` of the limit of `N` is the index of `[w₀, π⁻¹(j)]`. -/
theorem ncard_class_eq (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (j : Fin d) :
    {k | N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) j k}.ncard =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩ := by
  rw [← f.vertexIndex_toGraphIso, Iso.toGraphIso_vertexEquiv_symm_mk, vertexIndex_mk]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
theorem mem_side_of_mem_image {N : CompatibleMember L M₀} {f : M₀.Iso N.limit} {x : V(N.tree)}
    {s : E(T.contract {t.val})} (h : s.val ∈ Subtype.val '' N.side f x) : s ∈ N.side f x := by
  obtain ⟨s', hs', he⟩ := h
  rwa [← Subtype.ext he]

/-- Case {w4}, a class with two directions on the side of `x` goes whole to `x`
({aux-r0-nd2} with both directions on one side, {aux-r0-nd3} with the singleton on the other). -/
theorem vertexRel_of_twoDir (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {j k : Fin d}
    (hjk : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) j k)
    (ht : TwoDir (M₀ := M₀) (contractVertex {t.val} u).prop (Subtype.val '' N.side f x)
      ((f.vertexPerm (contractVertex {t.val} u)).symm j))
    (hnd₃ : M₀.graph.ndDegree (⟨⟨contractVertex {t.val} u,
      Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)).val ∈ ({0, 2, 3} : Set ℕ))
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
      Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩ = 0) :
    N.datum.vertexRel x j k := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hcmN := hN.1.2.2.1
  obtain ⟨-, -, hnd3, -⟩ := class_facts_of_r_eq_zero h hM hg _ hnd₃ hr
  dsimp only at hnd3
  set W := contractVertex {t.val} u
  set i := (f.vertexPerm W).symm j
  obtain ⟨ε₁, hε₁, ε₂, hε₂, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp
    (show 1 < (dirsOn (M₀ := M₀) W.prop (Subtype.val '' N.side f x) i).ncard by
      unfold TwoDir at ht; omega)
  have hnd : ¬ M₀.graph.IsDanglingVertex (⟨W, Quotient.mk _ i⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) := fun hd ↦
    hε₁.1.2 (hd.2 _ hε₁.1.1)
  obtain ⟨P, hP⟩ := IsLimit.exists_hasPictureVia_of_r_eq_zero h huv hM hg _ rfl hr hnd hnd3 N hN f
  have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph
    (M₀.mem_vertexSet_graph _) hnd
  -- a direction `ε` on the side of `x` whose picture vertex has the size of the class
  obtain ⟨ε, hεd, hsz⟩ : ∃ ε, ∃ hεd : ε ∈ dirsOn (M₀ := M₀) W.prop (Subtype.val '' N.side f x) i,
      P.vertexSize (P.attach ⟨ε, hεd.1⟩) =
        M₀.vertexIndex ⟨⟨W, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ := by
    rcases (show M₀.graph.ndDegree (⟨W, Quotient.mk _ i⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 2 ∨
      M₀.graph.ndDegree (⟨W, Quotient.mk _ i⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 3 by omega) with h2' | h3'
    · exact ⟨ε₁, hε₁, (IsLimit.aux_r0_nd2 h huv hM hg _ rfl hr h2' N hN f hf hP).2.2.1 _⟩
    · obtain ⟨eα, -, -, -, -, -, -, hvo, -⟩ :=
        IsLimit.aux_r0_nd3 h huv hM hg _ rfl hr h3' N hN f hf hP
      by_cases h₁ : ε₁ = eα.val
      · refine ⟨ε₂, hε₂, hvo ⟨ε₂, hε₂.1⟩ fun h' ↦ hne ?_⟩
        rw [h₁, ← congrArg Subtype.val h']
      · exact ⟨ε₁, hε₁, hvo ⟨ε₁, hε₁.1⟩ fun h' ↦ h₁ (congrArg Subtype.val h')⟩
  obtain ⟨B, e, -, -, hBr, -, -, hvs, -, -, hatt⟩ := hP
  have hB := ((hBr (B (P.attach ⟨ε, hεd.1⟩))).mp ⟨_, rfl⟩).1
  have hBx := (fst_eq_iff_mem_side h huv hg hcmM N hcmN f hxy rfl hB hεd.1.1
    (hatt ⟨ε, hεd.1⟩)).mpr (mem_side_of_mem_image hεd.2)
  rw [Iso.toGraphIso_vertexEquiv_symm_mk] at hB
  refine vertexRel_of_contractsTo N f hB hBx ?_ hjk
  rw [hvs, hsz, ncard_class_eq]

/-- Case {w4}, a class without two directions on the side of `x`: two sheets together over `x`
are joined by the edges of that side ({aux-r0-nd2}: the direction on `x`'s side fills the class;
{aux-r0-nd3}: the vertex over `x` is the class of the single direction there). -/
theorem edgeJoin_of_vertexRel (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {j k : Fin d}
    (hjk : N.datum.vertexRel x j k) (hne : j ≠ k)
    (ht : ¬ TwoDir (M₀ := M₀) (contractVertex {t.val} u).prop (Subtype.val '' N.side f x)
      ((f.vertexPerm (contractVertex {t.val} u)).symm j))
    (hnd₃ : M₀.graph.ndDegree (⟨⟨contractVertex {t.val} u,
      Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)).val ∈ ({0, 2, 3} : Set ℕ))
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
      Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩ = 0) :
    edgeJoin (N.limit.comap f.tree M₀.isTree) (w := (contractVertex {t.val} u).val)
      (Subtype.val '' N.side f x) j k := by
  classical
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hcmN := hN.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy
  obtain ⟨hinj, -, hnd3, hidx⟩ := class_facts_of_r_eq_zero h hM hg _ hnd₃ hr
  dsimp only at hinj hnd3 hidx
  set W := contractVertex {t.val} u
  set i := (f.vertexPerm W).symm j
  set S := Subtype.val '' N.side f x
  have hsup : N.limit.vertexRel (f.tree.vertexEquiv W) =
      N.datum.vertexRel x ⊔ N.datum.vertexRel y := by
    rw [hfw, N.isLimit.vertexRel_eq, iSup_contractVertex_eq_sup _ hxy]
  have hjkL : N.limit.vertexRel (f.tree.vertexEquiv W) j k := by
    rw [hsup]; exact le_sup_left (a := N.datum.vertexRel x) hjk
  have hmemS : ∀ s : E(T.contract {t.val}), s ∈ N.side f x → s.val ∈ S := fun s hs ↦ ⟨s, hs, rfl⟩
  -- the vertex `[x, j]` is not dangling, hence neither is `A₀ = [w₀, i]`
  have hx : ¬ N.datum.graph.IsDanglingVertex ⟨x, Quotient.mk _ j⟩ := fun hd ↦
    hne (eq_of_vertexRel_of_isDanglingVertex N.datum hdngN hd hjk).symm
  have hconj := contractsTo_mk N f hxy hfw ((N.datum.vertexRel x).iseqv.refl j)
  have hnd : ¬ M₀.graph.IsDanglingVertex (⟨W, Quotient.mk _ i⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) := by
    intro hd
    have h1 := (N.isDanglingVertex_vertexEquiv_iff f ⟨⟨W, Quotient.mk _ i⟩,
      M₀.mem_vertexSet_graph _⟩).mpr hd
    rw [Iso.toGraphIso_vertexEquiv_symm_mk] at h1
    exact hx (((N.isLimit).isDanglingVertex_iff hgN _).mp h1 _ hconj)
  obtain ⟨P, hP⟩ := IsLimit.exists_hasPictureVia_of_r_eq_zero h huv hM hg _ rfl hr hnd hnd3 N hN f
  have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph
    (M₀.mem_vertexSet_graph _) hnd
  have hP' := hP
  obtain ⟨B, e, -, -, hBr, -, -, hvs, -, -, hatt⟩ := hP'
  -- `[x, j]` is a vertex `B l` of the picture
  obtain ⟨l, hl⟩ := (hBr ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩).mpr
    ⟨by rw [Iso.toGraphIso_vertexEquiv_symm_mk]; exact hconj, hx⟩
  have hside : ∀ ε : M₀.graph.ndEdges (⟨W, Quotient.mk _ i⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)),
      (B (P.attach ε)).val.1 = x ↔ M₀.toDTMorphism.edgeMap ε.val ∈ N.side f x := fun ε ↦
    fst_eq_iff_mem_side h huv hg hcmM N hcmN f hxy rfl
      ((hBr (B (P.attach ε))).mp ⟨_, rfl⟩).1 ε.prop.1 (hatt ε)
  have hlx : (B l).val.1 = x := by rw [hl]
  -- an edge of `T₀` at `w₀` whose relation contains `j ∼ k` gives the join
  have hjoin : ∀ a : E(T.contract {t.val}), (T.contract {t.val}).Inc a.val W.val →
      a ∈ N.side f x → N.limit.edgeRel (f.tree.edgeEquiv a) j k →
      edgeJoin (N.limit.comap f.tree M₀.isTree) (w := W.val) S j k := fun a ha has hr ↦
    le_edgeJoin ha (hmemS a has) hr
  rcases (show M₀.graph.ndDegree (⟨W, Quotient.mk _ i⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 2 ∨
    M₀.graph.ndDegree (⟨W, Quotient.mk _ i⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 3 by omega) with h2' | h3'
  · -- {aux-r0-nd2}
    obtain ⟨-, hl0, -⟩ := IsLimit.aux_r0_nd2 h huv hM hg _ rfl hr h2' N hN f hf hP
    by_cases hex : ∃ ε ∈ M₀.graph.ndEdges (⟨W, Quotient.mk _ i⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)),
        M₀.toDTMorphism.edgeMap ε ∈ N.side f x
    · -- the direction `ε` on `x`'s side has index `|A₀|`: its class is the whole class
      obtain ⟨⟨⟨a, c⟩, hεm⟩, hε, has⟩ := hex
      obtain ⟨j₀, rfl⟩ := Quotient.exists_rep c
      have hidx' := hidx h2' _ hε
      have hinc := hε.1
      have ha : (T.contract {t.val}).Inc a.val W.val := (M₀.graph_inc.mp hinc).1
      have hall := edgeRel_of_edgeIndex_eq_vertexIndex (M₀ := M₀) (hw := W.prop) ha hinc hidx'
      refine hjoin a ha has ?_
      -- move `j`, `k` back to `M₀` along `f`
      have hback : ∀ q, N.limit.vertexRel (f.tree.vertexEquiv W) j q →
          M₀.vertexRel W i ((f.edgePerm a).symm q) := fun q hq ↦ by
        rw [f.vertexRel_iff, Equiv.apply_symm_apply]
        have hinc' := (f.vertexRel_iff W _ _).mp
          ((M₀.vertexRel W).iseqv.refl ((f.edgePerm a).symm q))
        have := (f.subset_iff W a ha ((f.edgePerm a).symm q) ((f.edgePerm a).symm q)).mp
          ((M₀.setOf_edgeRel_subset_iff ha _ _).mpr ((M₀.vertexRel W).iseqv.refl _))
        rw [N.limit.setOf_edgeRel_subset_iff ((f.tree.map_inc_iff a W).mpr ha),
          Equiv.apply_symm_apply] at this
        exact (N.limit.vertexRel _).iseqv.trans hq
          ((N.limit.vertexRel _).iseqv.symm this)
      have := (f.edgeRel_iff a _ _).mp (hall _ _ (hback j ((N.limit.vertexRel _).iseqv.refl j))
        (hback k hjkL))
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    · -- no direction on `x`'s side: the picture is one vertex, over `y`
      push Not at hex
      have hlen0 : P.length = 0 := hl0.mpr ⟨y, hxy.inc_right, fun ε hε ↦ by
        have hεW : (T.contract {t.val}).Inc (M₀.toDTMorphism.edgeMap ε).val W.val :=
          (M₀.graph_inc.mp hε.1).1
        exact (N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy hεW).mpr (hex ε hε)⟩
      obtain ⟨ε, hε⟩ : (M₀.graph.ndEdges (⟨W, Quotient.mk _ i⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _), ← ndDegree_eq_ncard_ndEdges]; omega
      have hle : l = P.attach ⟨ε, hε⟩ := Fin.ext (by
        have := l.isLt; have := (P.attach ⟨ε, hε⟩).isLt; omega)
      rw [hle] at hlx
      exact absurd ((hside ⟨ε, hε⟩).mp hlx) (hex ε hε)
  · -- {aux-r0-nd3}
    obtain ⟨eα, ⟨x', hx', hsd⟩, hlen1, hattne, -, -, hvα, -, -⟩ :=
      IsLimit.aux_r0_nd3 h huv hM hg _ rfl hr h3' N hN f hf hP
    have hsd' := Set.ext_iff.mp hsd
    let ndS := M₀.graph.ndEdges (⟨W, Quotient.mk _ i⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))
    -- the two other directions
    have h2o : (ndS \ {eα.val}).ncard = 2 := by
      rw [Set.ncard_sdiff_singleton_of_mem eα.prop, ← ndDegree_eq_ncard_ndEdges, h3']
    obtain ⟨ε₁, ε₂, h12, h12s⟩ := Set.ncard_eq_two.mp h2o
    have hε₁ : ε₁ ∈ ndS \ {eα.val} := by rw [h12s]; exact Or.inl rfl
    have hε₂ : ε₂ ∈ ndS \ {eα.val} := by rw [h12s]; exact Or.inr rfl
    -- a direction other than `eα` is not on the side of `x'`
    have hnot : ∀ ε ∈ ndS \ {eα.val}, M₀.toDTMorphism.edgeMap ε ∉ N.side f x' := by
      intro ε hε hs
      have := Set.mem_singleton_iff.mp ((hsd' _).mp ⟨hs, ε, hε.1, rfl⟩)
      exact hε.2 (Set.mem_singleton_iff.mpr (hinj hε.1 eα.prop this))
    have hαS' : M₀.toDTMorphism.edgeMap eα.val ∈ N.side f x' :=
      ((hsd' _).mpr (Set.mem_singleton _)).1
    have hW : ∀ ε ∈ ndS, (T.contract {t.val}).Inc (M₀.toDTMorphism.edgeMap ε).val W.val :=
      fun ε hε ↦ (M₀.graph_inc.mp hε.1).1
    rcases hx'.eq_or_eq_of_isLink hxy with hxx | hxy'
    · -- `x' = x`: the vertex over `x` is the one of `eα`
      obtain rfl : x' = x := Subtype.ext hxx
      have hεx : M₀.toDTMorphism.edgeMap ε₁ ∉ N.side f x' := hnot ε₁ hε₁
      have hl1 : l ≠ P.attach ⟨ε₁, hε₁.1⟩ := fun h' ↦ hεx ((hside ⟨ε₁, hε₁.1⟩).mp (h' ▸ hlx))
      have hne1 := hattne ⟨ε₁, hε₁.1⟩
        (fun h' ↦ hε₁.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val h')))
      have hlα : l = P.attach eα := Fin.ext (by
        have h1 := l.isLt; have h2 := (P.attach eα).isLt; have h3 := (P.attach ⟨ε₁, hε₁.1⟩).isLt
        have h4 : l.val ≠ (P.attach ⟨ε₁, hε₁.1⟩).val := fun h' ↦ hl1 (Fin.ext h')
        have h5 : (P.attach ⟨ε₁, hε₁.1⟩).val ≠ (P.attach eα).val := fun h' ↦ hne1 (Fin.ext h')
        omega)
      -- the edge `eα` lifts to an edge `E` at `[x, j]` whose class has the size of the vertex
      obtain ⟨⟨⟨α, c⟩, hαm⟩, hαnd⟩ := eα
      obtain ⟨jα, rfl⟩ := Quotient.exists_rep c
      have hαS : α ∈ N.side f x' := hαS'
      have hαW : (T.contract {t.val}).Inc α.val W.val := hW _ hαnd
      have hEinc := hatt ⟨_, hαnd⟩ _ _ (f.graphEdge_mk α jα)
      rw [← hlα, hl] at hEinc
      have hsub := edgeClass_subset N.datum (e := ⟨⟨ofContractEdge (f.tree.edgeEquiv α),
        Quotient.mk _ (f.edgePerm α jα)⟩, N.datum.mem_edgeSet_graph' _⟩) hEinc
      have hEidx : N.datum.edgeIndex ⟨⟨ofContractEdge (f.tree.edgeEquiv α),
          Quotient.mk _ (f.edgePerm α jα)⟩, N.datum.mem_edgeSet_graph' _⟩ =
          M₀.edgeIndex ⟨⟨α, Quotient.mk _ jα⟩, hαm⟩ := by
        rw [edgeIndex_mk', ← N.isLimit.edgeRel_eq, ← edgeIndex_mk' (M := N.limit) _ _
          (N.limit.mem_edgeSet_graph' _), ← f.edgeIndex_toGraphIso]
        congr 1
      have hXidx := hvs l
      rw [hl, hlα, hvα] at hXidx
      have hcard : {q | Quotient.mk (N.datum.vertexRel x') q = Quotient.mk _ j}.ncard ≤
          {q | Quotient.mk (N.datum.edgeRel (ofContractEdge (f.tree.edgeEquiv α))) q =
            Quotient.mk _ (f.edgePerm α jα)}.ncard := by
        change N.datum.vertexIndex ⟨⟨x', Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ ≤
          N.datum.edgeIndex ⟨⟨ofContractEdge (f.tree.edgeEquiv α),
            Quotient.mk _ (f.edgePerm α jα)⟩, N.datum.mem_edgeSet_graph' _⟩
        rw [hXidx, hEidx]
      have heq := Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)
      have hj : j ∈ {q | Quotient.mk (N.datum.edgeRel (ofContractEdge (f.tree.edgeEquiv α))) q =
          Quotient.mk _ (f.edgePerm α jα)} := heq ▸ (rfl : Quotient.mk _ j = _)
      have hk : k ∈ {q | Quotient.mk (N.datum.edgeRel (ofContractEdge (f.tree.edgeEquiv α))) q =
          Quotient.mk _ (f.edgePerm α jα)} := heq ▸ (Quotient.sound
            ((N.datum.vertexRel x').iseqv.symm hjk))
      refine hjoin α hαW hαS ?_
      rw [N.isLimit.edgeRel_eq]
      exact Quotient.exact (hj.trans hk.symm)
    · -- `x' = y`: then both other directions are on `x`'s side, two directions there
      obtain rfl : x' = y := Subtype.ext hxy'
      refine absurd ?_ ht
      have hin : ∀ ε ∈ ndS \ {eα.val}, ε ∈ dirsOn (M₀ := M₀) W.prop S i := fun ε hε ↦
        ⟨hε.1, hmemS _ (by
          by_contra hxs
          exact hnot ε hε ((N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy
            (hW ε hε.1)).mpr hxs))⟩
      have hsub : ({ε₁, ε₂} : Set E(M₀.graph)) ⊆ dirsOn (M₀ := M₀) W.prop S i := by
        rintro _ (rfl | rfl)
        exacts [hin _ hε₁, hin _ hε₂]
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair h12] at this
      exact this

/-- DV19, §6.7, {aux-r0}: over the end `x` of its contracted edge, a member relates the sheets
of a class with `r₀ = 0` above `w₀` by `sideRel` of the limit pulled back to `T₀`, for the side of
`x`: whole with two directions on that side, else joined by the edges of that side. -/
theorem vertexRel_iff_sideRel (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) (j k : Fin d)
    (hnd₃ : M₀.graph.ndDegree (⟨⟨contractVertex {t.val} u,
      Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)).val ∈ ({0, 2, 3} : Set ℕ))
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
      Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩ = 0) :
    N.datum.vertexRel x j k ↔ sideRel (N.limit.comap f.tree M₀.isTree)
      (contractVertex {t.val} u).prop (Subtype.val '' N.side f x) j k := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hcmN := hN.1.2.2.1
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy
  set W := contractVertex {t.val} u
  set S := Subtype.val '' N.side f x
  have hle : edgeJoin (N.limit.comap f.tree M₀.isTree) (w := W.val) S ≤ N.datum.vertexRel x :=
    iSup_le fun e ↦ by
      change N.limit.edgeRel (f.tree.edgeEquiv e.val) ≤ _
      rw [N.isLimit.edgeRel_eq]
      exact N.datum.refinement x _ (mem_side_of_mem_image e.prop.2)
  have h2 : TwoDir (M₀ := N.limit.comap f.tree M₀.isTree) W.prop S j ↔
      TwoDir (M₀ := M₀) W.prop S ((f.vertexPerm W).symm j) := by
    have := twoDir_iff_of_iso' f.toComap f.toComap_tree_vertexEquiv f.toComap_tree_edgeEquiv
      W.prop S ((f.vertexPerm W).symm j)
    rw [Iso.toComap_vertexPerm, Equiv.apply_symm_apply] at this
    exact this.symm
  rw [sideRel_iff W.prop]
  constructor
  · intro hjk
    refine ⟨?_, ?_⟩
    · change N.limit.vertexRel (f.tree.vertexEquiv W) j k
      rw [hfw, N.isLimit.vertexRel_eq, iSup_contractVertex_eq_sup _ hxy]
      exact le_sup_left (a := N.datum.vertexRel x) hjk
    · by_cases hjk' : j = k
      · subst hjk'
        exact .inr ((edgeJoin _ (w := W.val) S).iseqv.refl j)
      · by_cases ht : TwoDir (M₀ := N.limit.comap f.tree M₀.isTree) W.prop S j
        · exact .inl ht
        · exact .inr (edgeJoin_of_vertexRel h huv hM hg N hN f hf hxy hjk hjk'
            (fun h' ↦ ht (h2.mpr h')) hnd₃ hr)
  · rintro ⟨hW, ht | hJ⟩
    · exact vertexRel_of_twoDir h huv hM hg N hN f hf hxy hW (h2.mp ht) hnd₃ hr
    · exact hle hJ

/-- DV19, §6.7, Case {w4} with {aux-r0}: the relation of a member over the end `x` of its
contracted edge is the {w4} relation `w4ru` of the limit pulled back to `T₀`, for the side of
`x`. -/
theorem vertexRel_eq_w4ru (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) :
    N.datum.vertexRel x = w4ru (N.limit.comap f.tree M₀.isTree) (contractVertex {t.val} u).prop
      (Subtype.val '' N.side f x) :=
  Setoid.ext fun j k ↦ vertexRel_iff_sideRel h huv hM hg N hN f hf hxy j k
    (h.ndDegree_mem hM hg hH _)
    (class_facts h huv hM hg hH hw _).1

omit [Fintype E(T)] in
/-- `sideRel` sees the side `X` only at `w`. -/
theorem sideRel_congr {T₀ : Graph α β} [T₀.Loopless] {M' : GluingDatum T₀ d} {w : α}
    (hw : w ∈ V(T₀)) {X Y : Set β}
    (hXY : ∀ e : E(T₀), T₀.Inc e.val w → (e.val ∈ X ↔ e.val ∈ Y)) :
    sideRel M' hw X = sideRel M' hw Y := by
  have hdir : ∀ i, dirsOn (M₀ := M') hw X i = dirsOn (M₀ := M') hw Y i := fun i ↦ by
    ext e
    simp only [dirsOn, Set.mem_ofPred_eq]
    exact and_congr_right fun he ↦ hXY _ (M'.toDTMorphism.map_inc (x := ⟨_,
      M'.mem_vertexSet_graph _⟩) he.1)
  have hJ : edgeJoin M' (w := w) X = edgeJoin M' (w := w) Y :=
    le_antisymm (iSup_le fun e ↦ le_edgeJoin e.prop.1 ((hXY _ e.prop.1).mp e.prop.2))
      (iSup_le fun e ↦ le_edgeJoin e.prop.1 ((hXY _ e.prop.1).mpr e.prop.2))
  refine Setoid.ext fun j k ↦ ?_
  rw [sideRel_iff hw, sideRel_iff hw, hJ]
  unfold TwoDir
  rw [hdir]

/-- Case {w4}: the relation of a member over the other end `y` is `w4rv`. -/
theorem vertexRel_eq_w4rv (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) :
    N.datum.vertexRel y = w4rv (N.limit.comap f.tree M₀.isTree) (contractVertex {t.val} u).prop
      (Subtype.val '' N.side f x) := by
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  rw [vertexRel_eq_w4ru h huv hM hg hH hw N hN f hf hxy.symm, w4ru, w4rv]
  refine sideRel_congr _ fun e he ↦ ?_
  rw [Set.mem_compl_iff]
  constructor
  · rintro hey ⟨e', he', hee⟩
    have hy := mem_side_of_mem_image hey
    rw [Subtype.ext hee] at he'
    exact ((N.mem_side_iff_not_mem_side h huv hg hcmM hN.1.2.2.1 f hxy he).mp hy) he'
  · intro hex
    exact ⟨e, (N.mem_side_iff_not_mem_side h huv hg hcmM hN.1.2.2.1 f hxy he).mpr
      (fun h' ↦ hex ⟨e, h', rfl⟩), rfl⟩

/-- DV19, §6.7, the normal form of a member: for a set `Sr` that agrees at `w₀` with the side of
an end `x` of the contracted edge `xy`, the member is isomorphic to a datum on `T₀.regrow w₀ Sr`
that agrees off `w₀` with the limit pulled back to `T₀` and carries the member's relations over
`x`, `y` and `xy` on the new cells. -/
theorem exists_normalForm_raw (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    (Sr : Set β) (hSr : ∀ s : E(T.contract {t.val}),
      (T.contract {t.val}).Inc s.val (contractVertex {t.val} u).val →
        (s.val ∈ Sr ↔ s ∈ N.side f x)) :
    ∃ D : GluingDatum ((T.contract {t.val}).regrow (contractVertex {t.val} u).val Sr) d,
      ∃ φ : N.datum.Iso D,
        φ.tree.edgeEquiv N.edge = regrowT (contractVertex {t.val} u).prop ∧
        (∀ s : E(T.contract {t.val}), φ.tree.edgeEquiv (ofContractEdge (f.tree.edgeEquiv s)) =
          ⟨some s.val, (some_mem_edgeSet_regrow (contractVertex {t.val} u).prop).mpr s.prop⟩) ∧
        (∀ e k, φ.edgePerm e k = k) ∧
      (∀ z : V(T.contract {t.val}), z.val ≠ (contractVertex {t.val} u).val →
        D.vertexRel ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ =
          (N.limit.comap f.tree M₀.isTree).vertexRel z) ∧
      (∀ s : E(T.contract {t.val}),
        D.edgeRel ⟨some s.val, (some_mem_edgeSet_regrow (contractVertex {t.val} u).prop).mpr
          s.prop⟩ = (N.limit.comap f.tree M₀.isTree).edgeRel s) ∧
      D.vertexRel (regrowU (contractVertex {t.val} u).prop) = N.datum.vertexRel x ∧
      D.vertexRel regrowV = N.datum.vertexRel y ∧
      D.edgeRel (regrowT (contractVertex {t.val} u).prop) = N.datum.edgeRel N.edge := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hcmN := hN.1.2.2.1
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy
  set W := contractVertex {t.val} u
  obtain ⟨σ, hσe, hσw, hσn, hσz, hσs⟩ := N.exists_regrowIso f hxy hfw
  have hSr' : ∀ e, (T.contract {t.val}).Inc e W.val →
      (e ∈ Subtype.val '' N.side f x ↔ e ∈ Sr) := fun e he ↦ by
    have h1 := hSr ⟨e, he.edge_mem⟩ he
    exact ⟨fun ⟨s', hs', hee⟩ ↦ h1.mpr ((Subtype.ext hee : s' = ⟨e, he.edge_mem⟩) ▸ hs'),
      fun hs ↦ ⟨_, h1.mp hs, rfl⟩⟩
  have heq := regrow_congr (G := T.contract {t.val}) hSr'
  set τ := (Graph.Iso.ofEq heq.symm).trans σ
  have hT := M₀.isTree.regrow (S := Sr) W.prop
  refine ⟨N.datum.comap τ hT, N.datum.isoComap τ hT, ?_, fun s ↦ ?_, fun _ _ ↦ rfl, ?_, ?_, ?_,
    ?_, ?_⟩
  · change τ.symm.edgeEquiv N.edge = _
    rw [Graph.Iso.symm_edgeEquiv, Equiv.symm_apply_eq, Graph.Iso.trans_edgeEquiv,
      Equiv.trans_apply, ← hσe]
    rfl
  · change τ.symm.edgeEquiv _ = _
    rw [Graph.Iso.symm_edgeEquiv, Equiv.symm_apply_eq, Graph.Iso.trans_edgeEquiv,
      Equiv.trans_apply, ← hσs s]
    rfl
  · intro z hz
    rw [comap_vertexRel, Graph.Iso.trans_vertexEquiv, Equiv.trans_apply]
    rw [show (Graph.Iso.ofEq heq.symm).vertexEquiv ⟨some z.val, some_mem_vertexSet_regrow.mpr
      z.prop⟩ = ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ from Subtype.ext rfl]
    exact N.vertexRel_regrowIso_some f hxy σ hσw hσn hσz (fun h' ↦ hz (congrArg Subtype.val h'))
  · intro s
    rw [comap_edgeRel, Graph.Iso.trans_edgeEquiv, Equiv.trans_apply]
    rw [show (Graph.Iso.ofEq heq.symm).edgeEquiv ⟨some s.val, (some_mem_edgeSet_regrow
      W.prop).mpr s.prop⟩ = ⟨some s.val, (some_mem_edgeSet_regrow W.prop).mpr s.prop⟩ from
      Subtype.ext rfl]
    rw [N.edgeRel_regrowIso_some f σ hσs s]
    rfl
  · rw [comap_vertexRel, Graph.Iso.trans_vertexEquiv, Equiv.trans_apply]
    rw [show (Graph.Iso.ofEq heq.symm).vertexEquiv (regrowU W.prop) = ⟨some W.val,
      some_mem_vertexSet_regrow.mpr W.prop⟩ from Subtype.ext rfl, hσw]
  · rw [comap_vertexRel, Graph.Iso.trans_vertexEquiv, Equiv.trans_apply]
    rw [show (Graph.Iso.ofEq heq.symm).vertexEquiv regrowV = ⟨none,
      Graph.none_mem_vertexSet_regrow⟩ from Subtype.ext rfl, hσn]
  · rw [comap_edgeRel, Graph.Iso.trans_edgeEquiv, Equiv.trans_apply,
      show (Graph.Iso.ofEq heq.symm).edgeEquiv (regrowT W.prop) = ⟨none,
        Graph.none_mem_edgeSet_regrow W.prop⟩ from Subtype.ext rfl, hσe]

/-- DV19, §6.7, Case {w4}, the normal form of a member: for a set `Sr` that agrees at `w₀` with the
side of `x`, the member is isomorphic to a datum on `T₀.regrow w₀ Sr` that agrees off `w₀` with
the limit pulled back to `T₀` and carries the {w4} relations over the new cells. -/
theorem exists_normalForm (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) (x : V(N.tree)) (hx : N.tree.Inc N.edge.val x.val)
    (Sr : Set β) (hSr : ∀ s : E(T.contract {t.val}),
      (T.contract {t.val}).Inc s.val (contractVertex {t.val} u).val →
        (s.val ∈ Sr ↔ s ∈ N.side f x)) :
    ∃ D : GluingDatum ((T.contract {t.val}).regrow (contractVertex {t.val} u).val Sr) d,
      ∃ φ : N.datum.Iso D,
        φ.tree.edgeEquiv N.edge = regrowT (contractVertex {t.val} u).prop ∧
        (∀ s : E(T.contract {t.val}), φ.tree.edgeEquiv (ofContractEdge (f.tree.edgeEquiv s)) =
          ⟨some s.val, (some_mem_edgeSet_regrow (contractVertex {t.val} u).prop).mpr s.prop⟩) ∧
        (∀ e k, φ.edgePerm e k = k) ∧
      (∀ z : V(T.contract {t.val}), z.val ≠ (contractVertex {t.val} u).val →
        D.vertexRel ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ =
          (N.limit.comap f.tree M₀.isTree).vertexRel z) ∧
      (∀ s : E(T.contract {t.val}),
        D.edgeRel ⟨some s.val, (some_mem_edgeSet_regrow (contractVertex {t.val} u).prop).mpr
          s.prop⟩ = (N.limit.comap f.tree M₀.isTree).edgeRel s) ∧
      D.vertexRel (regrowU (contractVertex {t.val} u).prop) =
        w4ru (N.limit.comap f.tree M₀.isTree) (contractVertex {t.val} u).prop Sr ∧
      D.vertexRel regrowV =
        w4rv (N.limit.comap f.tree M₀.isTree) (contractVertex {t.val} u).prop Sr ∧
      D.edgeRel (regrowT (contractVertex {t.val} u).prop) =
        w4rt (N.limit.comap f.tree M₀.isTree) (contractVertex {t.val} u).prop Sr := by
  classical
  obtain ⟨y', hl⟩ := hx
  set y : V(N.tree) := ⟨y', hl.right_mem⟩
  have hxy : N.tree.IsLink N.edge.val x.val y.val := hl
  have hSr' : ∀ e, (T.contract {t.val}).Inc e (contractVertex {t.val} u).val →
      (e ∈ Subtype.val '' N.side f x ↔ e ∈ Sr) := fun e he ↦ by
    have h1 := hSr ⟨e, he.edge_mem⟩ he
    exact ⟨fun ⟨s', hs', hee⟩ ↦ h1.mpr ((Subtype.ext hee : s' = ⟨e, he.edge_mem⟩) ▸ hs'),
      fun hs ↦ ⟨_, h1.mp hs, rfl⟩⟩
  have hpic := fun i hnd ↦ (exists_picture h huv hM hg hH N hN f hf i
    (class_facts h huv hM hg hH hw i).1 hnd).imp fun _ hP ↦ hP.1
  obtain ⟨D, φ, hφt, hφs, hφp, hDv, hDe, hDu, hDy, hDt⟩ :=
    exists_normalForm_raw h huv hM hg N hN f hxy Sr hSr
  refine ⟨D, φ, hφt, hφs, hφp, hDv, hDe, ?_, ?_, ?_⟩
  · rw [hDu, vertexRel_eq_w4ru h huv hM hg hH hw N hN f hf hxy, w4ru, w4ru]
    exact sideRel_congr _ fun e he ↦ hSr' e.val he
  · rw [hDy, vertexRel_eq_w4rv h huv hM hg hH hw N hN f hf hxy, w4rv, w4rv]
    exact sideRel_congr _ fun e he ↦ (hSr' e.val he).not
  · rw [hDt, edgeRel_edge_eq_inf h huv hM hg N hN f hpic hxy,
      vertexRel_eq_w4ru h huv hM hg hH hw N hN f hf hxy,
      vertexRel_eq_w4rv h huv hM hg hH hw N hN f hf hxy, w4rt, w4ru, w4ru, w4rv, w4rv,
      sideRel_congr _ fun e he ↦ hSr' e.val he,
      sideRel_congr (X := (Subtype.val '' N.side f x)ᶜ) (Y := Srᶜ) _
        fun e he ↦ (hSr' e.val he).not]

end W4

end GluingDatum

end DV19
