/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.CellCount
public import DV19.Constructions.MembersUnique
public import DV19.Constructions.W2Unique
public import DV19.PartII.FibrePath

/-!
# Members with the same side and pictures are one branch (Var26, §5)

Two members `N`, `N'` of `P*(M₀)` with the same side at `w₀` and the same picture at every
non-dangling vertex of `G₀` above `w₀` are one branch (`SameBranchVia`). Their normal forms
(`DV19.GluingDatum.W4.exists_normalForm_raw`) are compared by
`DV19.GluingDatum.W2.exists_iso_sat` with `Q₁` the sheets of the non-dangling classes of `∼w₀`:
off `Q₁` the classes are dangling, hence singletons; on `Q₁` the permutation `π` matches the
sheets cell by cell (`DV19.GluingDatum.CompatibleMember.card_label_eq`), and the moves `τ_e`
match the dangling sheets of the edges at `w₀`.

## Main statements

* `DV19.exists_index`: picture indices of the sheets.
* `DV19.GluingDatum.CompatibleMember.vertexRel_iff_label`: the relations over the ends in labels.
* `DV19.GluingDatum.CompatibleMember.exists_match`: the matching `π`, `τ` on the non-dangling
  classes.
* `DV19.GluingDatum.CompatibleMember.sameBranchVia_of_pictures`: same side and pictures, one
  branch.
-/

@[expose] public section

open Graph

namespace DV19

/-- Each `j` gets the index `k` of `X j` in an injective family `Bf (cl j)` (if any): a function
`vx` with `vx j = some k ↔ Bf (cl j) k = X j`, and `vx j` always an index. -/
theorem exists_index {d : ℕ} {ι V : Type*} (cl : Fin d → ι) (len : ι → ℕ)
    (Bf : ∀ c, Fin (len c + 1) → V) (valid : ι → Prop)
    (hB : ∀ c, valid c → Function.Injective (Bf c)) (X : Fin d → V) :
    ∃ vx : Fin d → Option ℕ, ∀ j, valid (cl j) →
      (∀ k : Fin (len (cl j) + 1), vx j = some k.val ↔ Bf (cl j) k = X j) ∧
      ∀ n, vx j = some n → n < len (cl j) + 1 := by
  classical
  refine ⟨fun j ↦ if h : ∃ k, Bf (cl j) k = X j then some h.choose.val else none,
    fun j hj ↦ ⟨fun k ↦ ?_, fun n hn ↦ ?_⟩⟩
  · by_cases h : ∃ k, Bf (cl j) k = X j
    · simp only [h, ↓reduceDIte, Option.some.injEq]
      constructor
      · intro hk
        rw [← Fin.ext hk]
        exact h.choose_spec
      · intro hk
        exact congrArg Fin.val (hB _ hj (h.choose_spec.trans hk.symm))
    · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
      exact fun hk ↦ h ⟨k, hk⟩
  · by_cases h : ∃ k, Bf (cl j) k = X j
    · simp only [h, ↓reduceDIte, Option.some.injEq] at hn
      rw [← hn]
      exact h.choose.isLt
    · simp only [h, ↓reduceDIte, reduceCtorEq] at hn

namespace GluingDatum

namespace CompatibleMember

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {L : M.Labelling m m}

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The sheets `j` of the class `c` of `f(c)`: `[x, j]` contracts to `f(c)` exactly when `c` is the
vertex `[w₀, π⁻¹(j)]` of `G₀`. -/
theorem contractsTo_iff_eq_mk {u : V(T)} (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
    {x : V(N.tree)}
    (hfw : f.tree.vertexEquiv (contractVertex {t.val} u) = contractVertex {N.edge.val} x)
    (j : Fin d) (c : V(M₀.graph)) :
    N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv c) ↔
    (⟨⟨contractVertex {t.val} u,
      Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)) = c := by
  rw [N.isLimit.contractsTo_iff_below_eq, IsLimit.below_mk, ← hfw]
  have h1 := Iso.toGraphIso_vertexEquiv_symm_mk f (contractVertex {t.val} u) j
  have h2 : (⟨f.tree.vertexEquiv (contractVertex {t.val} u), Quotient.mk _ j⟩ :
      Σ x : V(N.tree.contract {N.edge.val}), Quotient (N.limit.vertexRel x)) =
      (f.toGraphIso.vertexEquiv ⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩).val := by rw [h1]
  rw [h2, ← Subtype.ext_iff]
  exact f.toGraphIso.vertexEquiv.injective.eq_iff

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The relation over an end `z` of the contracted edge, on the sheets of the non-dangling classes,
read off the labels: `j ∼z k` iff `j = k` (a dangling vertex is a singleton) or both lie in one
class with the same picture vertex. -/
theorem vertexRel_iff_label (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (z : V(N.tree))
    (hdng : N.datum.toDTMorphism.DanglingNoGlue) (cl : Fin d → V(M₀.graph))
    (len : V(M₀.graph) → ℕ) (Bf : ∀ c, Fin (len c + 1) → V(N.datum.graph))
    (valid : V(M₀.graph) → Prop)
    (hcz : ∀ j c, N.limit.ContractsTo N.datum ⟨⟨z, Quotient.mk _ j⟩,
      N.datum.mem_vertexSet_graph _⟩ (f.toGraphIso.vertexEquiv c) ↔ cl j = c)
    (hBr : ∀ c, valid c → ∀ A, A ∈ Set.range (Bf c) ↔
      N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv c) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val)
    {vz : Fin d → Option ℕ}
    (hvz : ∀ j, valid (cl j) →
      (∀ k : Fin (len (cl j) + 1), vz j = some k.val ↔
        Bf (cl j) k = ⟨⟨z, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩) ∧
      ∀ n, vz j = some n → n < len (cl j) + 1)
    {j k : Fin d} (hj : valid (cl j)) :
    N.datum.vertexRel z j k ↔ j = k ∨ (cl j = cl k ∧ ∃ n, vz j = some n ∧ vz k = some n) := by
  have hrel : N.datum.vertexRel z j k ↔
      (⟨⟨z, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) =
        ⟨⟨z, Quotient.mk _ k⟩, N.datum.mem_vertexSet_graph _⟩ := by
    rw [Subtype.mk.injEq, Setoid.sigma_mk_eq_mk_iff]
    exact ⟨fun h' ↦ ⟨rfl, h'⟩, fun h' ↦ h'.2⟩
  have hcj : N.limit.ContractsTo N.datum ⟨⟨z, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
      (f.toGraphIso.vertexEquiv (cl j)) := (hcz j (cl j)).mpr rfl
  have key : ∀ c₁ c₂ (h : c₁ = c₂) (m : Fin (len c₂ + 1)),
      Bf c₁ (Fin.cast (by rw [h]) m) = Bf c₂ m := by
    intro c₁ c₂ h m; subst h; rfl
  rw [hrel]
  constructor
  · intro hjk
    by_cases hd : N.datum.graph.IsDanglingVertex ⟨z, Quotient.mk _ j⟩
    · exact .inl (N.datum.eq_of_vertexRel_of_isDanglingVertex hdng hd (hrel.mpr hjk)).symm
    · obtain ⟨m, hm⟩ := (hBr _ hj _).mpr ⟨hcj, hd⟩
      have hck : cl k = cl j := (hcz k (cl j)).mp (hjk ▸ hcj)
      have hk : valid (cl k) := hck ▸ hj
      refine .inr ⟨hck.symm, m.val, ((hvz j hj).1 m).mpr hm, ?_⟩
      have := ((hvz k hk).1 (Fin.cast (by rw [hck]) m)).mpr ?_
      · simpa using this
      · rw [key (cl k) (cl j) hck m, hm, hjk]
  · rintro (rfl | ⟨hck, n, hn, hn'⟩)
    · rfl
    · have hk : valid (cl k) := hck ▸ hj
      have hlt := (hvz j hj).2 n hn
      have e1 := ((hvz j hj).1 ⟨n, hlt⟩).mp hn
      have e2 := ((hvz k hk).1 ⟨n, by rw [← hck]; exact hlt⟩).mp hn'
      rw [← e1, ← e2, show (⟨n, by rw [← hck]; exact hlt⟩ : Fin (len (cl k) + 1)) =
        Fin.cast (by rw [hck]) ⟨n, hlt⟩ from Fin.ext rfl, key (cl k) (cl j) hck.symm]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- An edge `[e, j]` of the limit pulled back to `T₀` is dangling exactly when the edge over it in
the member is. -/
theorem isDanglingEdge_comap_iff (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
    (hgN : N.limit.graph.genus = N.datum.graph.genus) (e : E(T.contract {t.val})) (j : Fin d) :
    (N.limit.comap f.tree M₀.isTree).graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩ ↔
      N.datum.graph.IsDanglingEdge ⟨ofContractEdge (f.tree.edgeEquiv e), Quotient.mk _ j⟩ := by
  rw [← (N.limit.comapIso f.tree M₀.isTree).isDanglingEdge_graphEdge_iff]
  exact (N.isLimit.isDanglingEdge_edgeOver_iff hgN ⟨f.tree.edgeEquiv e, Quotient.mk _ j⟩).symm

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A vertex `[w, π_w(i)]` of the limit pulled back to `T₀` is dangling exactly when `[w, i]` is
dangling in `G₀`. -/
theorem isDanglingVertex_comap_iff (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
    (w : V(T.contract {t.val})) (i : Fin d) :
    (N.limit.comap f.tree M₀.isTree).graph.IsDanglingVertex
        ⟨w, Quotient.mk _ (f.vertexPerm w i)⟩ ↔
      M₀.graph.IsDanglingVertex ⟨w, Quotient.mk _ i⟩ := by
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have h1 := f.toComap.toGraphIso.isDanglingVertex_vertexEquiv_iff M₀.connected_graph
    ⟨⟨w, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩
  rw [Iso.toGraphIso_vertexEquiv_apply, Iso.graphVertex_mk,
    sigma_vertex_congr (f.toComap_tree_vertexEquiv w)] at h1
  exact h1

/-- DV19/Var26, uniqueness of members, the matching on the non-dangling classes above `w₀`: two
members with the same side and the same picture at every non-dangling vertex above `w₀` are
matched by a permutation `π` of the sheets of those classes, carrying the relations over the ends
of the contracted edges, and moves `τ_e` of dangling sheets at `w₀`, in the coordinates of the
limits pulled back to `T₀`. -/
theorem exists_match (h : M₀.IsLimit M) {u v : V(T)} (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    {N N' : CompatibleMember L M₀} (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (f' : M₀.Iso N'.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    {x' y' : V(N'.tree)} (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val)
    (hS : N.side f x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u)
    (hpic : ∀ A₀ : V(M₀.graph), M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u →
      ¬ M₀.graph.IsDanglingVertex A₀.val →
      ∃ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P ∧ N'.HasPictureVia f' A₀ P)
    (ψ : (N.limit.comap f.tree M₀.isTree).Iso (N'.limit.comap f'.tree M₀.isTree))
    (hψv : ∀ w, ψ.tree.vertexEquiv w = w) (hψe : ∀ e, ψ.tree.edgeEquiv e = e)
    (hψvp : ∀ w j, ψ.vertexPerm w (f.vertexPerm w j) = f'.vertexPerm w j)
    (hψep : ∀ e j, ψ.edgePerm e (f.edgePerm e j) = f'.edgePerm e j) :
    ∃ (π : Equiv.Perm (Fin d)) (τ : E(T.contract {t.val}) → Equiv.Perm (Fin d)),
      (∀ j, ¬ M₀.graph.IsDanglingVertex (⟨contractVertex {t.val} u,
          Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) →
        (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          (ψ.vertexPerm (contractVertex {t.val} u) j) (π j)) ∧
      (∀ j k, ¬ M₀.graph.IsDanglingVertex (⟨contractVertex {t.val} u,
          Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) →
        ¬ M₀.graph.IsDanglingVertex (⟨contractVertex {t.val} u,
          Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm k)⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) →
        (N.datum.vertexRel x j k ↔ N'.datum.vertexRel x' (π j) (π k))) ∧
      (∀ j k, ¬ M₀.graph.IsDanglingVertex (⟨contractVertex {t.val} u,
          Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) →
        ¬ M₀.graph.IsDanglingVertex (⟨contractVertex {t.val} u,
          Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm k)⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) →
        (N.datum.vertexRel y j k ↔ N'.datum.vertexRel y' (π j) (π k))) ∧
      (∀ e j, M₀.graph.IsDanglingVertex (⟨contractVertex {t.val} u,
          Quotient.mk _ ((f'.vertexPerm (contractVertex {t.val} u)).symm j)⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) → τ e j = j) ∧
      (∀ e k, τ e k ≠ k →
        (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
        ¬ (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingVertex
          ⟨contractVertex {t.val} u, Quotient.mk _ k⟩) ∧
      (∀ e : E(T.contract {t.val}),
        (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val → e ∈ N.side f x →
        ∀ j, ¬ M₀.graph.IsDanglingVertex (⟨contractVertex {t.val} u,
          Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) →
        N'.datum.vertexRel x' (π j) (τ e (ψ.edgePerm e j))) ∧
      (∀ e : E(T.contract {t.val}),
        (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val → e ∉ N.side f x →
        ∀ j, ¬ M₀.graph.IsDanglingVertex (⟨contractVertex {t.val} u,
          Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) →
        N'.datum.vertexRel y' (π j) (τ e (ψ.edgePerm e j))) := by
  classical
  set W := contractVertex {t.val} u with hW
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hcmN := hN.1.2.2.1
  have hcmN' := hN'.1.2.2.1
  have hdngN := hN.1.2.2.2.1
  have hdngN' := hN'.1.2.2.2.1
  have hgN := N.genus_limit hM hg hN f
  have hgN' := N'.genus_limit hM hg hN' f'
  have hfw := N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy
  have hfw' := N'.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN' f' hxy'
  -- the classes of the sheets, as vertices of `G₀` above `w₀`
  set cl : Fin d → V(M₀.graph) := fun j ↦
    ⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm j)⟩, M₀.mem_vertexSet_graph _⟩ with hcl
  set cl' : Fin d → V(M₀.graph) := fun j ↦
    ⟨⟨W, Quotient.mk _ ((f'.vertexPerm W).symm j)⟩, M₀.mem_vertexSet_graph _⟩ with hcl'
  have hcx : ∀ j c, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩,
      N.datum.mem_vertexSet_graph _⟩ (f.toGraphIso.vertexEquiv c) ↔ cl j = c :=
    fun j c ↦ contractsTo_iff_eq_mk N f hfw j c
  have hcx' : ∀ j c, N'.limit.ContractsTo N'.datum ⟨⟨x', Quotient.mk _ j⟩,
      N'.datum.mem_vertexSet_graph _⟩ (f'.toGraphIso.vertexEquiv c) ↔ cl' j = c :=
    fun j c ↦ contractsTo_iff_eq_mk N' f' hfw' j c
  -- the pictures, class by class
  set valid : V(M₀.graph) → Prop := fun c ↦ c.val.1 = W ∧ ¬ M₀.graph.IsDanglingVertex c.val
    with hvalid
  have hP : ∀ c : V(M₀.graph), ∃ P : LocalPicture M₀ c m,
      valid c → N.HasPictureVia f c P ∧ N'.HasPictureVia f' c P := fun c ↦ by
    by_cases hc : valid c
    · obtain ⟨P, hP⟩ := hpic c hc.1 hc.2
      exact ⟨P, fun _ ↦ hP⟩
    · exact ⟨⟨0, fun _ ↦ 0, Fin.elim0, Fin.elim0, fun _ ↦ 0⟩, fun h' ↦ absurd h' hc⟩
  choose P hPc using hP
  have hBN : ∀ c : V(M₀.graph), ∃ (B : Fin ((P c).length + 1) → V(N.datum.graph))
      (e : Fin (P c).length → E(N.datum.graph)), valid c →
      Function.Injective B ∧ Function.Injective e ∧
      (∀ A, A ∈ Set.range B ↔ N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv c) ∧
        ¬ N.datum.graph.IsDanglingVertex A.val) ∧
      (∀ z, z ∈ Set.range e ↔ z ∈ N.edgesAboveInto (f.toGraphIso.vertexEquiv c) ∧
        ¬ N.datum.graph.IsDanglingEdge z.val) ∧
      (∀ i, N.datum.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val) ∧
      (∀ i, N.datum.vertexIndex (B i) = (P c).vertexSize i) ∧
      (∀ i, N.datum.edgeIndex (e i) = (P c).edgeSize i) ∧
      (∀ i, ∃ h : E(combinatorialType N.datum.graph), (e i).val ∈ h.val ∧
        N.labelling.source h = (P c).edgeLabel i) ∧
      ∀ (z : M₀.graph.ndEdges c.val) (s : E(N.tree.contract {N.edge.val})) (j : Fin d),
        f.graphEdge z.val.val = ⟨s, Quotient.mk _ j⟩ →
        N.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ (B ((P c).attach z)).val :=
    fun c ↦ by
      by_cases hc : valid c
      · obtain ⟨B, e, hp⟩ := (hPc c hc).1
        exact ⟨B, e, fun _ ↦ hp⟩
      · exact ⟨fun _ ↦ ⟨⟨x, Quotient.mk _ c.val.2.out⟩, N.datum.mem_vertexSet_graph _⟩,
          fun _ ↦ ⟨⟨N.edge, Quotient.mk _ c.val.2.out⟩, N.datum.mem_edgeSet_graph' _⟩,
          fun h' ↦ absurd h' hc⟩
  choose BN eN hBN using hBN
  have hBN' : ∀ c : V(M₀.graph), ∃ (B : Fin ((P c).length + 1) → V(N'.datum.graph))
      (e : Fin (P c).length → E(N'.datum.graph)), valid c →
      Function.Injective B ∧ Function.Injective e ∧
      (∀ A, A ∈ Set.range B ↔ N'.limit.ContractsTo N'.datum A (f'.toGraphIso.vertexEquiv c) ∧
        ¬ N'.datum.graph.IsDanglingVertex A.val) ∧
      (∀ z, z ∈ Set.range e ↔ z ∈ N'.edgesAboveInto (f'.toGraphIso.vertexEquiv c) ∧
        ¬ N'.datum.graph.IsDanglingEdge z.val) ∧
      (∀ i, N'.datum.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val) ∧
      (∀ i, N'.datum.vertexIndex (B i) = (P c).vertexSize i) ∧
      (∀ i, N'.datum.edgeIndex (e i) = (P c).edgeSize i) ∧
      (∀ i, ∃ h : E(combinatorialType N'.datum.graph), (e i).val ∈ h.val ∧
        N'.labelling.source h = (P c).edgeLabel i) ∧
      ∀ (z : M₀.graph.ndEdges c.val) (s : E(N'.tree.contract {N'.edge.val})) (j : Fin d),
        f'.graphEdge z.val.val = ⟨s, Quotient.mk _ j⟩ →
        N'.datum.graph.Inc ⟨ofContractEdge s, Quotient.mk _ j⟩ (B ((P c).attach z)).val :=
    fun c ↦ by
      by_cases hc : valid c
      · obtain ⟨B, e, hp⟩ := (hPc c hc).2
        exact ⟨B, e, fun _ ↦ hp⟩
      · exact ⟨fun _ ↦ ⟨⟨x', Quotient.mk _ c.val.2.out⟩, N'.datum.mem_vertexSet_graph _⟩,
          fun _ ↦ ⟨⟨N'.edge, Quotient.mk _ c.val.2.out⟩, N'.datum.mem_edgeSet_graph' _⟩,
          fun h' ↦ absurd h' hc⟩
  choose BN' eN' hBN' using hBN'
  -- the labels
  obtain ⟨vx, hvx⟩ := exists_index cl (fun c ↦ (P c).length) BN valid
    (fun c hc ↦ (hBN c hc).1) fun j ↦ ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
  obtain ⟨vy, hvy⟩ := exists_index cl (fun c ↦ (P c).length) BN valid
    (fun c hc ↦ (hBN c hc).1) fun j ↦ ⟨⟨y, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
  obtain ⟨vx', hvx'⟩ := exists_index cl' (fun c ↦ (P c).length) BN' valid
    (fun c hc ↦ (hBN' c hc).1) fun j ↦ ⟨⟨x', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩
  obtain ⟨vy', hvy'⟩ := exists_index cl' (fun c ↦ (P c).length) BN' valid
    (fun c hc ↦ (hBN' c hc).1) fun j ↦ ⟨⟨y', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩
  have hcy : ∀ j c, N.limit.ContractsTo N.datum ⟨⟨y, Quotient.mk _ j⟩,
      N.datum.mem_vertexSet_graph _⟩ (f.toGraphIso.vertexEquiv c) ↔ cl j = c :=
    fun j c ↦ (contractsTo_sheet_iff hxy j _).trans (hcx j c)
  have hcy' : ∀ j c, N'.limit.ContractsTo N'.datum ⟨⟨y', Quotient.mk _ j⟩,
      N'.datum.mem_vertexSet_graph _⟩ (f'.toGraphIso.vertexEquiv c) ↔ cl' j = c :=
    fun j c ↦ (contractsTo_sheet_iff hxy' j _).trans (hcx' j c)
  -- the specifications of the labels, class by class
  have spec : ∀ {c} (_ : valid c) (vz : Fin d → Option ℕ) (z : V(N.tree)),
      (∀ j, valid (cl j) →
        (∀ k : Fin ((P (cl j)).length + 1), vz j = some k.val ↔
          BN (cl j) k = ⟨⟨z, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩) ∧
        ∀ n, vz j = some n → n < (P (cl j)).length + 1) →
      (∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
        (f.toGraphIso.vertexEquiv c) → ∀ k : Fin ((P c).length + 1),
        (vz j = some k.val ↔ BN c k = ⟨⟨z, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩)) ∧
      (∀ j, N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩
        (f.toGraphIso.vertexEquiv c) → ∀ n, vz j = some n → n < (P c).length + 1) := by
    intro c hc vz z hvz
    refine ⟨fun j hj k ↦ ?_, fun j hj n hn ↦ ?_⟩
    · obtain rfl := (hcx j c).mp hj
      exact (hvz j hc).1 k
    · obtain rfl := (hcx j c).mp hj
      exact (hvz j hc).2 n hn
  have spec' : ∀ {c} (_ : valid c) (vz : Fin d → Option ℕ) (z : V(N'.tree)),
      (∀ j, valid (cl' j) →
        (∀ k : Fin ((P (cl' j)).length + 1), vz j = some k.val ↔
          BN' (cl' j) k = ⟨⟨z, Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩) ∧
        ∀ n, vz j = some n → n < (P (cl' j)).length + 1) →
      (∀ j, N'.limit.ContractsTo N'.datum ⟨⟨x', Quotient.mk _ j⟩,
        N'.datum.mem_vertexSet_graph _⟩ (f'.toGraphIso.vertexEquiv c) →
        ∀ k : Fin ((P c).length + 1), (vz j = some k.val ↔
          BN' c k = ⟨⟨z, Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩)) ∧
      (∀ j, N'.limit.ContractsTo N'.datum ⟨⟨x', Quotient.mk _ j⟩,
        N'.datum.mem_vertexSet_graph _⟩ (f'.toGraphIso.vertexEquiv c) →
        ∀ n, vz j = some n → n < (P c).length + 1) := by
    intro c hc vz z hvz
    refine ⟨fun j hj k ↦ ?_, fun j hj n hn ↦ ?_⟩
    · obtain rfl := (hcx' j c).mp hj
      exact (hvz j hc).1 k
    · obtain rfl := (hcx' j c).mp hj
      exact (hvz j hc).2 n hn
  -- the cells have the same sizes
  have hcount : ∀ κ : V(M₀.graph) × Option ℕ × Option ℕ,
      Nat.card {j // valid (cl j) ∧ (cl j, vx j, vy j) = κ} =
        Nat.card {j // valid (cl' j) ∧ (cl' j, vx' j, vy' j) = κ} := by
    rintro ⟨c, a, b⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
    by_cases hc : valid c
    · have e1 : (Finset.univ.filter fun j ↦ valid (cl j) ∧ (cl j, vx j, vy j) = (c, a, b)) =
          Finset.univ.filter fun j ↦ N.limit.ContractsTo N.datum ⟨⟨x, Quotient.mk _ j⟩,
            N.datum.mem_vertexSet_graph _⟩ (f.toGraphIso.vertexEquiv c) ∧ vx j = a ∧ vy j = b := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, hcx j c]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hc, h1, h2⟩⟩
      have e2 : (Finset.univ.filter fun j ↦ valid (cl' j) ∧ (cl' j, vx' j, vy' j) = (c, a, b)) =
          Finset.univ.filter fun j ↦ N'.limit.ContractsTo N'.datum ⟨⟨x', Quotient.mk _ j⟩,
            N'.datum.mem_vertexSet_graph _⟩ (f'.toGraphIso.vertexEquiv c) ∧
            vx' j = a ∧ vy' j = b := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, hcx' j c]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hc, h1, h2⟩⟩
      rw [e1, e2]
      obtain ⟨hB, he, hBr, her, hl, hsz, hesz, -, hatt⟩ := hBN c hc
      obtain ⟨hB', he', hBr', her', hl', hsz', hesz', -, hatt'⟩ := hBN' c hc
      have hA : ¬ N.limit.graph.IsDanglingVertex (f.toGraphIso.vertexEquiv c).val :=
        (N.isDanglingVertex_vertexEquiv_iff f c).not.mpr hc.2
      have hA' : ¬ N'.limit.graph.IsDanglingVertex (f'.toGraphIso.vertexEquiv c).val :=
        (N'.isDanglingVertex_vertexEquiv_iff f' c).not.mpr hc.2
      obtain ⟨hvx₁, hvx₂⟩ := spec hc vx x hvx
      obtain ⟨hvy₁, hvy₂⟩ := spec hc vy y hvy
      obtain ⟨hvx'₁, hvx'₂⟩ := spec' hc vx' x' hvx'
      obtain ⟨hvy'₁, hvy'₂⟩ := spec' hc vy' y' hvy'
      exact card_label_eq hxy hxy' hgN hgN' hdngN hdngN' hA hA' hB he hBr her hl hsz hesz
        hB' he' hBr' her' hl' hsz' hesz'
        (fst_eq_or_eq_of_mem_range h huv hg hcmM hcmN hxy hc.1 hBr)
        (fst_eq_or_eq_of_mem_range h huv hg hcmM hcmN' hxy' hc.1 hBr')
        (fst_eq_iff_of_side_eq h huv hg hcmM hcmN hcmN' hxy hxy' hS hc.1 hc.2 hBr her hl hatt
          hBr' her' hl' hatt')
        hvx₁ hvx₂ hvy₁ hvy₂ hvx'₁ hvx'₂ hvy'₁ hvy'₂ a b
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ⟨h1, h2⟩ ↦
          hc ((Prod.mk.injEq _ _ _ _ ▸ h2 : _).1 ▸ h1)),
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ⟨h1, h2⟩ ↦
          hc ((Prod.mk.injEq _ _ _ _ ▸ h2 : _).1 ▸ h1))]
  obtain ⟨π, hπQ, hπℓ⟩ := exists_perm_label hcount
  have hπc : ∀ j, valid (cl j) → cl' (π j) = cl j := fun j hj ↦ (Prod.mk.injEq _ _ _ _ ▸ hπℓ j hj).1
  have hπx : ∀ j, valid (cl j) → vx' (π j) = vx j := fun j hj ↦ by
    have := hπℓ j hj
    simp only [Prod.mk.injEq] at this
    exact this.2.1
  have hπy : ∀ j, valid (cl j) → vy' (π j) = vy j := fun j hj ↦ by
    have := hπℓ j hj
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  -- sheets of one class of `G₀` are related over `w₀` in the pulled-back limit of `N'`
  have hrel' : ∀ a b, cl' a = cl' b →
      (N'.limit.comap f'.tree M₀.isTree).vertexRel W a b := fun a b hab ↦ by
    have h1 := (Setoid.sigma_mk_eq_mk_iff.mp (congrArg Subtype.val hab)).2
    have h2 := (f'.vertexRel_iff W _ _).mp h1
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    exact h2
  have hψcl : ∀ j, cl' (ψ.vertexPerm W j) = cl j := fun j ↦ by
    have h1 := hψvp W ((f.vertexPerm W).symm j)
    rw [Equiv.apply_symm_apply] at h1
    simp only [cl', cl, h1, Equiv.symm_apply_apply]
  have hval : ∀ j, ¬ M₀.graph.IsDanglingVertex (⟨W, Quotient.mk _ ((f.vertexPerm W).symm j)⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) → valid (cl j) :=
    fun j hj ↦ ⟨rfl, hj⟩
  have hBr : ∀ c, valid c → ∀ A, A ∈ Set.range (BN c) ↔
      N.limit.ContractsTo N.datum A (f.toGraphIso.vertexEquiv c) ∧
      ¬ N.datum.graph.IsDanglingVertex A.val := fun c hc ↦ (hBN c hc).2.2.1
  have hBr' : ∀ c, valid c → ∀ A, A ∈ Set.range (BN' c) ↔
      N'.limit.ContractsTo N'.datum A (f'.toGraphIso.vertexEquiv c) ∧
      ¬ N'.datum.graph.IsDanglingVertex A.val := fun c hc ↦ (hBN' c hc).2.2.1
  -- `π` carries the relations over the ends
  have hπrel : ∀ (vz vz' : Fin d → Option ℕ), (∀ j, valid (cl j) → vz' (π j) = vz j) →
      ∀ j k, valid (cl j) → valid (cl k) →
      ((j = k ∨ (cl j = cl k ∧ ∃ n, vz j = some n ∧ vz k = some n)) ↔
        (π j = π k ∨ (cl' (π j) = cl' (π k) ∧ ∃ n, vz' (π j) = some n ∧ vz' (π k) = some n))) :=
    fun vz vz' hπz j k hj hk ↦ by
      rw [hπc j hj, hπc k hk, hπz j hj, hπz k hk, π.injective.eq_iff]
  -- the relations over the ends of `N'` in labels
  have hrz' : ∀ (z' : V(N'.tree)) (vz' : Fin d → Option ℕ),
      (∀ j c, N'.limit.ContractsTo N'.datum ⟨⟨z', Quotient.mk _ j⟩,
        N'.datum.mem_vertexSet_graph _⟩ (f'.toGraphIso.vertexEquiv c) ↔ cl' j = c) →
      (∀ j, valid (cl' j) →
        (∀ k : Fin ((P (cl' j)).length + 1), vz' j = some k.val ↔
          BN' (cl' j) k = ⟨⟨z', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩) ∧
        ∀ n, vz' j = some n → n < (P (cl' j)).length + 1) →
      ∀ a b, valid (cl' a) → cl' a = cl' b → ∀ n, vz' a = some n → vz' b = some n →
        N'.datum.vertexRel z' a b := fun z' vz' hcz' hvz' a b ha hab n hn hn' ↦
    (vertexRel_iff_label N' f' z' hdngN' cl' _ BN' valid hcz' hBr' hvz' ha).mpr
      (.inr ⟨hab, n, hn, hn'⟩)
  -- `ψ_e` keeps the classes of the sheets
  have hψe_cl : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val W.val →
      ∀ j, cl' (ψ.edgePerm e j) = cl j := fun e he j ↦ by
    have h1 := ψ.vertexRel_vertexPerm_edgePerm hψv hψe W e he j
    have h2 : cl' (ψ.edgePerm e j) = cl' (ψ.vertexPerm W j) := by
      refine Subtype.ext (Setoid.sigma_mk_eq_mk_iff.mpr ⟨rfl, ?_⟩)
      have := (f'.vertexRel_iff W ((f'.vertexPerm W).symm (ψ.edgePerm e j))
        ((f'.vertexPerm W).symm (ψ.vertexPerm W j))).mpr
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact this ((N'.limit.comap f'.tree M₀.isTree).vertexRel W |>.iseqv.symm h1)
    rw [h2, hψcl]
  -- `ψ_e` keeps the dangling edges
  have hψd : ∀ (e : E(T.contract {t.val})) j,
      (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingEdge
          ⟨e, Quotient.mk _ (ψ.edgePerm e j)⟩ ↔
        N.datum.graph.IsDanglingEdge ⟨ofContractEdge (f.tree.edgeEquiv e), Quotient.mk _ j⟩ :=
    fun e j ↦ by
      rw [← isDanglingEdge_comap_iff N f hgN e j, ← ψ.isDanglingEdge_graphEdge_iff,
        Iso.graphEdge_mk, W4.sigma_mk_congr (hψe e)]
  have hattach : ∀ c₁ c₂ (_ : c₁ = c₂) (z₁ : M₀.graph.ndEdges c₁.val)
      (z₂ : M₀.graph.ndEdges c₂.val), z₁.val.val = z₂.val.val →
      ((P c₁).attach z₁).val = ((P c₂).attach z₂).val := by
    intro c₁ c₂ h z₁ z₂ hz
    subst h
    rw [show z₁ = z₂ from Subtype.ext (Subtype.ext hz)]
  -- the move at one edge `e` of `T₀` at `w₀`, lifted to the ends `z`, `z'`
  have hτz : ∀ (e : E(T.contract {t.val})) (z : V(N.tree)) (z' : V(N'.tree))
      (vz vz' : Fin d → Option ℕ),
      (∀ j c, N.limit.ContractsTo N.datum ⟨⟨z, Quotient.mk _ j⟩,
        N.datum.mem_vertexSet_graph _⟩ (f.toGraphIso.vertexEquiv c) ↔ cl j = c) →
      (∀ j c, N'.limit.ContractsTo N'.datum ⟨⟨z', Quotient.mk _ j⟩,
        N'.datum.mem_vertexSet_graph _⟩ (f'.toGraphIso.vertexEquiv c) ↔ cl' j = c) →
      (∀ j, valid (cl j) →
        (∀ k : Fin ((P (cl j)).length + 1), vz j = some k.val ↔
          BN (cl j) k = ⟨⟨z, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩) ∧
        ∀ n, vz j = some n → n < (P (cl j)).length + 1) →
      (∀ j, valid (cl' j) →
        (∀ k : Fin ((P (cl' j)).length + 1), vz' j = some k.val ↔
          BN' (cl' j) k = ⟨⟨z', Quotient.mk _ j⟩, N'.datum.mem_vertexSet_graph _⟩) ∧
        ∀ n, vz' j = some n → n < (P (cl' j)).length + 1) →
      (∀ j, valid (cl j) → vz' (π j) = vz j) →
      (∀ c, valid c → ∀ k, (BN c k).val.1 = z ↔ (BN' c k).val.1 = z') →
      (T.contract {t.val}).Inc e.val W.val →
      N.tree.Inc (ofContractEdge (f.tree.edgeEquiv e)).val z.val →
      N'.tree.Inc (ofContractEdge (f'.tree.edgeEquiv e)).val z'.val →
      ∃ τe : Equiv.Perm (Fin d), (∀ k, τe k ≠ k →
        valid (cl' k) ∧ (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingEdge
          ⟨e, Quotient.mk _ k⟩) ∧
        ∀ j, valid (cl j) → N'.datum.vertexRel z' (π j) (τe (ψ.edgePerm e j)) := by
    intro e z z' vz vz' hcz hcz' hvz hvz' hπz hsd heW hez hez'
    set Y : Fin d → Prop := fun k ↦ valid (cl' k) ∧
      (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ with hY
    set μ : Fin d → (V(M₀.graph) × ℕ) ⊕ Fin d :=
      fun k ↦ (vz' k).elim (.inr k) fun n ↦ .inl (cl' k, n) with hμ
    set lam : Fin d → (V(M₀.graph) × ℕ) ⊕ Fin d := fun k ↦
      (vz ((ψ.edgePerm e).symm k)).elim (.inr (π ((ψ.edgePerm e).symm k)))
        fun n ↦ .inl (cl ((ψ.edgePerm e).symm k), n) with hlam
    -- a dangling vertex over `z` (`z'`) has its lifted edge dangling
    have hdz : ∀ j, valid (cl j) → vz j = none →
        N.datum.graph.IsDanglingEdge ⟨ofContractEdge (f.tree.edgeEquiv e), Quotient.mk _ j⟩ :=
      fun j hj hn ↦ by
        have hd : N.datum.graph.IsDanglingVertex ⟨z, Quotient.mk _ j⟩ := by
          by_contra hnd
          obtain ⟨k, hk⟩ := (hBr _ hj _).mpr ⟨(hcz j _).mpr rfl, hnd⟩
          rw [((hvz j hj).1 k).mpr hk] at hn
          exact absurd hn (Option.some_ne_none _)
        exact hd.2 _ (N.datum.graph_inc.mpr ⟨hez, j, rfl, rfl⟩)
    have hdz' : ∀ k, valid (cl' k) → vz' k = none →
        (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ :=
      fun k hk hn ↦ by
        have hd : N'.datum.graph.IsDanglingVertex ⟨z', Quotient.mk _ k⟩ := by
          by_contra hnd
          obtain ⟨m, hm⟩ := (hBr' _ hk _).mpr ⟨(hcz' k _).mpr rfl, hnd⟩
          rw [((hvz' k hk).1 m).mpr hm] at hn
          exact absurd hn (Option.some_ne_none _)
        exact (isDanglingEdge_comap_iff N' f' hgN' e k).mpr
          (hd.2 _ (N'.datum.graph_inc.mpr ⟨hez', k, rfl, rfl⟩))
    -- `Y` read in the coordinates of `N`
    have hYψ : ∀ j, Y (ψ.edgePerm e j) ↔ valid (cl j) ∧
        N.datum.graph.IsDanglingEdge ⟨ofContractEdge (f.tree.edgeEquiv e), Quotient.mk _ j⟩ :=
      fun j ↦ by rw [hY]; simp only; rw [hψe_cl e heW j, hψd]
    have hcount : ∀ κ, Nat.card {k // Y k ∧ lam k = κ} = Nat.card {k // Y k ∧ μ k = κ} := by
      intro κ
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Fintype.card_subtype]
      have hpsi : ∀ k, ψ.edgePerm e ((ψ.edgePerm e).symm k) = k := Equiv.apply_symm_apply _
      rcases κ with ⟨c, n⟩ | k₀
      · -- the sheets of a picture vertex `B_n` over `z` with a dangling lifted edge
        have hL : (Finset.univ.filter fun k ↦ Y k ∧ lam k = .inl (c, n)).card =
            (Finset.univ.filter fun j ↦ (valid (cl j) ∧ N.datum.graph.IsDanglingEdge
              ⟨ofContractEdge (f.tree.edgeEquiv e), Quotient.mk _ j⟩) ∧
              vz j = some n ∧ cl j = c).card := by
          refine Finset.card_nbij' (fun k ↦ (ψ.edgePerm e).symm k) (fun j ↦ ψ.edgePerm e j)
            (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k _ ↦ Equiv.apply_symm_apply _ _)
            (fun j _ ↦ Equiv.symm_apply_apply _ _)
          · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk ⊢
            obtain ⟨hYk, hl⟩ := hk
            rw [← hpsi k, hYψ] at hYk
            refine ⟨hYk, ?_⟩
            simp only [hlam] at hl
            rcases hv : vz ((ψ.edgePerm e).symm k) with _ | n'
            · simp only [hv, Option.elim_none, reduceCtorEq] at hl
            · simp only [hv, Option.elim_some, Sum.inl.injEq, Prod.mk.injEq] at hl
              exact ⟨hl.2 ▸ rfl, hl.1⟩
          · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
            obtain ⟨hYj, hv, hc⟩ := hj
            refine ⟨(hYψ j).mpr hYj, ?_⟩
            simp only [hlam, Equiv.symm_apply_apply, hv, Option.elim_some, hc]
        have hR : (Finset.univ.filter fun k ↦ Y k ∧ μ k = .inl (c, n)).card =
            (Finset.univ.filter fun k ↦ (valid (cl' k) ∧
              N'.datum.graph.IsDanglingEdge
                ⟨ofContractEdge (f'.tree.edgeEquiv e), Quotient.mk _ k⟩) ∧
              vz' k = some n ∧ cl' k = c).card := by
          congr 1
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hY, hμ,
            isDanglingEdge_comap_iff N' f' hgN' e k]
          rcases hv : vz' k with _ | n'
          · simp only [Option.elim_none, reduceCtorEq, and_false, false_and]
          · simp only [Option.elim_some, Sum.inl.injEq, Prod.mk.injEq, Option.some.injEq]
            exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩⟩
        rw [hL, hR]
        by_cases hcn : valid c ∧ n < (P c).length + 1
        · obtain ⟨hc, hn⟩ := hcn
          set mm : Fin ((P c).length + 1) := ⟨n, hn⟩
          obtain ⟨hB₀, -, hBr₀, -, -, hsz₀, -, -, hatt₀⟩ := hBN c hc
          obtain ⟨hB₀', -, hBr₀', -, -, hsz₀', -, -, hatt₀'⟩ := hBN' c hc
          have hL' : (Finset.univ.filter fun j ↦ (valid (cl j) ∧ N.datum.graph.IsDanglingEdge
              ⟨ofContractEdge (f.tree.edgeEquiv e), Quotient.mk _ j⟩) ∧
              vz j = some n ∧ cl j = c) = Finset.univ.filter fun j ↦
              (⟨⟨z, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) =
                BN c mm ∧ N.datum.graph.IsDanglingEdge
                  ⟨ofContractEdge (f.tree.edgeEquiv e), Quotient.mk _ j⟩ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨hj, hd⟩, hv, rfl⟩
              exact ⟨(((hvz j hj).1 mm).mp hv).symm, hd⟩
            · rintro ⟨hm, hd⟩
              have hcj : cl j = c := (hcz j c).mp (hm ▸ ((hBr₀ _).mp ⟨mm, rfl⟩).1)
              subst hcj
              exact ⟨⟨hc, hd⟩, ((hvz j hc).1 mm).mpr hm.symm, rfl⟩
          have hR' : (Finset.univ.filter fun k ↦ (valid (cl' k) ∧
              N'.datum.graph.IsDanglingEdge
                ⟨ofContractEdge (f'.tree.edgeEquiv e), Quotient.mk _ k⟩) ∧
              vz' k = some n ∧ cl' k = c) = Finset.univ.filter fun k ↦
              (⟨⟨z', Quotient.mk _ k⟩, N'.datum.mem_vertexSet_graph _⟩ : V(N'.datum.graph)) =
                BN' c mm ∧ N'.datum.graph.IsDanglingEdge
                  ⟨ofContractEdge (f'.tree.edgeEquiv e), Quotient.mk _ k⟩ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨hk, hd⟩, hv, rfl⟩
              exact ⟨(((hvz' k hk).1 mm).mp hv).symm, hd⟩
            · rintro ⟨hm, hd⟩
              have hck : cl' k = c := (hcz' k c).mp (hm ▸ ((hBr₀' _).mp ⟨mm, rfl⟩).1)
              subst hck
              exact ⟨⟨hc, hd⟩, ((hvz' k hc).1 mm).mpr hm.symm, rfl⟩
          rw [hL', hR']
          -- split the sheets of `B_n` by the lifted edge
          have hsplit := Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter fun j : Fin d ↦
              (⟨⟨z, Quotient.mk _ j⟩, N.datum.mem_vertexSet_graph _⟩ : V(N.datum.graph)) =
                BN c mm)
            (fun j ↦ N.datum.graph.IsDanglingEdge
              ⟨ofContractEdge (f.tree.edgeEquiv e), Quotient.mk _ j⟩)
          have hsplit' := Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter fun k : Fin d ↦
              (⟨⟨z', Quotient.mk _ k⟩, N'.datum.mem_vertexSet_graph _⟩ : V(N'.datum.graph)) =
                BN' c mm)
            (fun k ↦ N'.datum.graph.IsDanglingEdge
              ⟨ofContractEdge (f'.tree.edgeEquiv e), Quotient.mk _ k⟩)
          rw [Finset.filter_filter, Finset.filter_filter, card_filter_vertex_eq] at hsplit
          rw [Finset.filter_filter, Finset.filter_filter, card_filter_vertex_eq] at hsplit'
          by_cases hz : (BN c mm).val.1 = z
          · have hz' : (BN' c mm).val.1 = z' := (hsd c hc mm).mp hz
            have e1 := card_cell_edge_nd hgN hB₀ hBr₀ hatt₀ hez hz
            have e2 := card_cell_edge_nd hgN' hB₀' hBr₀' hatt₀' hez' hz'
            rw [ite_eq_left_of_eq_true _ _ (eq_true hz), e1, hsz₀] at hsplit
            rw [ite_eq_left_of_eq_true _ _ (eq_true hz'), e2, hsz₀'] at hsplit'
            omega
          · have hz' : ¬ (BN' c mm).val.1 = z' := fun h' ↦ hz ((hsd c hc mm).mpr h')
            rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hsplit
            rw [ite_eq_right_of_eq_false _ _ (eq_false hz')] at hsplit'
            omega
        · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_),
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)]
          · rintro k - ⟨⟨hk, -⟩, hv, rfl⟩
            exact hcn ⟨hk, (hvz' k hk).2 n hv⟩
          · rintro j - ⟨⟨hj, -⟩, hv, rfl⟩
            exact hcn ⟨hj, (hvz j hj).2 n hv⟩
      · -- a dangling vertex over `z'`: one sheet on each side, or none
        set j₀ := π.symm k₀
        have hk₀ : π j₀ = k₀ := Equiv.apply_symm_apply _ _
        have hC : (valid (cl j₀) ∧ vz j₀ = none) ↔ (valid (cl' k₀) ∧ vz' k₀ = none) := by
          rw [← hk₀]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hπQ j₀).mp h1, (hπz j₀ h1).trans h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨(hπQ j₀).mpr h1, (hπz j₀ ((hπQ j₀).mpr h1)).symm.trans h2⟩⟩
        have hLs : (Finset.univ.filter fun k ↦ Y k ∧ lam k = .inr k₀) =
            if valid (cl' k₀) ∧ vz' k₀ = none then {ψ.edgePerm e j₀} else ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hYk, hl⟩
            simp only [hlam] at hl
            rcases hv : vz ((ψ.edgePerm e).symm k) with _ | n'
            · simp only [hv, Option.elim_none, Sum.inr.injEq] at hl
              have hj : (ψ.edgePerm e).symm k = j₀ := π.eq_symm_apply.mpr hl
              rw [← hpsi k, hYψ, hj] at hYk
              have hc := hC.mp ⟨hYk.1, hj ▸ hv⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true hc), Finset.mem_singleton, ← hj, hpsi]
            · simp only [hv, Option.elim_some, reduceCtorEq] at hl
          · split_ifs with hc
            · rw [Finset.mem_singleton]
              rintro rfl
              obtain ⟨h1, h2⟩ := hC.mpr hc
              refine ⟨(hYψ j₀).mpr ⟨h1, hdz j₀ h1 h2⟩, ?_⟩
              simp only [hlam, Equiv.symm_apply_apply, h2, Option.elim_none, hk₀]
            · simp
        have hRs : (Finset.univ.filter fun k ↦ Y k ∧ μ k = .inr k₀) =
            if valid (cl' k₀) ∧ vz' k₀ = none then {k₀} else ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hYk, hm⟩
            simp only [hμ] at hm
            rcases hv : vz' k with _ | n'
            · simp only [hv, Option.elim_none, Sum.inr.injEq] at hm
              subst hm
              rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hYk.1, hv⟩), Finset.mem_singleton]
            · simp only [hv, Option.elim_some, reduceCtorEq] at hm
          · split_ifs with hc
            · rw [Finset.mem_singleton]
              rintro rfl
              exact ⟨⟨hc.1, hdz' k hc.1 hc.2⟩, by simp only [hμ, hc.2, Option.elim_none]⟩
            · simp
        rw [hLs, hRs]
        split_ifs <;> simp
    obtain ⟨τe, hmv, hτY⟩ := exists_perm_label_of_subtype hcount
    refine ⟨τe, fun k hk ↦ hmv k hk, fun j hj ↦ ?_⟩
    by_cases hd : N.datum.graph.IsDanglingEdge
      ⟨ofContractEdge (f.tree.edgeEquiv e), Quotient.mk _ j⟩
    · -- a moved sheet: `τ_e` puts it in the class of `π j` over `z'`
      have hYj : Y (ψ.edgePerm e j) := (hYψ j).mpr ⟨hj, hd⟩
      obtain ⟨-, hμτ⟩ := hτY _ hYj
      have hlj : lam (ψ.edgePerm e j) = (vz j).elim (.inr (π j)) fun n ↦ .inl (cl j, n) := by
        simp only [hlam, Equiv.symm_apply_apply]
      rw [hlj] at hμτ
      rcases hvzj : vz j with _ | n
      · rw [hvzj] at hμτ
        rcases hv : vz' (τe (ψ.edgePerm e j)) with _ | n'
        · simp only [hμ, hv, Option.elim_none, Sum.inr.injEq] at hμτ
          rw [hμτ]
        · simp only [hμ, hv, Option.elim_some, Option.elim_none, reduceCtorEq] at hμτ
      · rw [hvzj] at hμτ
        rcases hv : vz' (τe (ψ.edgePerm e j)) with _ | n'
        · simp only [hμ, hv, Option.elim_some, Option.elim_none, reduceCtorEq] at hμτ
        · simp only [hμ, hv, Option.elim_some, Sum.inl.injEq, Prod.mk.injEq] at hμτ
          obtain ⟨hc', rfl⟩ := hμτ
          exact hrz' z' vz' hcz' hvz' (π j) _ ((hπQ j).mp hj) ((hπc j hj).trans hc'.symm) n'
            ((hπz j hj).trans hvzj) hv
    · -- a fixed sheet, on an edge of `G₀` attached to the same picture vertex
      have hfix : τe (ψ.edgePerm e j) = ψ.edgePerm e j := by
        by_contra hne
        exact hd ((hYψ j).mp (hmv _ hne)).2
      rw [hfix]
      have hZnd : ¬ N.datum.graph.IsDanglingVertex ⟨z, Quotient.mk _ j⟩ :=
        not_isDanglingVertex_of_inc (by
          rw [edgeSet_deleteDangling]; exact ⟨N.datum.mem_edgeSet_graph' _, hd⟩)
          (N.datum.graph_inc.mpr ⟨hez, j, rfl, rfl⟩)
      obtain ⟨m, hm⟩ := (hBr _ hj _).mpr ⟨(hcz j _).mpr rfl, hZnd⟩
      obtain ⟨hB₀, -, hBr₀, -, -, -, -, -, hatt₀⟩ := hBN (cl j) hj
      obtain ⟨zz, hzz, hzm⟩ :=
        exists_attach_of_not_isDanglingEdge hgN hB₀ hBr₀ hatt₀ hez hm.symm hd
      set k := ψ.edgePerm e j with hkdef
      have hk : cl' k = cl j := hψe_cl e heW j
      have hkv : valid (cl' k) := hk ▸ hj
      have hndk : ¬ N'.datum.graph.IsDanglingEdge
          ⟨ofContractEdge (f'.tree.edgeEquiv e), Quotient.mk _ k⟩ := fun hd' ↦
        hd ((hYψ j).mp ⟨hkv, (isDanglingEdge_comap_iff N' f' hgN' e k).mpr hd'⟩).2
      have hZnd' : ¬ N'.datum.graph.IsDanglingVertex ⟨z', Quotient.mk _ k⟩ :=
        not_isDanglingVertex_of_inc (by
          rw [edgeSet_deleteDangling]; exact ⟨N'.datum.mem_edgeSet_graph' _, hndk⟩)
          (N'.datum.graph_inc.mpr ⟨hez', k, rfl, rfl⟩)
      obtain ⟨m', hm'⟩ := (hBr' _ hkv _).mpr ⟨(hcz' k _).mpr rfl, hZnd'⟩
      obtain ⟨hB₀', -, hBr₀', -, -, -, -, -, hatt₀'⟩ := hBN' (cl' k) hkv
      obtain ⟨zz', hzz', hzm'⟩ :=
        exists_attach_of_not_isDanglingEdge hgN' hB₀' hBr₀' hatt₀' hez' hm'.symm hndk
      have hsheet : (f'.edgePerm e).symm k = (f.edgePerm e).symm j := by
        have h1 := hψep e ((f.edgePerm e).symm j)
        rw [Equiv.apply_symm_apply] at h1
        rw [hkdef, h1, Equiv.symm_apply_apply]
      have hmm : m'.val = m.val := by
        rw [← hzm', ← hzm]
        exact hattach _ _ hk zz' zz (by rw [hzz', hzz, hsheet])
      exact hrz' z' vz' hcz' hvz' (π j) k ((hπQ j).mp hj) ((hπc j hj).trans hk.symm) m.val
        ((hπz j hj).trans (((hvz j hj).1 m).mpr hm)) (hmm ▸ ((hvz' k hkv).1 m').mpr hm')
  -- the ends of the picture vertices correspond
  have hsdx : ∀ c, valid c → ∀ k, (BN c k).val.1 = x ↔ (BN' c k).val.1 = x' := fun c hc k ↦ by
    obtain ⟨-, -, hBr₀, her₀, hl₀, -, -, -, hatt₀⟩ := hBN c hc
    obtain ⟨-, -, hBr₀', her₀', hl₀', -, -, -, hatt₀'⟩ := hBN' c hc
    exact fst_eq_iff_of_side_eq h huv hg hcmM hcmN hcmN' hxy hxy' hS hc.1 hc.2 hBr₀ her₀ hl₀
      hatt₀ hBr₀' her₀' hl₀' hatt₀' k
  have hsdy : ∀ c, valid c → ∀ k, (BN c k).val.1 = y ↔ (BN' c k).val.1 = y' := fun c hc k ↦ by
    have hxy₀ : x ≠ y := fun h' ↦ by
      have : N.tree.Loopless := N.datum.isTree.isForest.loopless
      exact hxy.ne (congrArg Subtype.val h')
    have hxy₀' : x' ≠ y' := fun h' ↦ by
      have : N'.tree.Loopless := N'.datum.isTree.isForest.loopless
      exact hxy'.ne (congrArg Subtype.val h')
    have h1 := fst_eq_or_eq_of_mem_range h huv hg hcmM hcmN hxy hc.1 (hBr c hc) k
    have h2 := fst_eq_or_eq_of_mem_range h huv hg hcmM hcmN' hxy' hc.1 (hBr' c hc) k
    have h3 := hsdx c hc k
    constructor
    · intro hy
      exact h2.resolve_left fun hx' ↦ hxy₀ ((h3.mpr hx').symm.trans hy)
    · intro hy'
      exact h1.resolve_left fun hx ↦ hxy₀' ((h3.mp hx).symm.trans hy')
  -- the moves
  have hτ : ∀ e : E(T.contract {t.val}), ∃ τe : Equiv.Perm (Fin d),
      (∀ k, τe k ≠ k → valid (cl' k) ∧
        (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩) ∧
      ((T.contract {t.val}).Inc e.val W.val ∧ e ∈ N.side f x →
        ∀ j, valid (cl j) → N'.datum.vertexRel x' (π j) (τe (ψ.edgePerm e j))) ∧
      ((T.contract {t.val}).Inc e.val W.val ∧ e ∉ N.side f x →
        ∀ j, valid (cl j) → N'.datum.vertexRel y' (π j) (τe (ψ.edgePerm e j))) := by
    intro e
    by_cases he : (T.contract {t.val}).Inc e.val W.val
    · by_cases hs : e ∈ N.side f x
      · have hs' : e ∈ N'.side f' x' :=
          (show e ∈ N'.side f' x' ∩ W4.edgesAt t u from hS ▸ ⟨hs, he⟩).1
        obtain ⟨τe, h1, h2⟩ := hτz e x x' vx vx' hcx hcx' hvx hvx' hπx hsdx he hs hs'
        exact ⟨τe, h1, fun _ ↦ h2, fun ⟨_, h'⟩ ↦ absurd hs h'⟩
      · have hs' : e ∉ N'.side f' x' := fun h' ↦
          hs (show e ∈ N.side f x ∩ W4.edgesAt t u from hS.symm ▸ ⟨h', he⟩).1
        have hy := (N.mem_side_iff_not_mem_side h huv hg hcmM hcmN f hxy he).mpr hs
        have hy' := (N'.mem_side_iff_not_mem_side h huv hg hcmM hcmN' f' hxy' he).mpr hs'
        obtain ⟨τe, h1, h2⟩ := hτz e y y' vy vy' hcy hcy' hvy hvy' hπy hsdy he hy hy'
        exact ⟨τe, h1, fun ⟨_, h'⟩ ↦ absurd h' hs, fun _ ↦ h2⟩
    · exact ⟨1, fun k hk ↦ absurd rfl hk, fun ⟨h', _⟩ ↦ absurd h' he,
        fun ⟨h', _⟩ ↦ absurd h' he⟩
  choose τ hτ1 hτ2 hτ3 using hτ
  refine ⟨π, τ, fun j hj ↦ hrel' _ _ ((hψcl j).trans (hπc j (hval j hj)).symm),
    fun j k hj hk ↦ ?_, fun j k hj hk ↦ ?_, fun e j hj ↦ ?_, fun e k hk ↦ ?_,
    fun e he hs j hj ↦ hτ2 e ⟨he, hs⟩ j (hval j hj),
    fun e he hs j hj ↦ hτ3 e ⟨he, hs⟩ j (hval j hj)⟩
  · rw [vertexRel_iff_label N f x hdngN cl _ BN valid hcx hBr hvx (hval j hj),
      vertexRel_iff_label N' f' x' hdngN' cl' _ BN' valid hcx' hBr' hvx'
        ((hπQ j).mp (hval j hj))]
    exact hπrel vx vx' hπx j k (hval j hj) (hval k hk)
  · rw [vertexRel_iff_label N f y hdngN cl _ BN valid hcy hBr hvy (hval j hj),
      vertexRel_iff_label N' f' y' hdngN' cl' _ BN' valid hcy' hBr' hvy'
        ((hπQ j).mp (hval j hj))]
    exact hπrel vy vy' hπy j k (hval j hj) (hval k hk)
  · by_contra hne
    exact (hτ1 e j hne).1.2 hj
  · obtain ⟨⟨-, hv⟩, hd⟩ := hτ1 e k hk
    refine ⟨hd, fun hdv ↦ hv ?_⟩
    have h1 := isDanglingVertex_comap_iff N' f' W ((f'.vertexPerm W).symm k)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.mp hdv

/-- Var26, §5, uniqueness of members: two members of `P*(M₀)` with the same side at `w₀` and the
same picture at every non-dangling vertex of `G₀` above `w₀` are one branch. Their normal forms
(`DV19.GluingDatum.W4.exists_normalForm_raw`) are compared by
`DV19.GluingDatum.W2.exists_iso_sat`: the non-dangling classes of `∼w₀` by
`DV19.GluingDatum.CompatibleMember.exists_match`, the dangling ones (singletons) by `ψ_w`. -/
theorem sameBranchVia_of_pictures (h : M₀.IsLimit M) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    {N N' : CompatibleMember L M₀} (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (f' : M₀.Iso N'.limit)
    {x y : V(N.tree)} (hxy : N.tree.IsLink N.edge.val x.val y.val)
    {x' y' : V(N'.tree)} (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val)
    (hS : N.side f x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u)
    (hpic : ∀ A₀ : V(M₀.graph), M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u →
      ¬ M₀.graph.IsDanglingVertex A₀.val →
      ∃ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P ∧ N'.HasPictureVia f' A₀ P) :
    N.SameBranchVia f N' f' := by
  classical
  set W := contractVertex {t.val} u with hW
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hT : (T.contract {t.val}).IsForest := M₀.isTree.isForest
  -- the normal forms, on `T₀` regrown at `w₀` along the common side
  set Sr : Set β := Subtype.val '' (N.side f x ∩ W4.edgesAt t u) with hSrdef
  have hSr : ∀ s : E(T.contract {t.val}), (T.contract {t.val}).Inc s.val W.val →
      (s.val ∈ Sr ↔ s ∈ N.side f x) := fun s hs ↦
    ⟨fun ⟨s', hs', he⟩ ↦ (Subtype.ext he ▸ hs').1, fun h' ↦ ⟨s, ⟨h', hs⟩, rfl⟩⟩
  have hSr' : ∀ s : E(T.contract {t.val}), (T.contract {t.val}).Inc s.val W.val →
      (s.val ∈ Sr ↔ s ∈ N'.side f' x') := fun s hs ↦ by
    rw [hSr s hs]
    exact ⟨fun h' ↦ (show s ∈ N'.side f' x' ∩ W4.edgesAt t u from hS ▸ ⟨h', hs⟩).1,
      fun h' ↦ (show s ∈ N.side f x ∩ W4.edgesAt t u from hS.symm ▸ ⟨h', hs⟩).1⟩
  obtain ⟨D₁, i₁, hi₁t, hi₁s, hi₁p, hD₁v, hD₁e, hD₁u, hD₁n, hD₁t⟩ :=
    W4.exists_normalForm_raw h huv hM hg N hN f hxy Sr hSr
  obtain ⟨D₂, i₂, hi₂t, hi₂s, hi₂p, hD₂v, hD₂e, hD₂u, hD₂n, hD₂t⟩ :=
    W4.exists_normalForm_raw h huv hM hg N' hN' f' hxy' Sr hSr'
  set M₂ := N'.limit.comap f'.tree M₀.isTree
  obtain ⟨hψv, hψe, hψvp, hψep⟩ := W3.psi_facts f f'
  set ψ := f.toComap.symm.trans f'.toComap
  have hdng₂ : M₂.toDTMorphism.DanglingNoGlue := Iso.danglingNoGlue f'.toComap hdng₀
  -- the relations of the members lie below `∼w₀` of their limits
  have hle : ∀ (N₁ : CompatibleMember L M₀) (hN₁ : N₁.datum.InPStar g M₀)
      (f₁ : M₀.Iso N₁.limit) {x₁ y₁ : V(N₁.tree)},
      N₁.tree.IsLink N₁.edge.val x₁.val y₁.val →
      N₁.datum.vertexRel x₁ ≤ (N₁.limit.comap f₁.tree M₀.isTree).vertexRel W ∧
      N₁.datum.vertexRel y₁ ≤ (N₁.limit.comap f₁.tree M₀.isTree).vertexRel W :=
    fun N₁ hN₁ f₁ x₁ y₁ hl ↦ by
      have hsup : N₁.limit.vertexRel (f₁.tree.vertexEquiv W) =
          N₁.datum.vertexRel x₁ ⊔ N₁.datum.vertexRel y₁ := by
        rw [N₁.vertexEquiv_eq_contractVertex h huv hg hcmM hN₁.1.2.2.1 f₁ hl,
          N₁.isLimit.vertexRel_eq, iSup_contractVertex_eq_sup _ hl]
      refine ⟨fun j k h' ↦ ?_, fun j k h' ↦ ?_⟩
      · change N₁.limit.vertexRel (f₁.tree.vertexEquiv W) j k
        rw [hsup]; exact le_sup_left (a := N₁.datum.vertexRel x₁) h'
      · change N₁.limit.vertexRel (f₁.tree.vertexEquiv W) j k
        rw [hsup]; exact le_sup_right (b := N₁.datum.vertexRel y₁) h'
  -- `∼t = ∼x ⊓ ∼y`, from the pictures at every class
  have hpicN : ∀ (N₁ : CompatibleMember L M₀) (hN₁ : N₁.datum.InPStar g M₀)
      (f₁ : M₀.Iso N₁.limit) (i : Fin d), ¬ M₀.graph.IsDanglingVertex
        (⟨W, Quotient.mk _ i⟩ : Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) →
      ∃ P : LocalPicture M₀ ⟨⟨W, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ m,
        N₁.HasPictureVia f₁ _ P := fun N₁ hN₁ f₁ i hi ↦
    exists_hasPictureVia hM hg _ hi N₁ hN₁ f₁
  have hD₁t' : D₁.edgeRel (regrowT W.prop) =
      D₁.vertexRel (regrowU W.prop) ⊓ D₁.vertexRel regrowV := by
    rw [hD₁t, hD₁u, hD₁n]
    exact W4.edgeRel_edge_eq_inf h huv hM hg N hN f (hpicN N hN f) hxy
  have hD₂t' : D₂.edgeRel (regrowT W.prop) =
      D₂.vertexRel (regrowU W.prop) ⊓ D₂.vertexRel regrowV := by
    rw [hD₂t, hD₂u, hD₂n]
    exact W4.edgeRel_edge_eq_inf h huv hM hg N' hN' f' (hpicN N' hN' f') hxy'
  -- the sheets of the non-dangling classes, and the dangling classes (singletons)
  set Q₁ : Fin d → Prop := fun j ↦ ¬ M₀.graph.IsDanglingVertex
    (⟨W, Quotient.mk _ ((f.vertexPerm W).symm j)⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) with hQ₁def
  set Q₂ : Fin d → Prop := fun j ↦ ¬ M₀.graph.IsDanglingVertex
    (⟨W, Quotient.mk _ ((f'.vertexPerm W).symm j)⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) with hQ₂def
  have hM₀rel : ∀ (N₁ : CompatibleMember L M₀) (f₁ : M₀.Iso N₁.limit) j k,
      (N₁.limit.comap f₁.tree M₀.isTree).vertexRel W j k ↔
        M₀.vertexRel W ((f₁.vertexPerm W).symm j) ((f₁.vertexPerm W).symm k) :=
    fun N₁ f₁ j k ↦ by
      rw [f₁.vertexRel_iff W, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
  have hQcl : ∀ (N₁ : CompatibleMember L M₀) (f₁ : M₀.Iso N₁.limit) j k,
      (N₁.limit.comap f₁.tree M₀.isTree).vertexRel W j k →
      (⟨W, Quotient.mk _ ((f₁.vertexPerm W).symm j)⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) =
        ⟨W, Quotient.mk _ ((f₁.vertexPerm W).symm k)⟩ := fun N₁ f₁ j k hjk ↦
    Setoid.sigma_mk_eq_mk_iff.mpr ⟨rfl, (hM₀rel N₁ f₁ j k).mp hjk⟩
  have hsing : ∀ (N₁ : CompatibleMember L M₀) (f₁ : M₀.Iso N₁.limit) j,
      M₀.graph.IsDanglingVertex (⟨W, Quotient.mk _ ((f₁.vertexPerm W).symm j)⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) →
      ∀ k, (N₁.limit.comap f₁.tree M₀.isTree).vertexRel W j k → k = j :=
    fun N₁ f₁ j hd k hjk ↦ (f₁.vertexPerm W).symm.injective
      (M₀.eq_of_vertexRel_of_isDanglingVertex hdng₀ hd ((hM₀rel N₁ f₁ j k).mp hjk))
  have hψQ : ∀ j, (f'.vertexPerm W).symm (ψ.vertexPerm W j) = (f.vertexPerm W).symm j :=
    fun j ↦ by
      have h1 := hψvp W ((f.vertexPerm W).symm j)
      rw [Equiv.apply_symm_apply] at h1
      rw [h1, Equiv.symm_apply_apply]
  have hQ : ∀ j, Q₁ j ↔ Q₂ (ψ.vertexPerm W j) := fun j ↦ by
    simp only [hQ₁def, hQ₂def, hψQ]
  obtain ⟨π, τ, hπw, hπu, hπv, hτ₀, hmoved, hSu, hSv⟩ :=
    exists_match h huv hM hg hN hN' f f' hxy hxy' hS hpic ψ hψv hψe hψvp hψep
  have hinc₂ : ∀ (e : E(T.contract {t.val})), (T.contract {t.val}).Inc e.val W.val → ∀ j,
      M₂.vertexRel W (ψ.vertexPerm W j) (ψ.edgePerm e j) :=
    fun e he j ↦ ψ.vertexRel_vertexPerm_edgePerm hψv hψe W e he j
  obtain ⟨iD, hiDt, hiDe⟩ := W2.exists_iso_sat W.prop hT ψ hψv hψe hD₁v hD₂v hD₁e hD₂e
    (by rw [hD₁u]; exact (hle N hN f hxy).1) (by rw [hD₂u]; exact (hle N' hN' f' hxy').1)
    (by rw [hD₁n]; exact (hle N hN f hxy).2) (by rw [hD₂n]; exact (hle N' hN' f' hxy').2)
    hD₁t' hD₂t' Q₁ Q₂
    (fun j k hjk ↦ by simp only [hQ₁def, hQcl N f j k hjk])
    (fun j k hjk ↦ by simp only [hQ₂def, hQcl N' f' j k hjk])
    hQ (ψ.vertexPerm W) (fun j ↦ (M₂.vertexRel W).iseqv.refl _)
    (fun j k hj hk ↦ by
      rw [hD₁u, hD₂u]
      constructor
      · intro hjk
        rw [hsing N f j (not_not.mp hj) k ((hle N hN f hxy).1 hjk)]
      · intro hjk
        have h1 := hsing N' f' _ (by rw [hψQ]; exact not_not.mp hj) _ ((hle N' hN' f' hxy').1 hjk)
        rw [ψ.vertexPerm W |>.injective h1])
    (fun j k hj hk ↦ by
      rw [hD₁n, hD₂n]
      constructor
      · intro hjk
        rw [hsing N f j (not_not.mp hj) k ((hle N hN f hxy).2 hjk)]
      · intro hjk
        have h1 := hsing N' f' _ (by rw [hψQ]; exact not_not.mp hj) _ ((hle N' hN' f' hxy').2 hjk)
        rw [ψ.vertexPerm W |>.injective h1])
    (fun e he _ j hj ↦ by
      rw [hD₂u, hsing N' f' _ (by rw [hψQ]; exact not_not.mp hj) _ (hinc₂ e he j)])
    (fun e he _ j hj ↦ by
      rw [hD₂n, hsing N' f' _ (by rw [hψQ]; exact not_not.mp hj) _ (hinc₂ e he j)])
    π hπw (fun j k hj hk ↦ by rw [hD₁u, hD₂u]; exact hπu j k hj hk)
    (fun j k hj hk ↦ by rw [hD₁n, hD₂n]; exact hπv j k hj hk) τ
    (fun e y hl z hz ↦ M₂.comap_vertexRel_eq_of_beyond hdng₂ (w := W) (y := ⟨y, hl.right_mem⟩) hl
      (hmoved e) hz)
    (fun e y hl s z hs hz ↦ M₂.comap_edgeRel_eq_of_beyond hdng₂ (w := W)
      (y := ⟨y, hl.right_mem⟩) hl (hmoved e) hs hz)
    (fun e j hj ↦ hτ₀ e j (not_not.mp hj)) hmoved
    (fun e he hs j hj ↦ by rw [hD₂u]; exact hSu e he ((hSr e he).mp hs) j hj)
    (fun e he hs j hj ↦ by rw [hD₂n]; exact hSv e he (fun h' ↦ hs ((hSr e he).mpr h')) j hj)
  exact sameBranchVia_of_normalForm hM hg hN f f' i₁ hi₁t hi₁s hi₁p i₂ hi₂t hi₂s hi₂p iD hiDt
    hiDe

end CompatibleMember

end GluingDatum

end DV19
