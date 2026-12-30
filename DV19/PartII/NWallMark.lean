/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.NWallSplit
public import DV19.PartII.RegrowAdd
public import DV19.ForMathlib.Graph.Resolution
public import DV19.PartII.SourceVia

/-!
# Marking a member at a wall of the second kind (markability)

At a limit `M₀` that loses one edge of `H`, a member `N` of `P*(M₀)` split by `S` at the
4-valent vertex `A` marks a graph `K` exactly when `K` resolves `H₀ = H(M₀)` the way `S` does.
Here `K` has an edge `k = uv` and a labelled isomorphism `ψ : K / k ≅ H₀`; "labelled" means the
labels `λ` of `K` are the row labels of `M` read through the limit (`hψ`), and `λ(k)` is the
label of the edge of `H(M)` that contracts (`hk₁`).
* `DV19.GluingDatum.CompatibleMember.HasSplitVia.exists_marking`: if an edge `e ≠ k` of `K` meets
  `u` exactly when an edge of `G₀` at `A` in `S` lies in the chain `ψ e`, and meets `v` exactly
  when one outside `S` does, then `K ≅ H(N)` keeping the labels (resolution uniqueness,
  `Graph.Iso.exists_iso_of_contract'`, with F2b and F2c of `DV19.PartII.NWallSplit`);
* `DV19.GluingDatum.CompatibleMember.HasSplitVia.inc_iff_of_marking`: conversely, a marking
  `K ≅ H(N)` keeping the labels reads `S` (or its complement) off the incidences of `K` at `u`
  and `v`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Two chains of `G₀` whose edges lie over one chain of `G` are equal: the chains of `G₀` are the
chains of `G` without the edges above `t` (`DV19.GluingDatum.IsLimit.mem_chain_iff`). -/
theorem IsLimit.eq_of_edgeOver_mem (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    {c₀ c₀' : E(combinatorialType M₀.graph)} {c : E(combinatorialType M.graph)}
    {e₀ e₀' : Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s)} (he₀ : e₀ ∈ c₀.val)
    (he₀' : e₀' ∈ c₀'.val) (hc : h.edgeOver e₀ ∈ c.val) (hc' : h.edgeOver e₀' ∈ c.val) :
    c₀ = c₀' := by
  have hnd : ¬ M₀.graph.IsDanglingEdge e₀ := by
    have := mem_edgeSet_deleteDangling_of_mem he₀
    rw [edgeSet_deleteDangling] at this
    exact this.2
  have h1 : e₀' ∈ chain M₀.graph e₀ := by
    rw [h.mem_chain_iff hg hnd, ← val_eq_chain_of_mem hc]
    exact hc'
  exact Subtype.ext ((val_eq_chain_of_mem he₀).trans
    ((chain_eq_of_mem h1).symm.trans (val_eq_chain_of_mem he₀').symm))

namespace CompatibleMember

variable {L : M.Labelling m m}

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The row-label clause read on one edge `e₀` of the limit: the chain of `G` over `e₀` and the
chain of `G_N` over `f e₀` carry one label. -/
theorem source_eq_of_edgeOver_mem (h : M₀.IsLimit M) {N : CompatibleMember L M₀}
    {f : M₀.Iso N.limit} (hf : SourceVia L N.labelling f)
    {e₀ : Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s)} {c : E(combinatorialType M.graph)}
    {c' : E(combinatorialType N.datum.graph)} (hc : h.edgeOver e₀ ∈ c.val)
    (hc' : N.isLimit.edgeOver (f.graphEdge e₀) ∈ c'.val) :
    L.source c = N.labelling.source c' := by
  obtain ⟨s, a⟩ := e₀
  obtain ⟨j, rfl⟩ := Quotient.exists_rep a
  exact hf c c' s j hc hc'

variable {α' β' : Type*} {K : Graph α' β'}

/-- **Markability** (Var26, §5.1, read through marked graphs). Let `N` be split by `S` at the
4-valent vertex `A`, and let `K` have a non-loop `k = uv` and a labelled isomorphism
`ψ : K / k ≅ H₀`. If the incidences of `K` at `u` and `v` are those that `S` prescribes, then `K`
marks `N`: there is `K ≅ H(N)` keeping the labels. `ψ` followed by `H₀ ≅ H(N) / h₁` (F2b) matches
the incidences at `u₁`, `v₁` (F2c), so it extends (resolution uniqueness); the labels off `k`
are the row labels of the limit, and `k` goes to `h₁`, the edge carrying `λ(h₁)`
(`DV19.GluingDatum.CompatibleMember.source_eq_of_subset_edgesAbove`). -/
theorem HasSplitVia.exists_marking (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    {A : V(M₀.graph)} (hA : M₀.graph.ndDegree A.val = 4) {N : CompatibleMember L M₀}
    (hN : N.datum.InPStar g M₀) {f : M₀.Iso N.limit} (hf : SourceVia L N.labelling f)
    {S : Set (M₀.graph.ndEdges A.val)} (hs : N.HasSplitVia f A S)
    (hK : K.Connected) (hV : 3 < V(K).encard) (lam : E(K) ≃ Fin m)
    {k : β'} {u v : α'} (hk : K.IsLink k u v) (huv : u ≠ v)
    (ψ : (K.contract {k}).Iso (combinatorialType M₀.graph))
    (hψ : ∀ e (he : e ∈ E(K.contract {k})) e₀ (c : E(combinatorialType M.graph)),
      e₀ ∈ (ψ.edgeEquiv ⟨e, he⟩).val → h.edgeOver e₀ ∈ c.val → lam ⟨e, he.1⟩ = L.source c)
    (hk₁ : ∀ c : E(combinatorialType M.graph), c.val ⊆ M.edgesAbove t →
      lam ⟨k, hk.edge_mem⟩ = L.source c)
    (hu : ∀ e (he : e ∈ E(K.contract {k})),
      K.Inc e u ↔ ∃ x ∈ S, x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val)
    (hv : ∀ e (he : e ∈ E(K.contract {k})),
      K.Inc e v ↔ ∃ x ∉ S, x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val) :
    ∃ γ : K.Iso (combinatorialType N.datum.graph),
      ∀ e, N.labelling.source (γ.edgeEquiv e) = lam e := by
  classical
  obtain ⟨h₁, hh₁, -⟩ := id hs
  obtain ⟨Φ, hΦ⟩ := exists_contract_iso hM hg hH N hN f hh₁
  obtain ⟨u₁, v₁, hl₁, hne₁, hinc⟩ := hs.exists_ends hM hg hH hA hN hh₁
  obtain ⟨h₁M, hh₁M, -⟩ := h.existsUnique_subset_edgesAbove hg hH
  set φ := ψ.trans Φ.symm with hφ
  have hφe : ∀ e : E(K.contract {k}), Φ.edgeEquiv (φ.edgeEquiv e) = ψ.edgeEquiv e := fun e ↦ by
    simp only [hφ, Graph.Iso.trans_edgeEquiv, Graph.Iso.symm_edgeEquiv, Equiv.trans_apply,
      Equiv.apply_symm_apply]
  have hne : ∀ e : E(K.contract {k}),
      (⟨(φ.edgeEquiv e).val, (φ.edgeEquiv e).prop.1⟩ : E(combinatorialType N.datum.graph)) ≠
        h₁ := fun e heq ↦
    (φ.edgeEquiv e).prop.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val heq))
  have hmem : ∀ (e : E(K.contract {k})) (x : M₀.graph.ndEdges A.val),
      N.isLimit.edgeOver (f.graphEdge x.val.val) ∈ (φ.edgeEquiv e).val ↔
        x.val.val ∈ (ψ.edgeEquiv e).val := fun e x ↦ by
    rw [← hφe e, hΦ]
    rfl
  obtain ⟨γ, hγk, hγe⟩ := Iso.exists_iso_of_contract' hK hV hk huv hl₁ hne₁ φ
    (fun e ↦ by
      rw [hu e.val e.prop, (hinc _ (hne e)).1]
      exact exists_congr fun x ↦ and_congr_right fun _ ↦ (hmem e x).symm)
    (fun e ↦ by
      rw [hv e.val e.prop, (hinc _ (hne e)).2]
      exact exists_congr fun x ↦ and_congr_right fun _ ↦ (hmem e x).symm)
  refine ⟨γ, fun e ↦ ?_⟩
  by_cases hek : e.val = k
  · -- the contracted edge carries `λ(h₁)`
    obtain rfl : e = ⟨k, hk.edge_mem⟩ := Subtype.ext hek
    rw [show γ.edgeEquiv ⟨k, hk.edge_mem⟩ = h₁ from Subtype.ext hγk,
      N.source_eq_of_subset_edgesAbove hM hg hH hN hh₁M hh₁, hk₁ h₁M hh₁M]
  · -- the other edges carry the row labels of the limit
    have he : e.val ∈ E(K.contract {k}) := ⟨e.prop, hek⟩
    obtain ⟨e₀, he₀, hc₀⟩ := exists_eq_chain_of_mem_edgeSet (ψ.edgeEquiv ⟨e.val, he⟩).prop
    have he₀m : e₀ ∈ (ψ.edgeEquiv ⟨e.val, he⟩).val := hc₀ ▸ mem_chain_self he₀
    have hover : N.isLimit.edgeOver (f.graphEdge e₀) ∈ (γ.edgeEquiv e).val := by
      rw [hγe e.val he]
      have := hΦ (φ.edgeEquiv ⟨e.val, he⟩)
      rw [hφe] at this
      have h' := he₀m
      rw [this] at h'
      exact h'
    have hndM : h.edgeOver e₀ ∈ E(M.graph.deleteDangling) := by
      have := he₀
      rw [edgeSet_deleteDangling] at this ⊢
      exact ⟨M.mem_edgeSet_graph' _, (h.isDanglingEdge_edgeOver_iff hg _).not.mpr this.2⟩
    have hgM : 2 ≤ M.graph.genus := hM.two_le_genus
    set cM : E(combinatorialType M.graph) :=
      ⟨chain M.graph (h.edgeOver e₀),
        chain_mem_edgeSet_combinatorialType M.connected_graph hgM hndM⟩
    rw [← source_eq_of_edgeOver_mem h hf (c := cM) (mem_chain_self hndM) hover,
      ← hψ e.val he e₀ cM he₀m (mem_chain_self hndM)]

/-- **Markability, converse.** A marking `γ : K ≅ H(N)` keeping the labels reads the split `S` of
`N` (or its complement) off the incidences of `K` at the ends `u`, `v` of `k`: `γ` sends `k` to
the edge `h₁` above the contracted edge (both carry `λ(h₁)`), so `{γ u, γ v}` are the ends of `h₁`;
an edge `e ≠ k` goes to the edge of `H(N)` whose chain of `G₀` is `ψ e` (both carry the label of
`e`), and F2c gives its incidences. -/
theorem HasSplitVia.inc_iff_of_marking (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    {A : V(M₀.graph)} (hA : M₀.graph.ndDegree A.val = 4) {N : CompatibleMember L M₀}
    (hN : N.datum.InPStar g M₀) {f : M₀.Iso N.limit} (hf : SourceVia L N.labelling f)
    {S : Set (M₀.graph.ndEdges A.val)} (hs : N.HasSplitVia f A S) (lam : E(K) ≃ Fin m)
    {k : β'} {u v : α'} (hk : K.IsLink k u v)
    (ψ : (K.contract {k}).Iso (combinatorialType M₀.graph))
    (hψ : ∀ e (he : e ∈ E(K.contract {k})) e₀ (c : E(combinatorialType M.graph)),
      e₀ ∈ (ψ.edgeEquiv ⟨e, he⟩).val → h.edgeOver e₀ ∈ c.val → lam ⟨e, he.1⟩ = L.source c)
    (hk₁ : ∀ c : E(combinatorialType M.graph), c.val ⊆ M.edgesAbove t →
      lam ⟨k, hk.edge_mem⟩ = L.source c)
    (γ : K.Iso (combinatorialType N.datum.graph))
    (hγ : ∀ e, N.labelling.source (γ.edgeEquiv e) = lam e) :
    ((∀ e (he : e ∈ E(K.contract {k})),
        K.Inc e u ↔ ∃ x ∈ S, x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val) ∧
      ∀ e (he : e ∈ E(K.contract {k})),
        K.Inc e v ↔ ∃ x ∉ S, x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val) ∨
    ((∀ e (he : e ∈ E(K.contract {k})),
        K.Inc e u ↔ ∃ x ∉ S, x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val) ∧
      ∀ e (he : e ∈ E(K.contract {k})),
        K.Inc e v ↔ ∃ x ∈ S, x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val) := by
  classical
  obtain ⟨h₁, hh₁, -⟩ := id hs
  obtain ⟨Φ, hΦ⟩ := exists_contract_iso hM hg hH N hN f hh₁
  obtain ⟨u₁, v₁, hl₁, -, hinc⟩ := hs.exists_ends hM hg hH hA hN hh₁
  obtain ⟨h₁M, hh₁M, -⟩ := h.existsUnique_subset_edgesAbove hg hH
  have hgM : 2 ≤ M.graph.genus := hM.two_le_genus
  -- `γ` sends `k` to `h₁`
  have hγk : γ.edgeEquiv ⟨k, hk.edge_mem⟩ = h₁ := N.labelling.source.injective (by
    rw [hγ, hk₁ h₁M hh₁M, N.source_eq_of_subset_edgesAbove hM hg hH hN hh₁M hh₁])
  -- so `γ u`, `γ v` are the ends of `h₁`
  have hl := (γ.map_isLink_iff ⟨k, hk.edge_mem⟩ ⟨u, hk.left_mem⟩ ⟨v, hk.right_mem⟩).mpr hk
  rw [hγk] at hl
  -- an edge `e ≠ k` goes to the edge of `H(N)` over the chain `ψ e`
  have hγe : ∀ e (he : e ∈ E(K.contract {k})) (x : M₀.graph.ndEdges A.val),
      N.isLimit.edgeOver (f.graphEdge x.val.val) ∈ (γ.edgeEquiv ⟨e, he.1⟩).val ↔
        x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val := by
    intro e he x
    have hne : γ.edgeEquiv ⟨e, he.1⟩ ≠ h₁ := fun heq ↦ he.2 (by
      rw [← hγk] at heq
      exact congrArg Subtype.val (γ.edgeEquiv.injective heq))
    set c : E((combinatorialType N.datum.graph).contract {h₁.val}) :=
      ⟨(γ.edgeEquiv ⟨e, he.1⟩).val, (γ.edgeEquiv ⟨e, he.1⟩).prop,
        fun h' ↦ hne (Subtype.ext (Set.mem_singleton_iff.mp h'))⟩
    -- `Φ c = ψ e`: both carry the label of `e`
    have hΦc : Φ.edgeEquiv c = ψ.edgeEquiv ⟨e, he⟩ := by
      obtain ⟨e₀, he₀, hc₀⟩ := exists_eq_chain_of_mem_edgeSet (Φ.edgeEquiv c).prop
      obtain ⟨e₀', he₀', hc₀'⟩ := exists_eq_chain_of_mem_edgeSet (ψ.edgeEquiv ⟨e, he⟩).prop
      have hm₀ : e₀ ∈ (Φ.edgeEquiv c).val := hc₀ ▸ mem_chain_self he₀
      have hm₀' : e₀' ∈ (ψ.edgeEquiv ⟨e, he⟩).val := hc₀' ▸ mem_chain_self he₀'
      have hnd : ∀ e₁ ∈ E(M₀.graph.deleteDangling), h.edgeOver e₁ ∈ E(M.graph.deleteDangling) := by
        intro e₁ he₁
        rw [edgeSet_deleteDangling] at he₁ ⊢
        exact ⟨M.mem_edgeSet_graph' _, (h.isDanglingEdge_edgeOver_iff hg _).not.mpr he₁.2⟩
      set cM : E(combinatorialType M.graph) := ⟨chain M.graph (h.edgeOver e₀),
        chain_mem_edgeSet_combinatorialType M.connected_graph hgM (hnd e₀ he₀)⟩
      set cM' : E(combinatorialType M.graph) := ⟨chain M.graph (h.edgeOver e₀'),
        chain_mem_edgeSet_combinatorialType M.connected_graph hgM (hnd e₀' he₀')⟩
      have hover : N.isLimit.edgeOver (f.graphEdge e₀) ∈ c.val := by
        have := hm₀
        rw [hΦ] at this
        exact this
      have hl1 := source_eq_of_edgeOver_mem h hf (c := cM) (mem_chain_self (hnd e₀ he₀)) hover
      have hl2 := hψ e he e₀' cM' hm₀' (mem_chain_self (hnd e₀' he₀'))
      have hcM : cM = cM' := L.source.injective (by
        rw [hl1, ← hl2, ← hγ])
      exact h.eq_of_edgeOver_mem hg hm₀ hm₀' (mem_chain_self (hnd e₀ he₀))
        (by rw [show cM.val = cM'.val from congrArg Subtype.val hcM]
            exact mem_chain_self (hnd e₀' he₀'))
    rw [← hΦc, hΦ]
    rfl
  have hne' : ∀ e (he : e ∈ E(K.contract {k})), γ.edgeEquiv ⟨e, he.1⟩ ≠ h₁ := fun e he heq ↦
    he.2 (by
      rw [← hγk] at heq
      exact congrArg Subtype.val (γ.edgeEquiv.injective heq))
  have hincK : ∀ e (he : e ∈ E(K.contract {k})) (z : V(K)),
      K.Inc e z ↔ (combinatorialType N.datum.graph).Inc (γ.edgeEquiv ⟨e, he.1⟩).val
        (γ.vertexEquiv z).val := fun e he z ↦
    (γ.map_inc_iff ⟨e, he.1⟩ z).symm
  rcases hl.eq_and_eq_or_eq_and_eq hl₁ with ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩
  · left
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rw [show u = (⟨u, hk.left_mem⟩ : V(K)).val from rfl, hincK e he, hu₁,
        (hinc _ (hne' e he)).1]
      exact exists_congr fun x ↦ and_congr_right fun _ ↦ hγe e he x
    · rw [show v = (⟨v, hk.right_mem⟩ : V(K)).val from rfl, hincK e he, hv₁,
        (hinc _ (hne' e he)).2]
      exact exists_congr fun x ↦ and_congr_right fun _ ↦ hγe e he x
  · right
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rw [show u = (⟨u, hk.left_mem⟩ : V(K)).val from rfl, hincK e he, hu₁,
        (hinc _ (hne' e he)).2]
      exact exists_congr fun x ↦ and_congr_right fun _ ↦ hγe e he x
    · rw [show v = (⟨v, hk.right_mem⟩ : V(K)).val from rfl, hincK e he, hv₁,
        (hinc _ (hne' e he)).1]
      exact exists_congr fun x ↦ and_congr_right fun _ ↦ hγe e he x

end CompatibleMember

end GluingDatum

end DV19
