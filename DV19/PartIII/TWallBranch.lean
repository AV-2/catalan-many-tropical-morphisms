/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartIII.Positions
public import DV19.PartIII.Loops
public import DV19.Deformation.WallIso
public import DV19.ForMathlib.Graph.EdgeFixing
public import DV19.ForMathlib.Graph.WhiteheadConnect
public import DV19.PartII.EdgeDen
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# T-wall branches are points

Var26, Rem. 4.6, at a T-wall (`|E(H₀)| = m`): the label-fixing automorphisms of the limit `M₀` act
trivially on the branches, so two members of a star list that carry the same labelled datum are the
same member (`DV19.GluingDatum.IsStarList.eq_of_sameBranch`).

The route:
1. *Rigidity.* A label-fixing automorphism keeps every chain, so it induces on `H₀` a map that
   keeps every link, and fixes its vertices (`Graph.Connected.eq_of_forall_isLink`, `H₀` has
   `2g - 2 ≥ 3` vertices).
2. *Chains.* Following a chain from a fixed end fixes its edges one by one
   (`DV19.eq_of_mem_chain_of_ne`), so a moved edge lies on a loop of `H₀`.
3. *Loops.* A loop of `H(N)` for a full-dimensional member `N` is two sheets over a leaf edge
   (PartIII/Loops), and `N`'s sheet swap realises the swap of the loop of `H₀`.
4. *Branches.* Induction on the number of moved edges puts every label-fixing automorphism in the
   stabiliser of each branch; S1 (`sameBranch_iff_exists_labelAut`) and the distinctness of the
   star list finish.

Genus 2 is excluded (`3 ≤ g`): the theta graph has an automorphism that fixes every edge and
swaps its two vertices.

## Main statements

* `DV19.isLink_combinatorialType_of_iso`, `DV19.isLink_combinatorialType_of_graphIso`,
  `DV19.GluingDatum.Iso.isLink_combinatorialType`, `DV19.GluingDatum.Iso.isLink_deleteDangling`.
* `DV19.GluingDatum.IsStarList.eq_of_sameBranch`.
-/

@[expose] public section

open Graph

namespace DV19

variable {α₁ β₁ α₂ β₂ : Type*} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}

theorem isLink_combinatorialType_of_iso [Finite V(G₁)] [Finite E(G₁)] [Finite V(G₂)]
    [Finite E(G₂)] (ψ : G₁.deleteDangling.Iso G₂.deleteDangling) {fv : α₁ → α₂}
    {fe : β₁ → β₂} (hv : ∀ x : V(G₁.deleteDangling), fv x = ψ.vertexEquiv x)
    (he : ∀ e : E(G₁.deleteDangling), fe e = ψ.edgeEquiv e) {c : Set β₁} {x y : α₁}
    (h : (combinatorialType G₁).IsLink c x y) :
    (combinatorialType G₂).IsLink (fe '' c) (fv x) (fv y) := by
  classical
  obtain ⟨⟨e₀, he₀, rfl⟩, hx, hy, hends⟩ := h
  have hess : ∀ z (hz : z ∈ V(G₁.deleteDangling)),
      fv z ∈ essentialVertices G₂ ↔ z ∈ essentialVertices G₁ := fun z hz ↦ by
    rw [hv ⟨z, hz⟩]
    exact ψ.vertexEquiv_mem_essentialVertices_iff ⟨z, hz⟩
  -- the image of the chain is the chain of the image
  have himg : fe '' chain G₁ e₀ = chain G₂ (fe e₀) := by
    ext z
    constructor
    · rintro ⟨e, ⟨heC, hrel⟩, rfl⟩
      rw [he ⟨e, heC⟩, he ⟨e₀, he₀⟩]
      exact ⟨(ψ.edgeEquiv _).prop,
        (ψ.eqvGen_chainStep_edgeEquiv_iff ⟨e₀, he₀⟩ ⟨e, heC⟩).mpr hrel⟩
    · rintro ⟨hzC, hrel⟩
      obtain ⟨e, he'⟩ : ∃ e, ψ.edgeEquiv e = ⟨z, hzC⟩ := ψ.edgeEquiv.surjective _
      rw [he ⟨e₀, he₀⟩] at hrel
      have hz : (ψ.edgeEquiv e : β₂) = z := by rw [he']
      rw [← hz] at hrel
      refine ⟨e, ⟨e.prop, (ψ.eqvGen_chainStep_edgeEquiv_iff ⟨e₀, he₀⟩ e).mp hrel⟩, ?_⟩
      rw [he e, hz]
  refine ⟨⟨fe e₀, ?_, himg⟩, (hess x hx.1).mpr hx, (hess y hy.1).mpr hy, ?_⟩
  · rw [he ⟨e₀, he₀⟩]
    exact (ψ.edgeEquiv _).prop
  -- the ends, by multiplicities
  have hfin₁ : (chain G₁ e₀).Finite := (Set.toFinite E(G₁)).subset (chain_subset_edgeSet e₀)
  have hfin₂ : (fe '' chain G₁ e₀).Finite := hfin₁.image fe
  have hE₁ : (essentialVertices G₁).Finite :=
    (Set.toFinite V(G₁)).subset fun z hz ↦ vertexSet_deleteDangling_subset hz.1
  have hE₂ : (essentialVertices G₂).Finite :=
    (Set.toFinite V(G₂)).subset fun z hz ↦ vertexSet_deleteDangling_subset hz.1
  ext z
  by_cases hz : z ∈ essentialVertices G₂
  swap
  · rw [Multiset.count_eq_zero.mpr fun hm ↦ hz (mem_essentialVertices_of_mem_chainEnds hm),
      Multiset.count_eq_zero.mpr fun hm ↦ ?_]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hz ((hess x hx.1).mpr hx)
    · exact hz ((hess y hy.1).mpr hy)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, ψ.vertexEquiv z₀ = ⟨z, hz.1⟩ := ψ.vertexEquiv.surjective _
  have hzz : fv z₀ = z := by rw [hv z₀, hz₀]
  have hz₀e : (z₀ : α₁) ∈ essentialVertices G₁ := (hess z₀ z₀.prop).mp (hzz ▸ hz)
  have hinj : ∀ a (ha : a ∈ V(G₁.deleteDangling)), fv a = z ↔ a = z₀ := fun a ha ↦ by
    rw [← hzz, hv ⟨a, ha⟩, hv z₀, Subtype.val_inj, ψ.vertexEquiv.apply_eq_iff_eq,
      Subtype.ext_iff]
  have hinjE : Set.InjOn fe (chain G₁ e₀) := fun a ha b hb hab ↦ by
    rw [he ⟨a, ha.1⟩, he ⟨b, hb.1⟩, Subtype.val_inj] at hab
    exact congrArg Subtype.val (ψ.edgeEquiv.injective hab)
  have hsum : ∑ e ∈ hfin₂.toFinset, G₂.deleteDangling.incMult e z =
      ∑ e ∈ hfin₁.toFinset, G₁.deleteDangling.incMult e z₀ := by
    rw [Set.Finite.toFinset_image fe hfin₁ hfin₂, Finset.sum_image fun a ha b hb ↦
      hinjE (hfin₁.mem_toFinset.mp ha) (hfin₁.mem_toFinset.mp hb)]
    refine Finset.sum_congr rfl fun e hec ↦ ?_
    have hec' := (hfin₁.mem_toFinset.mp hec).1
    rw [he ⟨e, hec'⟩, ← hzz, hv z₀]
    exact ψ.incMult_edgeEquiv ⟨e, hec'⟩ z₀
  rw [count_chainEnds hfin₂ hE₂ hz, hsum, ← count_chainEnds hfin₁ hE₁ hz₀e, hends]
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  have hx' := hinj x hx.1
  have hy' := hinj y hy.1
  by_cases h1 : x = z₀ <;> by_cases h2 : y = z₀ <;> simp_all [eq_comm]


/-- A map of a core that keeps links and the chain `c`, and fixes one edge `e₁` of `c` and both its
ends, fixes every edge of `c`: follow `c` from `e₁` through its divalent vertices. -/
theorem eq_of_mem_chain_of_fix {G : Graph α₁ β₁} [Finite E(G)] {fv : α₁ → α₁}
    {fe : β₁ → β₁} (hfe : Function.Injective fe)
    (hl : ∀ e a b, G.deleteDangling.IsLink e a b → G.deleteDangling.IsLink (fe e) (fv a) (fv b))
    {e₀ e₁ : β₁} (he₁ : e₁ ∈ chain G e₀) (hfe₁ : fe e₁ = e₁) {a b : α₁}
    (hab : G.deleteDangling.IsLink e₁ a b) (ha : fv a = a) (hb : fv b = b) {e : β₁}
    (he : e ∈ chain G e₀) : fe e = e := by
  classical
  set D := G.deleteDangling
  have : Finite E(D) := (Set.toFinite E(G)).subset edgeSet_deleteDangling_subset
  let P : β₁ → Prop := fun e ↦ fe e = e ∧ ∃ a b, D.IsLink e a b ∧ fv a = a ∧ fv b = b
  -- the ends of an edge in `P` are fixed
  have hPend : ∀ e w, P e → D.Inc e w → fv w = w := by
    rintro e w ⟨-, a, b, hab, ha, hb⟩ ⟨w', hw⟩
    rcases hw.left_eq_or_eq hab with rfl | rfl
    · exact ha
    · exact hb
  have hstep : ∀ e e', ChainStep G e e' → P e → P e' := by
    rintro e e' ⟨w, hw2, hew, he'w⟩ hP
    have hfw := hPend e w hP hew
    obtain ⟨w', hw'⟩ := he'w
    have hl' := hl e' w w' hw'
    rw [hfw] at hl'
    have hfe' : fe e' = e' := by
      by_cases hee : e' = e
      · rw [hee]
        exact hP.1
      have hmem : fe e' ∈ ({e, e'} : Finset β₁) := by
        refine mem_of_inc_of_degree_le_sum (G := D) (x := w) ?_ ?_ ⟨_, hl'⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hew.edge_mem
          · rw [Finset.mem_singleton.mp ha]
            exact hw'.edge_mem
        · rw [Finset.sum_pair (Ne.symm hee), hw2]
          have := one_le_incMult D hew
          have := one_le_incMult D (⟨w', hw'⟩ : D.Inc e' w)
          omega
      rcases Finset.mem_insert.mp hmem with h | h
      · exact absurd (hfe (h.trans hP.1.symm)) hee
      · exact Finset.mem_singleton.mp h
    rw [hfe'] at hl'
    exact ⟨hfe', w, w', hw', hfw, (hw'.right_unique hl').symm⟩
  have hiff : ∀ a b, Relation.EqvGen (ChainStep G) a b → (P a ↔ P b) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      obtain ⟨w, h2, ha, hb⟩ := h
      exact ⟨hstep a b ⟨w, h2, ha, hb⟩, hstep b a ⟨w, h2, hb, ha⟩⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hrel : Relation.EqvGen (ChainStep G) e₁ e := by
    rw [← chain_eq_of_mem he₁] at he
    exact he.2
  exact ((hiff e₁ e hrel).mp ⟨hfe₁, a, b, hab, ha, hb⟩).1

/-- A map of a core that keeps links, the chain `c` and one end `x` of `c`, where `c` is not a
loop of `H`, fixes every edge of `c`: follow `c` from `x` through its divalent vertices. -/
theorem eq_of_mem_chain_of_ne {G : Graph α₁ β₁} [Finite V(G)] [Finite E(G)] {fv : α₁ → α₁}
    {fe : β₁ → β₁} (hfe : Function.Injective fe)
    (hl : ∀ e a b, G.deleteDangling.IsLink e a b → G.deleteDangling.IsLink (fe e) (fv a) (fv b))
    {e₀ : β₁} (hc : ∀ e ∈ chain G e₀, fe e ∈ chain G e₀) {x y : α₁}
    (hends : chainEnds G (chain G e₀) = {x, y}) (hxy : x ≠ y) (hx : fv x = x) {e : β₁}
    (he : e ∈ chain G e₀) : fe e = e := by
  classical
  set D := G.deleteDangling
  have : Finite E(D) := (Set.toFinite E(G)).subset edgeSet_deleteDangling_subset
  -- the edge of the chain at `x`
  have hxm : x ∈ chainEnds G (chain G e₀) := by rw [hends]; simp
  obtain ⟨e₁, he₁, z, hz⟩ := exists_inc_of_mem_chainEnds hxm
  have hl₁ := hl e₁ x z hz
  rw [hx] at hl₁
  have hfin : (chain G e₀).Finite := (Set.toFinite E(G)).subset (chain_subset_edgeSet e₀)
  have hE : (essentialVertices G).Finite :=
    (Set.toFinite V(G)).subset fun z hz ↦ vertexSet_deleteDangling_subset hz.1
  have hcount : ∑ e ∈ hfin.toFinset, D.incMult e x = 1 := by
    rw [← count_chainEnds hfin hE (mem_essentialVertices_of_mem_chainEnds hxm), hends]
    simp [hxy]
  have hfe₁ : fe e₁ = e₁ := by
    by_contra hne
    have hsub : ({e₁, fe e₁} : Finset β₁) ⊆ hfin.toFinset := by
      intro a ha
      rw [hfin.mem_toFinset]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact he₁
      · rw [Finset.mem_singleton.mp ha]
        exact hc e₁ he₁
    have hle := Finset.sum_le_sum_of_subset (f := fun e ↦ D.incMult e x) hsub
    rw [Finset.sum_pair (Ne.symm hne)] at hle
    have := one_le_incMult D (⟨z, hz⟩ : D.Inc e₁ x)
    have := one_le_incMult D (⟨fv z, hl₁⟩ : D.Inc (fe e₁) x)
    omega
  rw [hfe₁] at hl₁
  exact eq_of_mem_chain_of_fix hfe hl he₁ hfe₁ hz hx (hz.right_unique hl₁).symm he


namespace GluingDatum

namespace TWallInternal

section TWall

variable {α β : Type*} {T : Graph α β} [T.Loopless] [Fintype E(T)] {t : E(T)} {d m : ℕ}
  {g : ℤ} {M : GluingDatum T d} {L : M.Labelling m m} {M₀ : GluingDatum (T.contract {t.val}) d}

include L in
/-- At a T-wall `H₀` has `2g - 2 ≥ 4` vertices. -/
theorem two_lt_encard_vertexSet (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m) (hg3 : 3 ≤ g) :
    2 < V(combinatorialType M₀.graph).encard := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have hg2 := hM.two_le_genus
  obtain ⟨-, hEH, -, -⟩ := (M.toDTMorphism.isFullDimensional_iff M.hasDegree_toDTMorphism hM.1
    M.connected_graph hg2 M.isTree).mp hM.2.1
  rw [genus_combinatorialType M.connected_graph (by omega)] at hEH
  have hm : Nat.card E(combinatorialType M.graph) = m := by
    rw [Nat.card_congr L.source, Nat.card_fin]
  have hg₀ := genus_combinatorialType M₀.connected_graph (G := M₀.graph) (by omega)
  have hdef := genus_def (combinatorialType M₀.graph)
  rw [← Nat.card_coe_set_eq, hH, hg₀, hg, ← hm, hEH] at hdef
  have hfin : V(combinatorialType M₀.graph).Finite := by
    have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
    have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
    exact (Set.toFinite V(M₀.graph)).subset fun z hz ↦ vertexSet_deleteDangling_subset hz.1
  rw [← hfin.cast_ncard_eq]
  have := hM.2.2
  have h4 : (4 : ℤ) ≤ V(combinatorialType M₀.graph).ncard := by omega
  exact_mod_cast (show (2 : ℕ) < V(combinatorialType M₀.graph).ncard by omega)

omit [T.Loopless] [Fintype E(T)] in
/-- An automorphism with label-fixing X-map keeps every chain. -/
theorem image_chain_of_xMap_mem {τ : M₀.Iso M₀} (hτ : τ.xMap ∈ labelAut M₀)
    {e₀ : Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s)}
    (he₀ : e₀ ∈ E(M₀.graph.deleteDangling)) :
    τ.graphEdge '' chain M₀.graph e₀ = chain M₀.graph e₀ := by
  rw [τ.image_chain]
  exact hτ.2.2 ⟨e₀, he₀⟩

omit [T.Loopless] [Fintype E(T)] in
/-- The chosen isomorphism of `σ ∈ labelAut M₀` has X-map `σ`. -/
theorem xMap_labelIso_mem (σ : labelAut M₀) : (labelIso σ).xMap ∈ labelAut M₀ := by
  rw [labelIso, autX.xMap_iso]
  exact σ.prop

omit [T.Loopless] [Fintype E(T)] in
/-- An isomorphism of gluing datums keeps the links of the cores. -/
theorem _root_.DV19.GluingDatum.Iso.isLink_deleteDangling {α' β' : Type*} {T' : Graph α' β'}
    {M₁ : GluingDatum T d} {M₂ : GluingDatum T' d} (f : M₁.Iso M₂) {e a b}
    (h : M₁.graph.deleteDangling.IsLink e a b) :
    M₂.graph.deleteDangling.IsLink (f.graphEdge e) (f.graphVertex a) (f.graphVertex b) := by
  have : Finite V(T) := M₁.finite_vertexSet.to_subtype
  have : Finite V(M₁.graph) := by rw [vertexSet_graph]; infer_instance
  have h' := ((f.toGraphIso.deleteDangling M₁.connected_graph).map_isLink_iff ⟨e, h.edge_mem⟩
    ⟨a, h.left_mem⟩ ⟨b, h.right_mem⟩).mpr h
  simpa only [Graph.Iso.deleteDangling_edgeEquiv, Graph.Iso.deleteDangling_vertexEquiv,
    Iso.toGraphIso_edgeEquiv_apply, Iso.toGraphIso_vertexEquiv_apply] using h'

omit [T.Loopless] [Fintype E(T)] in
/-- (§2 item 1) Rigidity on `H₀`: if `H₀` has at least three vertices (at a T-wall
`two_lt_encard_vertexSet`), an automorphism of `M₀` with label-fixing X-map fixes every
essential vertex. -/
theorem graphVertex_eq_of_xMap_mem (hg2 : 2 ≤ M₀.graph.genus)
    (hV : 2 < V(combinatorialType M₀.graph).encard) {τ : M₀.Iso M₀} (hτ : τ.xMap ∈ labelAut M₀)
    {x : Σ v : V(T.contract {t.val}), Quotient (M₀.vertexRel v)}
    (hx : x ∈ essentialVertices M₀.graph) : τ.graphVertex x = x := by
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hG := M₀.connected_graph
  have hl : ∀ c a b, (combinatorialType M₀.graph).IsLink c a b →
      (combinatorialType M₀.graph).IsLink c (τ.graphVertex a) (τ.graphVertex b) := by
    intro c a b hab
    have h' := isLink_combinatorialType_of_iso (τ.toGraphIso.deleteDangling hG)
      (fv := τ.graphVertex) (fe := τ.graphEdge)
      (fun z ↦ by rw [Graph.Iso.deleteDangling_vertexEquiv, Iso.toGraphIso_vertexEquiv_apply])
      (fun e ↦ by rw [Graph.Iso.deleteDangling_edgeEquiv, Iso.toGraphIso_edgeEquiv_apply]) hab
    obtain ⟨⟨e₀, he₀, rfl⟩, -⟩ := hab
    rwa [image_chain_of_xMap_mem hτ he₀] at h'
  exact (connected_combinatorialType hG hg2).eq_of_forall_isLink hV hl hx

omit [T.Loopless] [Fintype E(T)] in
/-- (§2 item 2) If `H₀` has at least three vertices, an edge of the core moved by a label-fixing
automorphism lies on a loop of `H₀`: the edges of a non-loop chain are fixed one by one from an end
(`DV19.eq_of_mem_chain_of_ne`), the ends being fixed by rigidity. -/
theorem labelAut_isLoopAt_of_ne (hg2 : 2 ≤ M₀.graph.genus)
    (hV : 2 < V(combinatorialType M₀.graph).encard) (σ : labelAut M₀)
    {e : E(M₀.graph.deleteDangling)} (he : σ.val.2 e ≠ e) :
    ∃ x, (combinatorialType M₀.graph).IsLink (chain M₀.graph e.val) x x := by
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  obtain ⟨u, v, huv⟩ := combinatorialType_isLink_chain M₀.connected_graph hg2 e.prop
  by_cases h : u = v
  · exact ⟨u, h ▸ huv⟩
  refine absurd ?_ he
  set f := labelIso σ
  have hfix := eq_of_mem_chain_of_ne (G := M₀.graph) (fv := f.graphVertex) (fe := f.graphEdge)
    f.graphEdge_bijective.1 (fun _ _ _ h' ↦ f.isLink_deleteDangling h')
    (fun e' he' ↦ image_chain_of_xMap_mem (xMap_labelIso_mem σ) e.prop ▸ ⟨e', he', rfl⟩)
    huv.2.2.2 h (graphVertex_eq_of_xMap_mem hg2 hV (xMap_labelIso_mem σ) huv.2.1)
    (mem_chain_self e.prop)
  have h1 := autX.graphEdge_iso ⟨σ.val, labelAut_le_autX M₀ σ.prop⟩ e
  change f.graphEdge e.val = _ at h1
  exact Subtype.ext (h1.symm.trans hfix)

end TWall

end TWallInternal

end GluingDatum

end DV19

namespace DV19

variable {α₁ β₁ α₂ β₂ : Type*} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}

/-- An isomorphism of finite connected graphs carries the links of `H`. -/
theorem isLink_combinatorialType_of_graphIso [Finite V(G₁)] [Finite E(G₁)] [Finite V(G₂)]
    [Finite E(G₂)] (φ : G₁.Iso G₂) (hG : G₁.Connected) {fv : α₁ → α₂} {fe : β₁ → β₂}
    (hv : ∀ x : V(G₁), fv x = φ.vertexEquiv x) (he : ∀ e : E(G₁), fe e = φ.edgeEquiv e)
    {c : Set β₁} {x y : α₁} (h : (combinatorialType G₁).IsLink c x y) :
    (combinatorialType G₂).IsLink (fe '' c) (fv x) (fv y) :=
  isLink_combinatorialType_of_iso (φ.deleteDangling hG)
    (fun z ↦ by rw [Graph.Iso.deleteDangling_vertexEquiv, ← hv])
    (fun e ↦ by rw [Graph.Iso.deleteDangling_edgeEquiv, ← he]) h

namespace GluingDatum

/-- An isomorphism of gluing datums carries the links of `H`. -/
theorem Iso.isLink_combinatorialType {α' β' : Type*} {T : Graph α₁ β₁} {T' : Graph α' β'} {d : ℕ}
    {M : GluingDatum T d} {M' : GluingDatum T' d} (f : M.Iso M') {c x y}
    (h : (combinatorialType M.graph).IsLink c x y) :
    (combinatorialType M'.graph).IsLink (f.graphEdge '' c) (f.graphVertex x) (f.graphVertex y) := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite E(T) := M.finite_edgeSet.to_subtype
  have : Finite V(T') := M'.finite_vertexSet.to_subtype
  have : Finite E(T') := M'.finite_edgeSet.to_subtype
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(M'.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M'.graph) := by rw [edgeSet_graph]; infer_instance
  exact isLink_combinatorialType_of_graphIso f.toGraphIso M.connected_graph
    (fun z ↦ (Iso.toGraphIso_vertexEquiv_apply f z).symm)
    (fun e ↦ (Iso.toGraphIso_edgeEquiv_apply f e).symm) h

namespace TWallInternal

/-- If `i` and `j` are alone in their classes, their transposition keeps the relation. -/
theorem swap_rel_iff_of_singleton {d : ℕ} (r : Setoid (Fin d)) {i j : Fin d}
    (hi : ∀ k, r k i ↔ k = i) (hj : ∀ k, r k j ↔ k = j) (k k' : Fin d) :
    r k k' ↔ r (Equiv.swap i j k) (Equiv.swap i j k') := by
  have key : ∀ a b, (a = i ∨ a = j ∨ b = i ∨ b = j) → (r a b ↔ a = b) := by
    rintro a b (rfl | rfl | rfl | rfl)
    · exact ⟨fun h ↦ ((hi b).mp (r.iseqv.symm h)).symm, fun h ↦ h ▸ r.iseqv.refl _⟩
    · exact ⟨fun h ↦ ((hj b).mp (r.iseqv.symm h)).symm, fun h ↦ h ▸ r.iseqv.refl _⟩
    · exact hi a
    · exact hj a
  by_cases h : k = i ∨ k = j ∨ k' = i ∨ k' = j
  · rw [key k k' h, key, (Equiv.swap i j).injective.eq_iff]
    rcases h with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
  · simp only [not_or] at h
    rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2.1, Equiv.swap_apply_of_ne_of_ne h.2.2.1 h.2.2.2]

section FDLoop

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ}
  {M : GluingDatum T d}

/-- (§2 item 3) In a full-dimensional `M`, a loop of `H(M)` is two sheets `[ℓ, i] ≠ [ℓ, j]` over a
leaf edge `ℓ = uv` (`v` the leaf) that meet at `u` and at `v`, alone in their classes of `∼_ℓ`:
the hypotheses of `exists_sheetSwap`. `exists_leafEdge_of_isLoopAt` puts every edge of the loop over
`ℓ`;
the entry
2 of `A_M` at the leaf column (`passOnce_iff`) with index 1 (Var26 Lemma 4.5(a)) gives two edges;
both meet the loop's vertex, and their other ends coincide since that end is divalent. -/
theorem exists_sheetSwapData_of_isLoopAt (hM : M.IsFD g) {h : E(combinatorialType M.graph)}
    {x₀ : Σ v : V(T), Quotient (M.vertexRel v)}
    (hh : (combinatorialType M.graph).IsLoopAt h.val x₀) :
    ∃ (ℓ : E(T)) (u v : V(T)) (i j : Fin d), T.IsLink ℓ.val u.val v.val ∧ T.degree v.val = 1 ∧
      M.vertexRel u i j ∧ M.vertexRel v i j ∧
      (∀ k k', M.edgeRel ℓ k k' ↔ M.edgeRel ℓ (Equiv.swap i j k) (Equiv.swap i j k')) ∧
      (Quotient.mk _ i : Quotient (M.edgeRel ℓ)) ≠ Quotient.mk _ j ∧
      h.val = {⟨ℓ, Quotient.mk _ i⟩, ⟨ℓ, Quotient.mk _ j⟩} := by
  classical
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M.graph) := by rw [edgeSet_graph]; infer_instance
  have : M.graph.Loopless := M.loopless_graph
  set φ := M.toDTMorphism
  set D := M.graph.deleteDangling with hD
  have hG := M.connected_graph
  have hcm := hM.isChangeMinimal
  obtain ⟨ℓ, ⟨v, hℓv, hv1⟩, hall⟩ := hM.exists_leafEdge_of_isLoopAt hh
  obtain ⟨u', hvu⟩ := hℓv
  set u : V(T) := ⟨u', hvu.right_mem⟩
  have hl : T.IsLink ℓ.val u.val v.val := hvu.symm
  have huv : u ≠ v := fun h' ↦ hl.ne (congrArg Subtype.val h')
  -- an edge of the loop, and the loop passes above the leaf
  obtain ⟨e₀, he₀D, he₀h⟩ := exists_eq_chain_of_mem_edgeSet h.prop
  have he₀ : e₀ ∈ h.val := he₀h ▸ mem_chain_self he₀D
  obtain ⟨s₀, b₀⟩ := e₀
  obtain rfl : ℓ = s₀ := (hall _ he₀).symm
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep b₀
  have hpa : φ.PassesAbove h v := ⟨⟨_, M.mem_edgeSet_graph' _⟩, he₀, ⟨⟨v, Quotient.mk _ i₀⟩,
    M.mem_vertexSet_graph _⟩, rfl, (M.isLink_mk hl i₀).inc_right⟩
  have hidx : ∀ e : E(M.graph), e.val ∈ h.val → φ.edgeIndex e = 1 := fun e he ↦
    hM.edgeIndex_eq_one_of_passesAbove hv1 hpa he
  -- the entry `2` at the leaf column counts the edges of the loop
  have hpo := DTMorphism.IsChangeMinimal.passOnce φ hG M.isTree hcm hM.hasFullRank
  have H := (φ.passOnce_iff hG fun w _ ↦ hcm w).mp hpo
  have h2 := (H h ℓ).1 v hv1 hl.inc_right hpa
  have hcard : h.val.ncard = 2 := by
    have hent : φ.edgeLengthMatrix h ℓ = ({e : E(M.graph) | e.val ∈ h.val}.ncard : ℝ) := by
      rw [← finsum_one, Nat.cast_finsum_mem (Set.toFinite _)]
      refine finsum_congr fun e ↦ ?_
      rw [finsum_eq_if, finsum_eq_if]
      by_cases he : e.val ∈ h.val
      · have hm : φ.edgeMap e = ℓ := hall _ he
        simp [he, hm, hidx e he]
      · simp [he]
    have himg : Subtype.val '' {e : E(M.graph) | e.val ∈ h.val} = h.val := by
      ext e
      exact ⟨fun ⟨e', he', hee⟩ ↦ hee ▸ he', fun he ↦ ⟨⟨e, M.mem_edgeSet_graph' e⟩, he, rfl⟩⟩
    rw [h2] at hent
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact_mod_cast hent.symm
  obtain ⟨E₁, E₂, hne, hE⟩ := Set.ncard_eq_two.mp hcard
  have hE₁h : E₁ ∈ h.val := hE ▸ Set.mem_insert _ _
  have hE₂h : E₂ ∈ h.val := hE ▸ Set.mem_insert_of_mem _ rfl
  have hhD : ∀ e ∈ h.val, e ∈ E(D) := fun e he ↦ (he₀h ▸ he : e ∈ chain M.graph _).1
  have hE₁D := hhD _ hE₁h
  have hE₂D := hhD _ hE₂h
  obtain ⟨s₁, b₁⟩ := E₁
  obtain rfl : ℓ = s₁ := (hall _ hE₁h).symm
  obtain ⟨i, rfl⟩ := Quotient.exists_rep b₁
  obtain ⟨s₂, b₂⟩ := E₂
  obtain rfl : ℓ = s₂ := (hall _ hE₂h).symm
  obtain ⟨j, rfl⟩ := Quotient.exists_rep b₂
  have hij : (Quotient.mk _ i : Quotient (M.edgeRel ℓ)) ≠ Quotient.mk _ j := fun h' ↦
    hne (by rw [h'])
  -- the vertex of the loop meets both edges, and lies over `u`
  have hfin : h.val.Finite := Set.toFinite _
  have hEss : (essentialVertices M.graph).Finite :=
    (Set.toFinite V(M.graph)).subset fun z hz ↦ vertexSet_deleteDangling_subset hz.1
  have hle : ∀ e x, D.incMult e x ≤ 1 := fun e x ↦ by
    by_cases hi : D.Inc e x
    · rw [incMult_of_not_isLoopAt D hi fun hl' ↦
        M.graph.not_isLoopAt e x (deleteDangling_isLink.mp hl').1]
    · rw [incMult_eq_zero D hi]
      exact zero_le_one
  have hcount := count_chainEnds hfin hEss hh.2.1
  rw [← hD] at hcount
  rw [hh.2.2.2] at hcount
  have htf : hfin.toFinset = {⟨ℓ, Quotient.mk _ i⟩, ⟨ℓ, Quotient.mk _ j⟩} := by
    ext e
    simp [hE]
  rw [htf, Finset.sum_pair hne] at hcount
  simp only [Multiset.insert_eq_cons, Multiset.count_cons_self, Multiset.count_singleton_self]
    at hcount
  have hinc : ∀ e, D.incMult e x₀ = 1 → D.Inc e x₀ := fun e he ↦ by
    by_contra hi
    rw [incMult_eq_zero D hi] at he
    exact zero_ne_one he
  have h1 := hle ⟨ℓ, Quotient.mk _ i⟩ x₀
  have h2' := hle ⟨ℓ, Quotient.mk _ j⟩ x₀
  have hi₀ := hinc _ (by omega : D.incMult ⟨ℓ, Quotient.mk _ i⟩ x₀ = 1)
  have hj₀ := hinc _ (by omega : D.incMult ⟨ℓ, Quotient.mk _ j⟩ x₀ = 1)
  have hx₀2 : T.degree x₀.1.val = 2 := hM.degree_eq_two_of_isLoopAt hh
  obtain ⟨w, q⟩ := x₀
  obtain ⟨hwℓ, k₁, hk₁, hk₁'⟩ := M.graph_inc.mp (hi₀.mono deleteDangling_le)
  obtain ⟨-, k₂, hk₂, hk₂'⟩ := M.graph_inc.mp (hj₀.mono deleteDangling_le)
  change T.degree w.val = 2 at hx₀2
  obtain rfl : w = u := by
    rcases hwℓ.eq_or_eq_of_isLink hl with h' | h'
    · exact Subtype.ext h'
    · rw [show w = v from Subtype.ext h', hv1] at hx₀2
      exact absurd hx₀2 (by norm_num)
  have hu : M.vertexRel u i j := by
    have a₁ := M.mk_eq_mk_of_mk_eq_mk hl.inc_left hk₁
    have a₂ := M.mk_eq_mk_of_mk_eq_mk hl.inc_left hk₂
    exact Quotient.exact (a₁.symm.trans (hk₁'.trans hk₂'.symm) |>.trans a₂)
  -- the other end `C` of `[ℓ, i]` is divalent, so `[ℓ, j]` meets it too
  set C : Σ v : V(T), Quotient (M.vertexRel v) := ⟨v, Quotient.mk _ i⟩
  have hCi : D.Inc ⟨ℓ, Quotient.mk _ i⟩ C :=
    (IsSubgraph.inc_congr deleteDangling_le hE₁D).mpr (M.isLink_mk hl i).inc_right
  have hCx : C ≠ ⟨u, q⟩ := fun h' ↦ huv (congrArg Sigma.fst h').symm
  have hCe : C ∉ essentialVertices M.graph := fun hCe ↦ by
    have := mem_chainEnds_of_inc hfin hEss hE₁h hCe hCi
    rw [hh.2.2.2] at this
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self]
      at this
    exact hCx this
  have hC2 : D.degree C = 2 := by
    by_contra h'
    exact hCe ⟨hCi.vertex_mem, h'⟩
  obtain ⟨F, hF, hFC⟩ := exists_inc_notMem_of_sum_lt (G := D) {⟨ℓ, Quotient.mk _ i⟩}
    (by rw [Finset.sum_singleton, hC2]; have := hle ⟨ℓ, Quotient.mk _ i⟩ C; omega)
  have hFh : F ∈ h.val := by
    rw [val_eq_chain_of_mem hE₁h]
    exact mem_chain_of_inc hC2 hCi hFC
  rw [hE] at hFh
  rcases hFh with rfl | rfl
  · exact absurd (Finset.mem_singleton_self _) hF
  obtain ⟨-, k, hk, hk'⟩ := M.graph_inc.mp (hFC.mono deleteDangling_le)
  have hv : M.vertexRel v i j := by
    have a := M.mk_eq_mk_of_mk_eq_mk hl.inc_right hk
    exact Quotient.exact (hk'.symm.trans a)
  -- `[ℓ, i]` and `[ℓ, j]` are alone in their classes (index 1)
  have hsing : ∀ i', (⟨ℓ, Quotient.mk _ i'⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈ h.val →
      ∀ k, M.edgeRel ℓ k i' ↔ k = i' := fun i' hi' k ↦ by
    have h1 : M.edgeIndex ⟨_, M.mem_edgeSet_graph' ⟨ℓ, Quotient.mk _ i'⟩⟩ = 1 := hidx _ hi'
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
    have hmem : ∀ k, k ∈ {k | Quotient.mk (M.edgeRel ℓ) k = Quotient.mk _ i'} ↔ k = a := by
      intro k
      rw [ha, Set.mem_singleton_iff]
    have hia : i' = a := (hmem i').mp rfl
    subst hia
    exact ⟨fun h' ↦ (hmem k).mp (Quotient.sound h'), fun h' ↦ h' ▸ (M.edgeRel ℓ).iseqv.refl _⟩
  exact ⟨ℓ, u, v, i, j, hl, hv1, hu, hv, swap_rel_iff_of_singleton _ (hsing i hE₁h)
    (hsing j hE₂h), hij, hE⟩

end FDLoop

section Lift

variable {α β : Type*} {T : Graph α β} [T.Loopless] [Fintype E(T)] {t : E(T)} {d m : ℕ}
  {g : ℤ} {M : GluingDatum T d} {L : M.Labelling m m} {M₀ : GluingDatum (T.contract {t.val}) d}

omit [T.Loopless] [Fintype E(T)] in
/-- At a T-wall, a loop of `H₀` through the edge `e` is, read through `f` and the limit of a
full-dimensional member `N`, a loop of `H(N)`: `H(N) ≅ H(G_N / F)` (no chain inside `F`) and
`G_N / F ≅ G(N.limit)` carry it. -/
theorem isLoopAt_chain_edgeOver (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (hN : N.datum.IsFD g)
    (hgN : N.limit.graph.genus = N.datum.graph.genus) {e : E(M₀.graph.deleteDangling)}
    {x : Σ v : V(T.contract {t.val}), Quotient (M₀.vertexRel v)}
    (hx : (combinatorialType M₀.graph).IsLink (chain M₀.graph e.val) x x) :
    ∃ U, (combinatorialType N.datum.graph).IsLink
      (chain N.datum.graph (N.isLimit.edgeOver (f.graphEdge e.val))) U U := by
  classical
  set hN₀ := N.isLimit
  set G := N.datum.graph
  set S := N.datum.edgesAbove N.edge
  have := hN₀.loopless_contract
  have : G.Loopless := N.datum.loopless_graph
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite V(N.tree.contract {N.edge.val}) := N.limit.finite_vertexSet.to_subtype
  have : Finite E(N.tree.contract {N.edge.val}) := N.limit.finite_edgeSet.to_subtype
  have : Finite V(G) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(G) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(N.limit.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(N.limit.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(G.contract S) := Finite.of_equiv _ hN₀.contractIso.vertexEquiv.symm
  have : Finite E(G.contract S) := Finite.of_equiv _ hN₀.contractIso.edgeEquiv.symm
  have hG := N.datum.connected_graph
  have hg2 := hN.two_le_genus
  -- the loop in `H(N.limit)` and in `H(G / S)`
  have hx₁ := f.isLink_combinatorialType hx
  have hx₂ := isLink_combinatorialType_of_graphIso hN₀.contractIso.symm N.limit.connected_graph
    (fv := fun z ↦ (hN₀.contractIso.symm.vertexEquiv ⟨z, N.limit.mem_vertexSet_graph z⟩).val)
    (fe := hN₀.edgeOver) (fun z ↦ rfl) (fun e ↦ by
      rw [Graph.Iso.symm_edgeEquiv, IsLimit.contractIso_edgeEquiv, Equiv.symm_symm,
        IsLimit.contractEdgeEquiv_val]) hx₁
  -- `H(G) ≅ H(G / S)`
  have hm : Nat.card E(combinatorialType N.datum.graph) = m := by
    rw [Nat.card_congr N.labelling.source, Nat.card_fin]
  have hm₀ : Nat.card E(combinatorialType N.limit.graph) = m := by
    rw [← Nat.card_congr f.typeEdgeEquiv, hH]
  obtain ⟨Φ, hΦ⟩ := exists_iso_combinatorialType_contract hG hg2 (hN₀.genus_contract_eq hgN)
    fun _ hc ↦ hN₀.not_subset_edgesAbove hgN (hm₀.trans hm.symm) hc
  -- the edge `E` over `f e`, and its chain
  set E := hN₀.edgeOver (f.graphEdge e.val)
  have heD : ¬ M₀.graph.IsDanglingEdge e.val :=
    ((Set.ext_iff.mp edgeSet_deleteDangling e.val).mp e.prop).2
  have hED : E ∈ E(G.deleteDangling) := by
    rw [edgeSet_deleteDangling]
    exact ⟨N.datum.mem_edgeSet_graph' _, (hN₀.isDanglingEdge_edgeOver_iff hgN _).not.mpr
      ((f.isDanglingEdge_graphEdge_iff _).not.mpr heD)⟩
  obtain ⟨U, V, hUV⟩ := combinatorialType_isLink_chain hG hg2 hED
  have hΦl := (Φ.map_isLink_iff ⟨_, hUV.edge_mem⟩ ⟨U, hUV.left_mem⟩ ⟨V, hUV.right_mem⟩).mpr hUV
  -- both edges of `H(G / S)` contain `E`
  have hEK : E ∈ hN₀.edgeOver '' (f.graphEdge '' chain M₀.graph e.val) :=
    ⟨_, ⟨_, mem_chain_self e.prop, rfl⟩, rfl⟩
  have hEΦ : E ∈ (Φ.edgeEquiv ⟨_, hUV.edge_mem⟩).val := by
    rw [hΦ]
    exact ⟨mem_chain_self hED, (hN₀.edgeOver_mem _).2⟩
  have hK : (Φ.edgeEquiv ⟨_, hUV.edge_mem⟩).val =
      hN₀.edgeOver '' (f.graphEdge '' chain M₀.graph e.val) :=
    (val_eq_chain_of_mem hEΦ).trans (val_eq_chain_of_mem (h := ⟨_, hx₂.edge_mem⟩) hEK).symm
  rw [hK] at hΦl
  obtain ⟨hU, hV⟩ | ⟨hU, hV⟩ := hΦl.eq_and_eq_or_eq_and_eq hx₂ <;>
  · have hUV' : U = V := congrArg Subtype.val (Φ.vertexEquiv.injective (Subtype.ext
      (hU.trans hV.symm)))
    exact ⟨U, hUV' ▸ hUV⟩

omit [T.Loopless] [Fintype E(T)] in
open scoped Classical in
/-- (§2 items 3–4) The lift. Let `{e, e'}` lie on a chain of `M₀` whose chain in a
full-dimensional member `(N, f)` is a loop of `H(N)`. `N`'s sheet swap of that loop induces `ψ₀`
on the limit (`IsLimit.exists_iso`); read through `f`, it swaps `e` and `e'`, fixes everything
else, and fixes the branch of `(N, f)`. -/
theorem exists_swap_sameBranchVia_of_isLoopAt (N : CompatibleMember L M₀) (f : M₀.Iso N.limit)
    (hN : N.datum.IsFD g) (hgN : N.limit.graph.genus = N.datum.graph.genus)
    {e e' : E(M₀.graph.deleteDangling)} (hee : e ≠ e')
    (hl : ∃ U, (combinatorialType N.datum.graph).IsLink
      (chain N.datum.graph (N.isLimit.edgeOver (f.graphEdge e.val))) U U)
    (he' : e'.val ∈ chain M₀.graph e.val) :
    ∃ τ : M₀.Iso M₀, τ.xMap = (1, Equiv.swap e e') ∧ N.SameBranchVia (τ.trans f) N f := by
  classical
  set hN₀ := N.isLimit
  obtain ⟨U, hU⟩ := hl
  set E := hN₀.edgeOver (f.graphEdge e.val)
  set E' := hN₀.edgeOver (f.graphEdge e'.val)
  have hinj : ∀ a b, hN₀.edgeOver (f.graphEdge a) = hN₀.edgeOver (f.graphEdge b) → a = b :=
    fun a b hab ↦ f.graphEdge_bijective.1 (hN₀.edgeOver_injective hab)
  have hEE : E ≠ E' := fun h' ↦ hee (Subtype.ext (hinj _ _ h'))
  have heD : ¬ M₀.graph.IsDanglingEdge e.val :=
    ((Set.ext_iff.mp edgeSet_deleteDangling e.val).mp e.prop).2
  have hE'c : E' ∈ chain N.datum.graph E := by
    have h1 := (f.graphEdge_mem_chain_iff e.val e'.val).mpr he'
    exact (hN₀.mem_chain_iff hgN ((f.isDanglingEdge_graphEdge_iff _).not.mpr heD) _).mp h1
  have hED : E ∈ E(N.datum.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]
    exact ⟨N.datum.mem_edgeSet_graph' _, (hN₀.isDanglingEdge_edgeOver_iff hgN _).not.mpr
      ((f.isDanglingEdge_graphEdge_iff _).not.mpr heD)⟩
  have hEc := mem_chain_self hED
  -- the loop of `H(N)` is two sheets over a leaf edge, and `N`'s sheet swap
  obtain ⟨ℓ, u, v, i, j, hlℓ, hv1, hu, hvv, hℓ, -, hc⟩ :=
    exists_sheetSwapData_of_isLoopAt hN (h := ⟨_, hU.edge_mem⟩) hU
  change chain N.datum.graph E = _ at hc
  have hi : (⟨ℓ, Quotient.mk _ i⟩ : Σ s : E(N.tree), Quotient (N.datum.edgeRel s)) ∈
      chain N.datum.graph E := by
    rw [hc]
    exact Set.mem_insert _ _
  have hj : (⟨ℓ, Quotient.mk _ j⟩ : Σ s : E(N.tree), Quotient (N.datum.edgeRel s)) ∈
      chain N.datum.graph E := by
    rw [hc]
    exact Set.mem_insert_of_mem _ rfl
  obtain ⟨ψ, -, hψt, hψi, hψj, hψfix, -⟩ :=
    exists_sheetSwap hlℓ hv1 hu hvv hℓ ((chain_eq_of_mem hi).trans (chain_eq_of_mem hj).symm)
  have h1 := hEc
  have h2 := hE'c
  rw [hc] at h1 h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  have hpair : (E = ⟨ℓ, Quotient.mk _ i⟩ ∧ E' = ⟨ℓ, Quotient.mk _ j⟩) ∨
      (E = ⟨ℓ, Quotient.mk _ j⟩ ∧ E' = ⟨ℓ, Quotient.mk _ i⟩) := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hEE
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hEE
  have hψE : ψ.graphEdge E = E' := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> assumption
  have hψE' : ψ.graphEdge E' = E := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> assumption
  have hψo : ∀ X, X ≠ E → X ≠ E' → ψ.graphEdge X = X := fun X h1 h2 ↦ by
    rcases hpair with ⟨hE1, hE2⟩ | ⟨hE1, hE2⟩
    · exact hψfix X (hE1 ▸ h1) (hE2 ▸ h2)
    · exact hψfix X (hE2 ▸ h2) (hE1 ▸ h1)
  -- the isomorphism induced on the limit swaps `f e` and `f e'`
  have hψN : ψ.tree.edgeEquiv N.edge = N.edge := by rw [hψt]; rfl
  obtain ⟨ψ₀, hψ₀t, hψ₀e⟩ := IsLimit.exists_iso hN₀ hN₀ ψ hψN
  have hψ₀T : ∀ s, ψ₀.tree.edgeEquiv s = s := fun s ↦ by
    have := hψ₀t s
    rw [hψt] at this
    have h' := congrArg Subtype.val this
    exact Subtype.ext h'
  have hψ₀1 : ψ₀.graphEdge (f.graphEdge e.val) = f.graphEdge e'.val :=
    hN₀.edgeOver_injective (by rw [hψ₀e]; exact hψE)
  have hψ₀2 : ψ₀.graphEdge (f.graphEdge e'.val) = f.graphEdge e.val :=
    hN₀.edgeOver_injective (by rw [hψ₀e]; exact hψE')
  have hψ₀3 : ∀ y, y ≠ f.graphEdge e.val → y ≠ f.graphEdge e'.val → ψ₀.graphEdge y = y :=
    fun y h1 h2 ↦ hN₀.edgeOver_injective (by
      rw [hψ₀e]
      exact hψo _ (fun h' ↦ h1 (hN₀.edgeOver_injective h'))
        (fun h' ↦ h2 (hN₀.edgeOver_injective h')))
  have hinv : ∀ y, ψ₀.graphEdge (ψ₀.graphEdge y) = y := fun y ↦ by
    by_cases h1 : y = f.graphEdge e.val
    · rw [h1, hψ₀1, hψ₀2]
    by_cases h2 : y = f.graphEdge e'.val
    · rw [h2, hψ₀2, hψ₀1]
    rw [hψ₀3 y h1 h2, hψ₀3 y h1 h2]
  have hsymm : ∀ y, ψ₀.symm.graphEdge y = ψ₀.graphEdge y := fun y ↦ by
    conv_lhs => rw [← hinv y]
    exact ψ₀.graphEdge_symm_graphEdge _
  -- the branch through `f ∘ ψ₀⁻¹`
  have hbase : N.SameBranchVia (f.trans ψ₀.symm) N f := by
    refine ⟨ψ, hψN, fun s ↦ ?_, fun s k _ ↦ ?_⟩
    · rw [trans_tree_edgeEquiv_apply, ← hψ₀t, Iso.symm_tree, Graph.Iso.symm_edgeEquiv,
        Equiv.apply_symm_apply]
    · rw [sheet_trans]
      change ψ.graphEdge (hN₀.edgeOver (ψ₀.symm.graphEdge (f.graphEdge
        ⟨s, Quotient.mk _ k⟩))) = hN₀.edgeOver (f.graphEdge ⟨s, Quotient.mk _ k⟩)
      rw [← hψ₀e, Iso.graphEdge_graphEdge_symm]
  set τ := f.trans (ψ₀.symm.trans f.symm) with hτ
  refine ⟨τ, ?_, hbase.of_xMap_eq hgN ?_ rfl⟩
  · refine Prod.ext (Equiv.ext fun s ↦ ?_) (Equiv.ext fun c ↦ Subtype.ext ?_)
    · change (f.tree.trans (ψ₀.symm.tree.trans f.symm.tree)).edgeEquiv s = s
      rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, Graph.Iso.trans_edgeEquiv,
        Equiv.trans_apply, Iso.symm_tree, Iso.symm_tree, Graph.Iso.symm_edgeEquiv,
        Graph.Iso.symm_edgeEquiv, (Equiv.symm_apply_eq _).mpr (hψ₀T _).symm,
        Equiv.symm_apply_apply]
    · change τ.graphEdge c.val = (Equiv.swap e e' c).val
      rw [hτ, Iso.graphEdge_trans, Iso.graphEdge_trans, hsymm]
      by_cases h1 : c = e
      · rw [h1, hψ₀1, Iso.graphEdge_symm_graphEdge, Equiv.swap_apply_left]
      by_cases h2 : c = e'
      · rw [h2, hψ₀2, Iso.graphEdge_symm_graphEdge, Equiv.swap_apply_right]
      rw [hψ₀3 _ (fun h' ↦ h1 (Subtype.ext (f.graphEdge_bijective.1 h')))
        (fun h' ↦ h2 (Subtype.ext (f.graphEdge_bijective.1 h'))), Iso.graphEdge_symm_graphEdge,
        Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp only [hτ, Iso.xMap_trans, Iso.xMap_symm, Prod.mk.injEq]
    constructor <;> refine Equiv.ext fun y ↦ ?_ <;>
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

omit [T.Loopless] [Fintype E(T)] in
open scoped Classical in
/-- The lift at a T-wall: a loop of `H₀` is a loop of `H(N)` (`isLoopAt_chain_edgeOver`). -/
theorem exists_swap_sameBranchVia (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (hN : N.datum.IsFD g)
    (hgN : N.limit.graph.genus = N.datum.graph.genus) {e e' : E(M₀.graph.deleteDangling)}
    (hee : e ≠ e') (hl : ∃ x, (combinatorialType M₀.graph).IsLink (chain M₀.graph e.val) x x)
    (he' : e'.val ∈ chain M₀.graph e.val) :
    ∃ τ : M₀.Iso M₀, τ.xMap = (1, Equiv.swap e e') ∧ N.SameBranchVia (τ.trans f) N f :=
  exists_swap_sameBranchVia_of_isLoopAt N f hN hgN hee
    (isLoopAt_chain_edgeOver hH N f hN hgN hl.choose_spec) he'

/-- At a T-wall every label-fixing automorphism fixes the branch of every full-dimensional member:
by induction on the number of edges it moves, peeling off one loop swap
(`exists_swap_sameBranchVia`) at a time. -/
theorem labelAut_sameBranchVia (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m) (hg3 : 3 ≤ g) (N : CompatibleMember L M₀)
    (F : M₀.Iso N.limit) (hN : N.datum.IsFD g) (hgN : N.limit.graph.genus = N.datum.graph.genus)
    (σ : labelAut M₀) : N.SameBranchVia ((labelIso σ).trans F) N F := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite E(M₀.graph.deleteDangling) :=
    (Set.toFinite E(M₀.graph)).subset edgeSet_deleteDangling_subset
  have := Fintype.ofFinite E(M₀.graph.deleteDangling)
  -- the branch is fixed by products
  have hmul : ∀ a b : labelAut M₀, N.SameBranchVia ((labelIso a).trans F) N F →
      N.SameBranchVia ((labelIso b).trans F) N F →
      N.SameBranchVia ((labelIso (a * b)).trans F) N F := by
    intro a b ha hb
    refine ((ha.trans_left (labelIso b)).trans hb).of_xMap_eq hgN ?_ rfl
    rw [Iso.xMap_trans, Iso.xMap_trans, Iso.xMap_trans, labelIso, labelIso, labelIso,
      autX.xMap_iso, autX.xMap_iso, autX.xMap_iso]
    rfl
  suffices key : ∀ n, ∀ σ : labelAut M₀,
      (Finset.univ.filter fun c ↦ σ.val.2 c ≠ c).card = n →
      N.SameBranchVia ((labelIso σ).trans F) N F from key _ σ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro σ hn
  by_cases h0 : ∀ c, σ.val.2 c = c
  · refine (CompatibleMember.SameBranchVia.refl N F).of_xMap_eq hgN ?_ rfl
    rw [Iso.xMap_trans, labelIso, autX.xMap_iso]
    have h1 : σ.val.1 = 1 := σ.prop.2.1
    have h2 : σ.val.2 = 1 := Equiv.ext h0
    rw [h1, h2]
    rfl
  simp only [not_forall] at h0
  obtain ⟨e, he⟩ := h0
  set e' := σ.val.2 e with he'def
  have hl := labelAut_isLoopAt_of_ne (by rw [hg]; exact hM.two_le_genus)
    (two_lt_encard_vertexSet (L := L) hM hg hH hg3) σ he
  have he' : e'.val ∈ chain M₀.graph e.val := by
    rw [← σ.prop.2.2 e]
    exact mem_chain_self e'.prop
  obtain ⟨τ, hτx, hτb⟩ := exists_swap_sameBranchVia hH N F hN hgN (Ne.symm he) hl he'
  have hρ : ((1 : Equiv.Perm E(T.contract {t.val})), Equiv.swap e e') ∈ labelAut M₀ := by
    refine ⟨⟨τ, hτx⟩, rfl, fun c ↦ ?_⟩
    change chain M₀.graph (Equiv.swap e e' c).val = chain M₀.graph c.val
    by_cases h1 : c = e
    · rw [h1, Equiv.swap_apply_left]
      exact chain_eq_of_mem he'
    by_cases h2 : c = e'
    · rw [h2, Equiv.swap_apply_right]
      exact (chain_eq_of_mem he').symm
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  set ρ : labelAut M₀ := ⟨_, hρ⟩ with hρdef
  have hPρ : N.SameBranchVia ((labelIso ρ).trans F) N F := by
    refine hτb.of_xMap_eq hgN (xMap_trans_eq ?_ F) rfl
    rw [hτx, labelIso, autX.xMap_iso]
  have hρσ : ∀ c, (ρ * σ).val.2 c = Equiv.swap e e' (σ.val.2 c) := fun _ ↦ rfl
  have hlt : (Finset.univ.filter fun c ↦ (ρ * σ).val.2 c ≠ c).card < n := by
    rw [← hn]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c hc ↦ ?_).mpr ⟨e, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hρσ] at hc ⊢
      intro hfix
      refine hc ?_
      have hce : c ≠ e := fun h' ↦ he (by subst h'; exact hfix)
      have hce' : c ≠ e' := fun h' ↦ he (σ.val.2.injective (by rw [← h', hfix]; exact h'))
      rw [hfix, Equiv.swap_apply_of_ne_of_ne hce hce']
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact he
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hρσ, ← he'def,
        Equiv.swap_apply_right, ne_eq, not_true_eq_false, not_false_eq_true]
  have hP' := ih _ hlt (ρ * σ) rfl
  have hρρ : ρ * ρ = 1 :=
    Subtype.ext (Prod.ext (mul_one (1 : Equiv.Perm E(T.contract {t.val})))
      (Equiv.swap_mul_self e e'))
  have hσeq : ρ * (ρ * σ) = σ := by rw [← mul_assoc, hρρ, one_mul]
  rw [← hσeq]
  exact hmul ρ (ρ * σ) hPρ hP'

end Lift

end TWallInternal

section StarList

variable {α β : Type*} {T : Graph α β} [T.Loopless] [Fintype E(T)] {t : E(T)} {d m : ℕ}
  {g : ℤ} {M : GluingDatum T d} {L : M.Labelling m m} {M₀ : GluingDatum (T.contract {t.val}) d}

/-- Var26 Rem. 4.6 at a T-wall (`|E(H₀)| = m`), genus at least 3: two members of a star list that
carry the same labelled datum are the same member, that is, branches are points. S1
(`sameBranch_iff_exists_labelAut`) gives a label-fixing `σ` with `σ · [N_q, f_q] = [N_{q'},
f_{q'}]`; every label-fixing automorphism fixes every branch
(`TWallInternal.labelAut_sameBranchVia`), and the star list lists each branch once. -/
theorem IsStarList.eq_of_sameBranch (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hg3 : 3 ≤ g) {r : ℕ} {N : Fin r → CompatibleMember L M₀} {f : ∀ q, M₀.Iso (N q).limit}
    (hs : IsStarList g L M₀ N f) {q q' : Fin r} (hq : (N q).SameBranch (N q')) : q = q' := by
  have hgM : 2 ≤ M.graph.genus := hM.two_le_genus
  have hgen : ∀ q, (N q).limit.graph.genus = (N q).datum.graph.genus := fun q ↦
    (N q).genus_limit hM hg (InCStar.inPStar ⟨hs.2.1 q, (N q).edge, (N q).limit, (N q).isLimit,
      ⟨(f q).symm⟩⟩) (f q)
  let rep : Fin r → BranchRep L M₀ := fun q ↦ ⟨⟨N q, f q⟩, hs.1 q, hgen q⟩
  obtain ⟨σ, hσ⟩ := (sameBranch_iff_exists_labelAut h hg hgM (rep q) (rep q')).mp hq
  change (N q).SameBranchVia ((labelIso σ⁻¹).trans (f q)) (N q') (f q') at hσ
  have hfix : (N q).SameBranchVia ((labelIso σ⁻¹).trans (f q)) (N q) (f q) :=
    TWallInternal.labelAut_sameBranchVia hM hg hH hg3 (N q) (f q) (hs.2.1 q) (hgen q) σ⁻¹
  exact hs.2.2.1 q q' ((hfix.symm (hgen q) (hgen q)).trans hσ)

end StarList

end GluingDatum

end DV19
