/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.Segment
public import DV19.Deformation.FDNonempty
public import DV19.Deformation.LollipopType
public import DV19.Deformation.LoopBridge
public import DV19.Morphism.RestrictComponent

/-!
# Theorem 2 for odd genus: the lollipop trick

DV19, §5.4: "If `g` is odd, attach a loop by a bridge at a point of `Γ`." Let `Γ` have odd genus
`g ≥ 3`, with trivalent model `(H₀, y₀)` (`DV19.Realization.exists_trivalent_tropEquiv`). Split a
non-loop edge `c` of `H₀` and attach a lollipop (`Graph.addLollipop`): a trivalent graph `H` of
even genus `g + 1`. With lengths `y₀` on the old edges, `y₀(c)/2` on each half of `c` and `1` on
the bridge and the loop, the walk (`DV19.GluingDatum.exists_isFD_eq_mulVec_of_isFD`) gives a
member `M` of `𝔽𝔻_{g+1}` of degree `(g + 1)/2 + 1` with `y = A_M ℓ_T`. By Lemma 79
(`DV19.DTMorphism.exists_passesOver_iff_of_loop_bridge`) the loop and the bridge are the only edges
of `H` above a leaf path `t, t'` of the base tree. Deleting `t`, `t'` and everything above them
(`DV19.DTMorphism.restrictComponent`) leaves a DT-morphism, of degree at most that of `M`, whose
source `C` has combinatorial type `H₀` with the lengths `y₀`: its core is the core of `G` without
the chains of the bridge and the loop (`DV19.deleteDangling_eq_edgeInduce_of_chains`), which has
the certificate of `H₀` (`DV19.IsChainLabel.restrict_lollipop`). The end point of the even case
(`DV19.DTMorphism.hasTreeGonalityLE_of_mem_closedCone`) then gives a tropical morphism from a
metric graph equivalent to `Γ`.

## Main statements

* `DV19.Realization.hasTreeGonalityLE_of_odd_of_two_le`.
-/

@[expose] public section

open Graph

namespace DV19

namespace Realization

/-- DV19, §5.4, Theorem 2 for odd genus `g ≥ 3`, by the lollipop trick: a metric graph of odd
genus `g ≥ 2` has tree gonality at most `(g + 1)/2 + 1`. -/
theorem hasTreeGonalityLE_of_odd_of_two_le (Γ : Realization) (hΓ : Γ.graph.Connected)
    (ho : Odd Γ.genus) (hg : 2 ≤ Γ.genus) :
    HasTreeGonalityLE Γ ((Γ.genus.toNat + 1) / 2 + 1) := by
  classical
  obtain ⟨α, β, H₀, hV, hE, y₀, hy₀, hH₀, h3, hgH₀, hΓH₀⟩ := Γ.exists_trivalent_tropEquiv hΓ hg
  have : Finite V(H₀) := hV.to_subtype
  have : Finite E(H₀) := hE.to_subtype
  -- a non-loop edge `c` of `H₀`
  obtain ⟨c, a₁, a₂, hc, hne⟩ : ∃ c a₁ a₂, H₀.IsLink c a₁ a₂ ∧ a₁ ≠ a₂ := by
    obtain ⟨x, hx⟩ := hH₀.nonempty
    obtain ⟨e, y, h, hxy⟩ := exists_isLink_ne_of_odd_degree (G := H₀) (x := x)
      (by rw [h3 x hx]; decide)
    exact ⟨e, x, y, h, hxy⟩
  set H := H₀.addLollipop c a₁ a₂ with hH
  have hHc : H.Connected := hH₀.addLollipop hc
  have h3H : ∀ x ∈ V(H), H.degree x = 3 := by
    rintro x ((rfl | rfl) | ⟨a, ha, rfl⟩)
    · exact degree_addLollipop_p hc
    · exact degree_addLollipop_q hc
    · rw [degree_addLollipop_inl hc, h3 a ha]
  have hgH : H.genus = Γ.genus + 1 := by rw [genus_addLollipop hc, hgH₀]
  -- the lengths: `y₀` on the old edges, half of `y₀ c` on each half of `c`, 1 on the lollipop
  set y₀' : β → ℝ := fun e ↦ if he : e ∈ E(H₀) then y₀ ⟨e, he⟩ else 0 with hy₀'
  set y : E(H) → ℝ := fun h ↦ Sum.elim (fun e ↦ if e = c then y₀' c / 2 else y₀' e)
    (fun o ↦ Option.elim o (y₀' c / 2) fun _ ↦ 1) h.val with hy
  have hy₀'0 : ∀ e, 0 ≤ y₀' e := fun e ↦ by
    simp only [hy₀']
    split_ifs
    exacts [hy₀.1 _, le_rfl]
  have hy0 : ∀ h, 0 ≤ y h := by
    rintro ⟨e | o, -⟩
    · simp only [hy, Sum.elim_inl]
      split_ifs
      · exact div_nonneg (hy₀'0 c) zero_le_two
      · exact hy₀'0 e
    · rcases o with _ | b
      · exact div_nonneg (hy₀'0 c) zero_le_two
      · exact zero_le_one
  -- the walk gives a member `M` of `𝔽𝔻_{g+1}` with `y = A_M ℓ_T`, `ℓ_T ≥ 0`
  obtain ⟨α', β', T, _, _, M, hM, ⟨f₀⟩⟩ := exists_isFD_of_trivalent H hHc h3H (by omega)
    (by rw [hgH]; exact ho.add_one)
  obtain ⟨α'', β'', T, _, _, M, f, ℓT, hM, hℓ0, heq⟩ :=
    GluingDatum.exists_isFD_eq_mulVec_of_isFD H hM f₀ hy0
  have hG := M.connected_graph
  have hT := M.isTree
  have hg2 : 2 ≤ M.graph.genus := hM.two_le_genus
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have hcm := hM.isChangeMinimal
  have hfr := hM.hasFullRank
  -- the lollipop in `H(M)` and Lemma 79
  have hqV : (.inr true : α ⊕ Bool) ∈ V(H) := Or.inl (Or.inr rfl)
  have hbE : (.inr (some false) : β ⊕ Option Bool) ∈ E(H) :=
    (addLollipop_isLink_bridge hc).edge_mem
  have hlE : (.inr (some true) : β ⊕ Option Bool) ∈ E(H) := (addLollipop_isLink_loop hc).edge_mem
  have hA : (DV19.combinatorialType M.graph).degree (f.vertexEquiv ⟨_, hqV⟩).val = 3 := by
    rw [f.degree_vertexEquiv]
    exact degree_addLollipop_q hc
  have hbA : (DV19.combinatorialType M.graph).Inc (f.edgeEquiv ⟨_, hbE⟩).val
      (f.vertexEquiv ⟨_, hqV⟩).val :=
    (f.map_inc_iff _ _).mpr (addLollipop_isLink_bridge hc).inc_right
  have hbr : (f.edgeEquiv ⟨_, hbE⟩).val ∈ (DV19.combinatorialType M.graph).bridgeSet :=
    mem_bridgeSet.mpr ((f.isBridge_edgeEquiv_iff ⟨_, hbE⟩).mpr (isBridge_addLollipop hc))
  have hlA : (DV19.combinatorialType M.graph).IsLoopAt (f.edgeEquiv ⟨_, hlE⟩).val
      (f.vertexEquiv ⟨_, hqV⟩).val :=
    (f.map_isLink_iff _ _ _).mpr (addLollipop_isLink_loop hc)
  obtain ⟨u, v, t, t', htt', hu2, hv1, htu, ht'u, htv, hPt, hPt'⟩ :=
    M.toDTMorphism.exists_passesOver_iff_of_loop_bridge hG hT hcm hfr hA hbA hbr hlA
  -- cut off the leaf path `t, t'`
  set N : Set β'' := {s | s ∈ E(T) ∧ s ≠ t.val ∧ s ≠ t'.val} with hN
  obtain ⟨σ, lab, hcert, hσ, hlab⟩ := IsChainLabel.exists_of_iso_eq hG hg2 f
  -- an edge of `G̃` lies in the chain of its label
  have hclass : ∀ x ∈ E(M.graph.deleteDangling), ∀ hh : lab x ∈ E(H),
      x ∈ (f.edgeEquiv ⟨lab x, hh⟩).val := fun x hx hh ↦ by
    rw [← hlab (lab x) hh]
    exact ⟨hx, rfl⟩
  -- edges with labels other than the bridge and the loop are above `N`
  have hNlab : ∀ x : E(M.graph), x.val ∈ E(M.graph.deleteDangling) → lab x.val ∈ restLabels →
      (M.toDTMorphism.edgeMap x).val ∈ N := by
    intro x hx hr
    have hh := hcert.mem x.val hx
    have hxc := hclass x.val hx hh
    refine ⟨(M.toDTMorphism.edgeMap x).prop, fun hxt ↦ ?_, fun hxt ↦ ?_⟩
    · have h1 := (hPt (f.edgeEquiv ⟨lab x.val, hh⟩)).mp ⟨x, hxc, Subtype.ext hxt⟩
      exact hr.2 (congrArg Subtype.val (f.edgeEquiv.injective h1))
    · have h1 := (hPt' (f.edgeEquiv ⟨lab x.val, hh⟩)).mp ⟨x, hxc, Subtype.ext hxt⟩
      exact hr.1 (congrArg Subtype.val (f.edgeEquiv.injective h1))
  -- an edge with label `h` meets `σ v` when `h` meets `v`
  have hex : ∀ h ∈ E(H), ∀ v ∈ V(H), H.incMult h v ≠ 0 →
      ∃ x ∈ E(M.graph.deleteDangling), lab x = h ∧ M.graph.deleteDangling.Inc x (σ v) := by
    intro h hh v hv h0
    by_contra hno
    push Not at hno
    refine h0 ?_
    rw [← hcert.mult h hh v hv]
    exact finsum_mem_eq_zero_of_forall_eq_zero fun x ⟨hx, hxh⟩ ↦
      M.graph.deleteDangling.incMult_eq_zero (hno x hx hxh)
  have hx₀ : ∃ e : E(M.graph), (M.toDTMorphism.edgeMap e).val ∈ N ∧
      M.graph.Inc e.val (σ (.inl a₁)) := by
    obtain ⟨x, hx, hxl, z, hxz⟩ := hex (.inl c) (addLollipop_isLink_inl_self hc).edge_mem
      (.inl a₁) (Or.inr ⟨a₁, hc.left_mem, rfl⟩) (by rw [incMult_addLollipop_inl_self hc]; simp)
    exact ⟨⟨x, edgeSet_deleteDangling_subset hx⟩,
      hNlab _ hx (by rw [hxl]; simp [restLabels]), z, deleteDangling_le.isLink_mono hxz⟩
  have hTN : (T.edgeInduce N).Connected := by
    have huv : u.val ≠ v.val := fun h ↦ by
      have := hu2
      rw [h, hv1] at this
      omega
    obtain ⟨z, htz⟩ := htu
    have htuv : T.IsLink t.val u.val v.val := by
      rcases htv.eq_or_eq_of_isLink htz with h | h
      · exact absurd h.symm huv
      · rwa [← h] at htz
    obtain ⟨w, htw⟩ := ht'u
    have hwu : w ≠ u.val := fun h ↦ T.not_isLoopAt _ _ (h ▸ htw :)
    have hwv : w ≠ v.val := fun h ↦ htt' (Subtype.ext (hT.2.eq_of_isLink (h ▸ htw) htuv))
    -- `v` is a leaf of `T` with edge `t`
    obtain ⟨f₁, z₁, hinc₁, hl₁, -⟩ := exists_incidenceSet_eq_singleton_of_degree_eq_one hv1
    have hf₁ : f₁ = t.val := by
      have : t.val ∈ T.incidenceSet v.val := htuv.inc_right
      rw [hinc₁] at this
      exact this.symm
    subst hf₁
    have hz₁ : z₁ = u.val := by
      rcases hl₁.eq_and_eq_or_eq_and_eq htuv.symm with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h.symm huv
    subst hz₁
    have hT₁ : (T.deleteVerts {v.val}).Connected := hT.1.deleteVerts_leaf hinc₁ hl₁ huv
    -- then `u` is a leaf with edge `t'`
    have hu1 : (T.deleteVerts {v.val}).degree u.val = 1 := by
      have h := degree_deleteVerts_leaf_add hinc₁ hl₁ huv
      simp only [↓reduceIte, hu2] at h
      omega
    have : Finite E(T.deleteVerts {v.val}) :=
      Finite.Set.subset E(T) (deleteVerts_le (G := T) (X := {v.val})).edgeSet_mono
    obtain ⟨f₂, z₂, hinc₂, hl₂, hz₂⟩ := exists_incidenceSet_eq_singleton_of_degree_eq_one hu1
    have hT₂ : ((T.deleteVerts {v.val}).deleteVerts {u.val}).Connected :=
      hT₁.deleteVerts_leaf hinc₂ hl₂ hz₂
    have ht'₁ : (T.deleteVerts {v.val}).IsLink t'.val u.val w :=
      (deleteVerts_isLink _ _).mpr ⟨htw, huv, hwv⟩
    have hf₂ : f₂ = t'.val := by
      have : t'.val ∈ (T.deleteVerts {v.val}).incidenceSet u.val := ht'₁.inc_left
      rw [hinc₂] at this
      exact this.symm
    subst hf₂
    -- the vertices of the subgraph formed by `N` are those of `T` without `u` and `v`
    have hV : ∀ x ∈ V(T.edgeInduce N), x ∈ V((T.deleteVerts {v.val}).deleteVerts {u.val}) := by
      rintro x ⟨s, ⟨hsT, hst, hst'⟩, a, hsa⟩
      have hxv : x ≠ v.val := fun h ↦ hst (by
        have : s ∈ T.incidenceSet v.val := h ▸ hsa.inc_left
        rw [hinc₁] at this
        exact this)
      have hav : a ≠ v.val := fun h ↦ hst (by
        have : s ∈ T.incidenceSet v.val := h ▸ hsa.inc_right
        rw [hinc₁] at this
        exact this)
      have hxu : x ≠ u.val := fun h ↦ hst' (by
        have : s ∈ (T.deleteVerts {v.val}).incidenceSet u.val :=
          ⟨a, (deleteVerts_isLink _ _).mpr ⟨h ▸ hsa, h ▸ hxv, hav⟩⟩
        rw [hinc₂] at this
        exact this)
      rw [vertexSet_deleteVerts, vertexSet_deleteVerts]
      exact ⟨⟨hsa.left_mem, hxv⟩, hxu⟩
    -- its links are those of `T` without `u` and `v`
    have hlink : ∀ s a b, ((T.deleteVerts {v.val}).deleteVerts {u.val}).IsLink s a b →
        (T.edgeInduce N).IsLink s a b := by
      intro s a b h
      rw [deleteVerts_isLink, deleteVerts_isLink] at h
      obtain ⟨⟨h, ha, hb⟩, ha', hb'⟩ := h
      refine edgeInduce_isLink.mpr ⟨⟨h.edge_mem, fun hst ↦ ?_, fun hst ↦ ?_⟩, h⟩
      · rw [hst] at h
        rcases htuv.inc_right.eq_or_eq_of_isLink h with h' | h'
        exacts [ha h'.symm, hb h'.symm]
      · rw [hst] at h
        rcases htw.inc_left.eq_or_eq_of_isLink h with h' | h'
        exacts [ha' h'.symm, hb' h'.symm]
    obtain ⟨e₀, he₀N, -⟩ := hx₀
    obtain ⟨a₀, b₀, hab₀⟩ := exists_isLink_of_mem_edgeSet (M.toDTMorphism.edgeMap e₀).prop
    rw [connected_iff_forall_reachable]
    refine ⟨⟨a₀, _, he₀N, hab₀.inc_left⟩, fun x x' hx hx' ↦ ?_⟩
    exact (hT₂.reachable (hV x hx) (hV x' hx')).of_forall_isLink id
      (fun s a b h ↦ (hlink s a b h).reachable) hx
  have hTN' : (T.edgeInduce N).IsTree := ⟨hTN, hT.2.anti edgeInduce_le⟩
  have : Fintype E(T.edgeInduce N) := Fintype.ofFinite _
  obtain ⟨k, hkd, hk⟩ := M.toDTMorphism.exists_hasDegree_restrictComponent hTN hx₀
    M.hasDegree_toDTMorphism
  set ψ := M.toDTMorphism.restrictComponent N hx₀ with hψ
  have hset : ∀ h' (hh' : h' ∈ E(H)), (f.edgeEquiv ⟨h', hh'⟩).val =
      {x | x ∈ E(M.graph.deleteDangling) ∧ lab x = h'} := fun h' hh' ↦ (hlab h' hh').symm
  have hCK : (M.toDTMorphism.componentOver N (σ (.inl a₁))).deleteDangling =
      M.graph.deleteDangling.edgeInduce (lab ⁻¹' restLabels) := by
    set P := M.graph.restrict (M.toDTMorphism.edgesOver N) with hP
    have hσV : ∀ v ∈ V(H), σ v ∈ V(M.graph) := fun v hv ↦
      deleteDangling_le.vertexSet_mono (hcert.bijOn.mapsTo hv).1
    -- edges of `G̃` with labels other than the bridge and the loop are edges of `P`
    have hPlink : ∀ y a b, lab y ∈ restLabels → M.graph.deleteDangling.IsLink y a b →
        P.IsLink y a b := fun y a b hr h ↦
      ⟨⟨edgeSet_deleteDangling_subset h.edge_mem,
        hNlab ⟨y, edgeSet_deleteDangling_subset h.edge_mem⟩ h.edge_mem hr⟩,
        deleteDangling_le.isLink_mono h⟩
    -- along a chain with such a label, ends are joined in `P`
    have hreach : ∀ h (hh : h ∈ E(H)), h ∈ restLabels → ∀ y y' u u',
        lab y = h → lab y' = h → M.graph.deleteDangling.Inc y u →
        M.graph.deleteDangling.Inc y' u' → P.Reachable u u' := by
      intro h hh hr y y' u u' hy hy' hu hu'
      obtain ⟨e₀, -, he₀⟩ := exists_eq_chain_of_mem_edgeSet (f.edgeEquiv ⟨h, hh⟩).prop
      have hmem : ∀ z, z ∈ chain M.graph e₀ ↔ z ∈ E(M.graph.deleteDangling) ∧ lab z = h :=
        fun z ↦ by rw [← he₀, hset h hh]; rfl
      refine reachable_of_mem_chain (fun z hz a b hab ↦ ?_) ((hmem y).mpr ⟨hu.edge_mem, hy⟩)
        ((hmem y').mpr ⟨hu'.edge_mem, hy'⟩) hu hu'
      exact (hPlink z a b (((hmem z).mp hz).2 ▸ hr) hab).reachable
    -- an old vertex is joined to `σ (inl a₁)`
    have hold : ∀ a ∈ V(H₀), P.Reachable (σ (.inl a₁)) (σ (.inl a)) := by
      intro a ha
      refine (hH₀.reachable hc.left_mem ha).of_forall_isLink (fun a ↦ σ (.inl a))
        (fun e x x' hxx' ↦ ?_) (hσV _ (Or.inr ⟨a₁, hc.left_mem, rfl⟩))
      have hxV : (.inl x : α ⊕ Bool) ∈ V(H) := Or.inr ⟨x, hxx'.left_mem, rfl⟩
      have hx'V : (.inl x' : α ⊕ Bool) ∈ V(H) := Or.inr ⟨x', hxx'.right_mem, rfl⟩
      by_cases hec : e = c
      · subst hec
        have hcE : (.inl e : β ⊕ Option Bool) ∈ E(H) :=
          (addLollipop_isLink_inl_self hc).edge_mem
        have hnE : (.inr none : β ⊕ Option Bool) ∈ E(H) := (addLollipop_isLink_half hc).edge_mem
        have hpV : (.inr false : α ⊕ Bool) ∈ V(H) := Or.inl (Or.inl rfl)
        have h1V : (.inl a₁ : α ⊕ Bool) ∈ V(H) := Or.inr ⟨a₁, hc.left_mem, rfl⟩
        have h2V : (.inl a₂ : α ⊕ Bool) ∈ V(H) := Or.inr ⟨a₂, hc.right_mem, rfl⟩
        obtain ⟨y₁, -, hy₁, hi₁⟩ := hex _ hcE _ h1V
          (by rw [incMult_addLollipop_inl_self hc]; simp)
        obtain ⟨y₂, -, hy₂, hi₂⟩ := hex _ hcE _ hpV
          (by rw [incMult_addLollipop_inl_self hc]; simp)
        obtain ⟨y₃, -, hy₃, hi₃⟩ := hex _ hnE _ hpV
          (by rw [incMult_addLollipop_half hc]; simp)
        obtain ⟨y₄, -, hy₄, hi₄⟩ := hex _ hnE _ h2V
          (by rw [incMult_addLollipop_half hc]; simp)
        have hr₁ : (.inl e : β ⊕ Option Bool) ∈ restLabels := by simp [restLabels]
        have hr₂ : (.inr none : β ⊕ Option Bool) ∈ restLabels := by simp [restLabels]
        have h12 : P.Reachable (σ (.inl a₁)) (σ (.inl a₂)) :=
          (hreach _ hcE hr₁ y₁ y₂ _ _ hy₁ hy₂ hi₁ hi₂).trans
            (hreach _ hnE hr₂ y₃ y₄ _ _ hy₃ hy₄ hi₃ hi₄)
        rcases hc.eq_and_eq_or_eq_and_eq hxx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h12, h12.symm]
      · have hiE : (.inl e : β ⊕ Option Bool) ∈ E(H) := by
          rw [edgeSet_addLollipop hc]
          exact Or.inl ⟨e, hxx'.edge_mem, rfl⟩
        have hm : ∀ z, H₀.Inc e z → H.incMult (.inl e) (.inl z) ≠ 0 := fun z hz ↦ by
          rw [incMult_addLollipop_inl_of_ne hec hxx'.edge_mem]
          have := H₀.one_le_incMult hz
          simp only [Sum.elim_inl]
          omega
        obtain ⟨y₁, -, hy₁, hi₁⟩ := hex _ hiE _ hxV (hm x hxx'.inc_left)
        obtain ⟨y₂, -, hy₂, hi₂⟩ := hex _ hiE _ hx'V (hm x' hxx'.inc_right)
        exact hreach _ hiE (by simp [restLabels]) y₁ y₂ _ _ hy₁ hy₂ hi₁ hi₂
    -- every vertex of the subgraph without the bridge and the loop is joined to `σ (inl a₁)`
    have hall : ∀ w ∈ V(M.graph.deleteDangling.edgeInduce (lab ⁻¹' restLabels)),
        P.Reachable (σ (.inl a₁)) w := by
      rintro w ⟨y, hy, hyw⟩
      have hyE := hyw.edge_mem
      have hh := hcert.mem y hyE
      have hr : lab y ∈ restLabels := hy
      rw [edgeSet_addLollipop hc] at hh
      rcases hh with ⟨e, he, hye⟩ | ⟨o, hyo⟩
      · have hiE : lab y ∈ E(H) := hcert.mem y hyE
        by_cases hec : e = c
        · subst hec
          have h1V : (.inl a₁ : α ⊕ Bool) ∈ V(H) := Or.inr ⟨a₁, hc.left_mem, rfl⟩
          obtain ⟨y₁, -, hy₁, hi₁⟩ := hex _ hiE _ h1V
            (by rw [← hye, incMult_addLollipop_inl_self hc]; simp)
          exact (hold a₁ hc.left_mem).trans (hreach _ hiE hr y₁ y _ _ hy₁ rfl hi₁ hyw)
        · obtain ⟨x, x', hxx'⟩ := exists_isLink_of_mem_edgeSet he
          have hxV : (.inl x : α ⊕ Bool) ∈ V(H) := Or.inr ⟨x, hxx'.left_mem, rfl⟩
          have hm : H.incMult (lab y) (.inl x) ≠ 0 := by
            rw [← hye, incMult_addLollipop_inl_of_ne hec he]
            have := H₀.one_le_incMult hxx'.inc_left
            simp only [Sum.elim_inl]
            omega
          obtain ⟨y₁, -, hy₁, hi₁⟩ := hex _ hiE _ hxV hm
          exact (hold x hxx'.left_mem).trans (hreach _ hiE hr y₁ y _ _ hy₁ rfl hi₁ hyw)
      · rcases o with _ | b
        · have hiE : lab y ∈ E(H) := hcert.mem y hyE
          have h2V : (.inl a₂ : α ⊕ Bool) ∈ V(H) := Or.inr ⟨a₂, hc.right_mem, rfl⟩
          obtain ⟨y₁, -, hy₁, hi₁⟩ := hex _ hiE _ h2V
            (by rw [← hyo, incMult_addLollipop_half hc]; simp)
          exact (hold a₂ hc.right_mem).trans (hreach _ hiE hr y₁ y _ _ hy₁ rfl hi₁ hyw)
        · exfalso
          rw [← hyo] at hr
          cases b <;> simp [restLabels] at hr
    -- the chains other than the bridge and the loop
    set R : Set (Set (Σ t : E(T), Quotient (M.edgeRel t))) :=
      {S | ∃ h : E(H), h.val ∈ restLabels ∧ S = (f.edgeEquiv h).val} with hR
    have hRU : ∀ x ∈ E(M.graph.deleteDangling), x ∈ ⋃₀ R ↔ x ∈ lab ⁻¹' restLabels := by
      intro x hx
      constructor
      · rintro ⟨S, ⟨h, hhr, rfl⟩, hxS⟩
        have hxS' : x ∈ (f.edgeEquiv ⟨h.val, h.prop⟩).val := hxS
        rw [hset h.val h.prop] at hxS'
        rw [Set.mem_preimage, hxS'.2]
        exact hhr
      · intro hr
        exact ⟨_, ⟨⟨lab x, hcert.mem x hx⟩, hr, rfl⟩, hclass x hx _⟩
    have hKeq : M.graph.deleteDangling.edgeInduce (⋃₀ R) =
        M.graph.deleteDangling.edgeInduce (lab ⁻¹' restLabels) := edgeInduce_congr hRU
    have hCc : (M.toDTMorphism.componentOver N (σ (.inl a₁))).Connected :=
      DTMorphism.connected_componentOver (hσV _ (Or.inr ⟨a₁, hc.left_mem, rfl⟩))
    rw [← hKeq]
    refine deleteDangling_eq_edgeInduce_of_chains hG hCc DTMorphism.componentOver_le ?_ ?_ ?_
    · -- the chains lie in the component
      rw [hKeq]
      refine IsSubgraph.mk (fun w hw ↦ DTMorphism.mem_vertexSet_componentOver.mpr (hall w hw))
        fun y a b h ↦ ?_
      obtain ⟨hr, hl⟩ := edgeInduce_isLink.mp h
      exact DTMorphism.componentOver_isLink.mpr ⟨(hPlink y a b hr hl).1,
        deleteDangling_le.isLink_mono hl, hall a ⟨y, hr, hl.inc_left⟩⟩
    · -- valencies at least 2
      rw [hKeq]
      rintro w ⟨y, hy, hyw⟩
      by_cases hw2 : M.graph.deleteDangling.degree w = 2
      · exact (hcert.degree_restLabels_of_degree_eq_two hw2 hy hyw).ge
      obtain ⟨v, hv, rfl⟩ := hcert.bijOn.surjOn ⟨hyw.vertex_mem, hw2⟩
      rcases v with a | (_ | _)
      · have ha : a ∈ V(H₀) := by
          rcases hv with (h | h) | ⟨a', ha', h⟩
          · exact absurd h (by simp)
          · exact absurd h (by simp)
          · exact Sum.inl_injective h ▸ ha'
        rw [hcert.degree_restLabels_inl hc h3 ha]
        omega
      · rw [hcert.degree_restLabels_p hc]
      · exfalso
        have h0 := hcert.degree_restLabels_q hc
        have hinc : (M.graph.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).Inc y
            (σ (.inr true)) := by
          obtain ⟨z, hz⟩ := hyw
          exact ⟨z, edgeInduce_isLink.mpr ⟨hy, hz⟩⟩
        have h1 := (M.graph.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).one_le_incMult hinc
        have hle : (M.graph.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).incMult y
            (σ (.inr true)) ≤
            (M.graph.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).degree (σ (.inr true)) := by
          rw [degree_eq_sum_toFinset_incMult]
          exact Finset.single_le_sum
            (f := fun e ↦ (M.graph.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).incMult e
              (σ (.inr true))) (fun _ _ ↦ Nat.zero_le _) (by simpa using hinc.edge_mem)
        omega
    · -- the bridge and the loop pass over `t'` and `t`, outside the component
      intro e he hnR
      have hch := chain_mem_edgeSet_combinatorialType hG hg2 he
      set h := f.edgeEquiv.symm ⟨_, hch⟩ with hh
      have hfh : (f.edgeEquiv h).val = chain M.graph e := by rw [hh, Equiv.apply_symm_apply]
      have hhr : h.val ∉ restLabels := fun hr ↦ hnR ⟨h, hr, hfh.symm⟩
      have hout : ∀ s : E(T), s.val ∉ N → M.toDTMorphism.PassesOver (f.edgeEquiv h) s →
          ∃ x ∈ chain M.graph e, x ∉ E(M.toDTMorphism.componentOver N (σ (.inl a₁))) := by
        rintro s hsN ⟨x, hx, hxs⟩
        refine ⟨x.val, hfh ▸ hx, fun hxC ↦ hsN ?_⟩
        obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet hxC
        obtain ⟨⟨hx', hN'⟩, -, -⟩ := DTMorphism.componentOver_isLink.mp hab
        rw [← hxs]
        exact hN'
      simp only [restLabels, Set.mem_ofPred_eq, not_and_or, not_not] at hhr
      rcases hhr with hb | hl'
      · have : h = ⟨_, hbE⟩ := Subtype.ext hb
        refine hout t' (fun h' ↦ h'.2.2 rfl) ?_
        rw [this]
        exact (hPt' _).mpr rfl
      · have : h = ⟨_, hlE⟩ := Subtype.ext hl'
        refine hout t (fun h' ↦ h'.2.1 rfl) ?_
        rw [this]
        exact (hPt _).mpr rfl
  have hcC := hcert.restrict_lollipop hc h3 hCK
  set ι := hcC.iso with hι
  -- lengths
  set ℓT' : E(T.edgeInduce N) → ℝ := fun s ↦ ℓT ⟨s.val, edgeInduce_le.edgeSet_mono s.prop⟩
  have hfun : (fun h ↦ y₀ (ι.edgeEquiv.symm h)) = ψ.edgeLengthMatrix.mulVec ℓT' := by
    -- the summand of `A ℓ_T` at an edge of `G`
    set g : (Σ t : E(T), Quotient (M.edgeRel t)) → ℝ := fun x ↦
      if hx : x ∈ E(M.graph) then ℓT (M.toDTMorphism.edgeMap ⟨x, hx⟩) /
        M.toDTMorphism.edgeIndex ⟨x, hx⟩ else 0 with hg
    -- the value of `y` at an edge of `H` is the sum of `g` over its chain
    have hyh : ∀ h' : E(H), y h' = ∑ᶠ x ∈ (f.edgeEquiv h').val, g x := fun h' ↦ by
      have := congrFun heq (f.edgeEquiv h')
      simp only [Equiv.symm_apply_apply] at this
      rw [this, DTMorphism.mulVec_edgeLengthMatrix]
    -- the chain of `e` in `C`
    have hιe : ∀ e : E(H₀), (ι.edgeEquiv e).val =
        {x | x ∈ E(M.graph.deleteDangling) ∧ lab x ∈ restLabels ∧
          Sum.elim id (fun _ ↦ c) (lab x) = e.val} := fun e ↦ by
      rw [hι, IsChainLabel.iso_edgeEquiv, hCK]
      ext x
      simp only [edgeSet_edgeInduce, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      tauto
    have hsub : ∀ e : E(H₀), (ι.edgeEquiv e).val ⊆
        E(M.toDTMorphism.componentOver N (σ (.inl a₁))) := fun e x hx ↦ by
      have := (ι.edgeEquiv e).prop
      exact edgeSet_deleteDangling_subset (mem_edgeSet_deleteDangling_of_mem hx)
    funext h
    obtain ⟨e, rfl⟩ := ι.edgeEquiv.surjective h
    simp only [Equiv.symm_apply_apply]
    rw [DTMorphism.mulVec_edgeLengthMatrix]
    have hcongr : ∑ᶠ x ∈ (ι.edgeEquiv e).val,
        (if hx : x ∈ E(M.toDTMorphism.componentOver N (σ (.inl a₁))) then
          ℓT' (ψ.edgeMap ⟨x, hx⟩) / ψ.edgeIndex ⟨x, hx⟩ else 0) =
        ∑ᶠ x ∈ (ι.edgeEquiv e).val, g x := by
      refine finsum_mem_congr rfl fun x hx ↦ ?_
      have hxC := hsub e hx
      have hxG := DTMorphism.mem_edgeSet_of_mem_componentOver hxC
      simp only [hxC, hxG, ↓reduceDIte, hg]
      rfl
    rw [hcongr, hιe]
    have hfinE : ∀ S : Set (Σ t : E(T), Quotient (M.edgeRel t)), S.Finite :=
      fun S ↦ Set.toFinite S
    obtain ⟨e, he⟩ := e
    by_cases hec : e = c
    · subst hec
      have hcE : (.inl e : β ⊕ Option Bool) ∈ E(H) := (addLollipop_isLink_inl_self hc).edge_mem
      have hnE : (.inr none : β ⊕ Option Bool) ∈ E(H) := (addLollipop_isLink_half hc).edge_mem
      have hU : {x | x ∈ E(M.graph.deleteDangling) ∧ lab x ∈ restLabels ∧
          Sum.elim id (fun _ ↦ e) (lab x) = e} =
          (f.edgeEquiv ⟨_, hcE⟩).val ∪ (f.edgeEquiv ⟨_, hnE⟩).val := by
        rw [hset _ hcE, hset _ hnE]
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union, restLabels]
        constructor
        · rintro ⟨hx, ⟨h1, h2⟩, h3⟩
          rcases hlx : lab x with e' | (_ | b)
          · rw [hlx] at h3
            simp only [Sum.elim_inl, id] at h3
            exact Or.inl ⟨hx, by rw [h3]⟩
          · exact Or.inr ⟨hx, rfl⟩
          · rw [hlx] at h1 h2
            cases b <;> simp at h1 h2
        · rintro (⟨hx, hlx⟩ | ⟨hx, hlx⟩) <;> exact ⟨hx, by simp [hlx], by simp [hlx]⟩
      have hdisj : Disjoint (f.edgeEquiv ⟨_, hcE⟩).val (f.edgeEquiv ⟨_, hnE⟩).val := by
        rw [hset _ hcE, hset _ hnE, Set.disjoint_left]
        rintro x ⟨-, h1⟩ ⟨-, h2⟩
        rw [h1] at h2
        exact absurd h2 (by simp)
      rw [hU, finsum_mem_union hdisj (hfinE _) (hfinE _), ← hyh, ← hyh]
      simp only [hy, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Option.elim_none]
      simp only [hy₀', he, ↓reduceDIte]
      ring
    · have hiE : (.inl e : β ⊕ Option Bool) ∈ E(H) := by
        rw [edgeSet_addLollipop hc]
        exact Or.inl ⟨e, he, rfl⟩
      have hU : {x | x ∈ E(M.graph.deleteDangling) ∧ lab x ∈ restLabels ∧
          Sum.elim id (fun _ ↦ c) (lab x) = e} = (f.edgeEquiv ⟨_, hiE⟩).val := by
        rw [hset _ hiE]
        ext x
        simp only [Set.mem_ofPred_eq, restLabels]
        constructor
        · rintro ⟨hx, ⟨h1, h2⟩, h3⟩
          rcases hlx : lab x with e' | (_ | b)
          · rw [hlx] at h3
            simp only [Sum.elim_inl, id] at h3
            exact ⟨hx, by rw [h3]⟩
          · rw [hlx] at h3
            exact absurd h3.symm hec
          · rw [hlx] at h1 h2
            cases b <;> simp at h1 h2
        · rintro ⟨hx, hlx⟩
          exact ⟨hx, by simp [hlx], by simp [hlx]⟩
      rw [hU, ← hyh]
      simp only [hy, Sum.elim_inl, hec, ↓reduceIte, hy₀', he, ↓reduceDIte]
  have hCc : (M.toDTMorphism.componentOver N (σ (.inl a₁))).Connected :=
    DTMorphism.connected_componentOver (by obtain ⟨e, -, he⟩ := hx₀; exact he.vertex_mem)
  have hCg : 2 ≤ (M.toDTMorphism.componentOver N (σ (.inl a₁))).genus :=
    two_le_genus_of_mem_edgeSet_combinatorialType hCc (ι.edgeEquiv ⟨c, hc.edge_mem⟩).prop
  have hℓC := closedCone_iso ι hy₀
  have hψC : (fun h ↦ y₀ (ι.edgeEquiv.symm h)) ∈ ψ.closedCone := by
    rw [hfun]
    have hℓ0' : ∀ s, 0 ≤ ℓT' s := fun s ↦ hℓ0 _
    refine ⟨ℓT', hℓ0', ?_, rfl⟩
    rw [hfun] at hℓC
    exact genus_contract_eq_of_genus_contract_combinatorialType hCc hCg
      (fun c hc ↦ ψ.mem_zeroEdges_mulVec_iff hℓ0' hc) hℓC.2
  have hgon := ψ.hasTreeGonalityLE_of_mem_closedCone hCc hTN' hCg hk hψC (Set.toFinite _)
    (Set.toFinite _) hℓC
  have hiso : (Realization.ofClosedCone H₀ hV hE hy₀).TropEquiv
      (Realization.ofClosedCone (DV19.combinatorialType _) (Set.toFinite _) (Set.toFinite _) hℓC) :=
    .rel _ _ (.isometry (.iso (isLengthIso_ofClosedCone ι hV hE _ _ hy₀)))
  have hd : H.genus.toNat / 2 + 1 = (Γ.genus.toNat + 1) / 2 + 1 := by
    rw [hgH]
    omega
  exact (hgon.of_tropEquiv ((hΓH₀.trans _ _ _ hiso).symm _ _)).mono (by omega)

end Realization

end DV19
