/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.ChainContract
public import DV19.Background.Essential
public import DV19.ForMathlib.Multiset

/-!
# The combinatorial type of a contraction

DV19, §5.4. Let `G` be a finite connected loopless graph of genus `g ≥ 2` and `S` a set of edges
whose contraction keeps the genus, with `G / S` loopless. Then the combinatorial type of `G / S` is
`H(G) / Z`, where `Z` is the set of chains of `G` that lie inside `S`, provided that contracting
`Z` keeps the genus of `H(G)`; with lengths `ℓ` vanishing on `S`, the chain lengths agree
(`DV19.isLengthIso_contract_combinatorialType`). This is what the paper uses when it says that
"the pair `(M, ℓ_T)` refers to the tropical morphism `(M₀, ℓ|_{T₀})`" for a point `ℓ_T` on the
boundary of the cone: the metric graph `(H(M₀), ℓ_H)` is the point of `C̄_{H(M)}`.

The proof is a certificate (`DV19.IsChainLabel`): an edge of the core of `G / S` is labelled by its
chain in `G` (`DV19.chain_contract`: the chains of `G / S` are the chains of `G` without the edges
of `S`), and the vertex `[x]` of `H(G) / Z` goes to the vertex `[x]` of `G / S`. That map is onto
the essential vertices of `G / S` (`DV19.exists_mem_essentialVertices_of_mem_contract`), and both
sides have the same number of vertices, by the genus formula on each side
(`DV19.ncard_vertexSet_contract_combinatorialType`), so it is one-to-one. The ends of the chain
`c \ S` of `G / S` are the vertices over the ends of `c` (`DV19.chainEnds_chain_contract`).

Not in Mathlib or Tau Ceti (combinatorial types are DV19's, Background/CombinatorialType).

## Main statements

* `DV19.isChainLabel_contract`, `DV19.isLengthIso_contract_combinatorialType`.
* `DV19.genus_contract_combinatorialType_eq`,
  `DV19.genus_contract_eq_of_genus_contract_combinatorialType`: contracting `F` keeps the genus of
  `G` iff contracting the chains inside `F` keeps the genus of `H(G)` (used for Remark 80).
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type*} {G : Graph α β} {S : Set β} {Z : Set (Set β)}

/-- The two ends of an edge of `S` lie over one vertex of `G / S`. -/
theorem mk_eq_mk_of_inc_of_mem {k : β} (hk : k ∈ S) {w w' : α} (hw : G.Inc k w)
    (hw' : G.Inc k w') : Quot.mk (G.ContractLink S) w = Quot.mk _ w' := by
  obtain ⟨v, hv⟩ := hw
  rcases hw'.eq_or_eq_of_isLink hv with h | h
  · rw [h]
  · rw [h]
    exact mk_eq_mk_of_isLink hk hv

/-- The vertices met by a chain inside `S` lie over one vertex of `G / S`. -/
theorem mk_eq_mk_of_chain_subset {e : β} (hcS : chain G e ⊆ S) {f g : β} (hf : f ∈ chain G e)
    (hg : g ∈ chain G e) {x y : α} (hx : G.Inc f x) (hy : G.Inc g y) :
    Quot.mk (G.ContractLink S) x = Quot.mk _ y := by
  set P : Set β := {k | k ∈ chain G e ∧
    ∀ w, G.Inc k w → Quot.mk (G.ContractLink S) w = Quot.mk _ x} with hP
  have hfP : f ∈ P := ⟨hf, fun w hw ↦ mk_eq_mk_of_inc_of_mem (hcS hf) hw hx⟩
  have hclosed : ∀ k k', ChainStep G k k' → k ∈ P → k' ∈ P := by
    rintro k k' ⟨w₀, hw₀, hkw₀, hk'w₀⟩ hk
    have hk'c : k' ∈ chain G e := by
      rw [← chain_eq_of_mem hk.1]
      exact mem_chain_of_inc hw₀ hkw₀ hk'w₀
    refine ⟨hk'c, fun w hw ↦ ?_⟩
    exact (mk_eq_mk_of_inc_of_mem (hcS hk'c) hw (deleteDangling_inc_iff.mp hk'w₀).1).trans
      (hk.2 w₀ (deleteDangling_inc_iff.mp hkw₀).1)
  have hsub : chain G f ⊆ P := chain_subset_of_forall_chainStep hclosed hfP
  have hgc : g ∈ chain G f := by rwa [chain_eq_of_mem hf]
  exact ((hsub hgc).2 y hy).symm

/-- Two vertices of `H(G)` over one vertex of `H(G) / Z`, for `Z` a set of chains inside `S`, lie
over one vertex of `G / S`. -/
theorem mk_eq_mk_of_mk_eq_mk_contract (hZ : ∀ c ∈ E(combinatorialType G), c ∈ Z → c ⊆ S)
    {x y : α} (h : Quot.mk ((combinatorialType G).ContractLink Z) x = Quot.mk _ y) :
    Quot.mk (G.ContractLink S) x = Quot.mk _ y := by
  have hr := Quot.eqvGen_exact h
  clear h
  induction hr with
  | rel a b hab =>
    obtain ⟨c, hcZ, hc⟩ := hab
    obtain ⟨⟨e, -, rfl⟩, -, -, hends⟩ := combinatorialType_isLink.mp hc
    obtain ⟨f, hf, hfa⟩ := exists_inc_of_mem_chainEnds (G := G) (h := chain G e) (x := a)
      (by rw [hends]; simp)
    obtain ⟨g, hg, hgb⟩ := exists_inc_of_mem_chainEnds (G := G) (h := chain G e) (x := b)
      (by rw [hends]; simp)
    exact mk_eq_mk_of_chain_subset (hZ _ hc.edge_mem hcZ) hf hg
      (deleteDangling_inc_iff.mp hfa).1 (deleteDangling_inc_iff.mp hgb).1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable (G S Z) in
/-- The map from the vertices of `H(G) / Z` to those of `G / S`: a vertex `[x]` goes to `[x]`
(`DV19.contractTypeVertex_mk`, when `Z` consists of chains inside `S`). -/
noncomputable def contractTypeVertex :
    Quot ((combinatorialType G).ContractLink Z) → Quot (G.ContractLink S) :=
  fun X ↦ Quot.mk _ X.out

theorem contractTypeVertex_mk (hZ : ∀ c ∈ E(combinatorialType G), c ∈ Z → c ⊆ S) (x : α) :
    contractTypeVertex G S Z (Quot.mk _ x) = Quot.mk _ x :=
  mk_eq_mk_of_mk_eq_mk_contract hZ (Quot.out_eq _)

/-- The label class of a chain `c` of `G` in the core of `G / S` is `c \ S`. -/
theorem setOf_chain_eq_sdiff [Finite V(G)] (hG : G.Connected) (hS : G.CyclesLeave S)
    {c : Set β} (hc : c ∈ E(combinatorialType G)) :
    {f | f ∈ E((G.contract S).deleteDangling) ∧ chain G f = c} = c \ S := by
  obtain ⟨e, -, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
  ext f
  constructor
  · rintro ⟨hf, hfe⟩
    obtain ⟨hfK, hfS⟩ := (mem_edgeSet_deleteDangling_contract_iff hG hS).mp hf
    refine ⟨?_, hfS⟩
    rw [← hfe]
    exact mem_chain_self hfK
  · rintro ⟨hf, hfS⟩
    exact ⟨(mem_edgeSet_deleteDangling_contract_iff hG hS).mpr ⟨hf.1, hfS⟩,
      chain_eq_of_mem hf⟩

/-- An essential vertex of `G` lies over an essential vertex of `G / S`. -/
theorem mk_mem_essentialVertices_contract [Finite V(G)] [Finite E(G)] [G.Loopless]
    [(G.contract S).Loopless] (hG : G.Connected) (hS : G.CyclesLeave S) {x : α}
    (hx : x ∈ essentialVertices G) :
    Quot.mk (G.ContractLink S) x ∈ essentialVertices (G.contract S) := by
  have hxK : x ∈ V(G.deleteDangling) := hx.1
  have hxV : x ∈ V(G) := vertexSet_deleteDangling_subset hxK
  refine ⟨?_, fun h2 ↦
    hx.2 ((degree_deleteDangling_contract_eq_two_iff hG hS hxK).mp h2 x ⟨hxK, rfl⟩)⟩
  rw [vertexSet_deleteDangling]
  refine ⟨⟨x, hxV, rfl⟩, fun hd ↦ ?_⟩
  have hxd := (isDanglingVertex_contract_iff hG hS hxV).mp hd x hxV rfl
  rw [vertexSet_deleteDangling] at hxK
  exact hxK.2 hxd

/-- Every essential vertex of `G / S` lies over an essential vertex of `G`. -/
theorem exists_mem_essentialVertices_of_mem_contract [Finite V(G)] [Finite E(G)] [G.Loopless]
    [(G.contract S).Loopless] (hG : G.Connected) (hS : G.CyclesLeave S)
    {Y : Quot (G.ContractLink S)} (hY : Y ∈ essentialVertices (G.contract S)) :
    ∃ x ∈ essentialVertices G, Quot.mk (G.ContractLink S) x = Y := by
  obtain ⟨hYK, hY2⟩ := hY
  rw [vertexSet_deleteDangling] at hYK
  obtain ⟨⟨a, ha, rfl⟩, hnd⟩ := hYK
  have hnd' : ¬ ∀ y ∈ V(G), Quot.mk (G.ContractLink S) y = Quot.mk _ a → G.IsDanglingVertex y :=
    fun h ↦ hnd ((isDanglingVertex_contract_iff hG hS ha).mpr h)
  push Not at hnd'
  obtain ⟨y, hy, hya, hyd⟩ := hnd'
  have hyK : y ∈ V(G.deleteDangling) := by
    rw [vertexSet_deleteDangling]
    exact ⟨hy, hyd⟩
  rw [← hya] at hY2
  have hY2' := mt (degree_deleteDangling_contract_eq_two_iff hG hS hyK).mpr hY2
  push Not at hY2'
  obtain ⟨w, hw, hw2⟩ := hY2'
  exact ⟨w, ⟨hw.1, hw2⟩, hw.2.trans hya⟩

/-- The chains of `G / S` are the chains of `G` not inside `S`, without the edges of `S`. -/
theorem image_sdiff_edgeSet_combinatorialType [Finite V(G)] [Finite E(G)] [G.Loopless]
    [(G.contract S).Loopless] (hG : G.Connected) (hg : 2 ≤ G.genus) (hS : G.CyclesLeave S)
    (hgS : 2 ≤ (G.contract S).genus) (hZ : ∀ c ∈ E(combinatorialType G), c ∈ Z ↔ c ⊆ S) :
    (fun c ↦ c \ S) '' (E(combinatorialType G) \ Z) = E(combinatorialType (G.contract S)) := by
  ext k
  constructor
  · rintro ⟨c, ⟨hc, hcZ⟩, rfl⟩
    obtain ⟨e, -, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
    obtain ⟨f, hf, hfS⟩ := Set.not_subset.mp fun h ↦ hcZ ((hZ _ hc).mpr h)
    have hfK' : f ∈ E((G.contract S).deleteDangling) :=
      (mem_edgeSet_deleteDangling_contract_iff hG hS).mpr ⟨hf.1, hfS⟩
    change chain G e \ S ∈ E(combinatorialType (G.contract S))
    rw [← chain_eq_of_mem hf, ← chain_contract hG hS hf.1 hfS]
    exact chain_mem_edgeSet_combinatorialType hG.contract hgS hfK'
  · intro hk
    obtain ⟨f, hf, rfl⟩ := exists_eq_chain_of_mem_edgeSet hk
    obtain ⟨hfK, hfS⟩ := (mem_edgeSet_deleteDangling_contract_iff hG hS).mp hf
    have hc := chain_mem_edgeSet_combinatorialType hG hg hfK
    refine ⟨chain G f, ⟨hc, fun hcZ ↦ hfS ((hZ _ hc).mp hcZ (mem_chain_self hfK))⟩, ?_⟩
    exact (chain_contract hG hS hfK hfS).symm

/-- Removing the edges of `S` is injective on the chains of `G` not inside `S`. -/
theorem injOn_sdiff_edgeSet_combinatorialType
    (hZ : ∀ c ∈ E(combinatorialType G), c ∈ Z ↔ c ⊆ S) :
    Set.InjOn (fun c ↦ c \ S) (E(combinatorialType G) \ Z) := by
  rintro c ⟨hc, hcZ⟩ c' ⟨hc', -⟩ h
  have h' : c \ S = c' \ S := h
  obtain ⟨f, hf, hfS⟩ := Set.not_subset.mp fun h'' ↦ hcZ ((hZ _ hc).mpr h'')
  have hf' : f ∈ c' := (show f ∈ c' \ S from h' ▸ ⟨hf, hfS⟩).1
  exact (val_eq_chain_of_mem (h := ⟨c, hc⟩) hf).trans
    (val_eq_chain_of_mem (h := ⟨c', hc'⟩) hf').symm

/-- `H(G) / Z` has as many vertices as `G / S` has essential vertices, when both contractions keep
the genus: their edges correspond (`DV19.image_sdiff_edgeSet_combinatorialType`). -/
theorem ncard_vertexSet_contract_combinatorialType [Finite V(G)] [Finite E(G)] [G.Loopless]
    [(G.contract S).Loopless] (hG : G.Connected) (hg : 2 ≤ G.genus)
    (hgS : (G.contract S).genus = G.genus) (hZ : ∀ c ∈ E(combinatorialType G), c ∈ Z ↔ c ⊆ S)
    (hgZ : ((combinatorialType G).contract Z).genus = (combinatorialType G).genus) :
    V((combinatorialType G).contract Z).ncard = (essentialVertices (G.contract S)).ncard := by
  have hS : G.CyclesLeave S := cyclesLeave_of_genus_contract_eq hgS
  have hE : E((combinatorialType G).contract Z).ncard =
      E(combinatorialType (G.contract S)).ncard := by
    rw [edgeSet_contract, ← image_sdiff_edgeSet_combinatorialType hG hg hS (by omega) hZ,
      (injOn_sdiff_edgeSet_combinatorialType hZ).ncard_image]
  have h1 := genus_combinatorialType hG (by omega : 1 ≤ G.genus)
  have h2 := genus_combinatorialType (G := G.contract S) hG.contract (by omega)
  simp only [genus_def, vertexSet_combinatorialType] at hgZ h1 h2 hgS
  omega

/-- DV19, §5.4. The ends of the chain `c \ S` of `G / S` are the vertices over the ends of the
chain `c` of `G`. An end of `c` is met by an edge of `c \ S` over it, or else `c ⊆ S`; and a vertex
of `G / S` met by `c \ S` but over no end of `c` would have only divalent vertices of `G̃` over it
(they would all be met by `c`), so it would be divalent. -/
theorem chainEnds_chain_contract [Finite V(G)] [Finite E(G)] [G.Loopless]
    [(G.contract S).Loopless] (hG : G.Connected) (hS : G.CyclesLeave S)
    (hgS : 2 ≤ (G.contract S).genus) {e f₀ : β} (hf₀ : f₀ ∈ chain G e) (hf₀S : f₀ ∉ S) {u v : α}
    (hends : chainEnds G (chain G e) = {u, v}) :
    chainEnds (G.contract S) (chain (G.contract S) f₀) = {Quot.mk _ u, Quot.mk _ v} := by
  classical
  have hcf : chain (G.contract S) f₀ = chain G e \ S := by
    rw [chain_contract hG hS hf₀.1 hf₀S, chain_eq_of_mem hf₀]
  have hf₀K' : f₀ ∈ E((G.contract S).deleteDangling) :=
    (mem_edgeSet_deleteDangling_contract_iff hG hS).mpr ⟨hf₀.1, hf₀S⟩
  have hcS : ¬ chain G e ⊆ S := fun h ↦ hf₀S (h hf₀)
  have hnd : ∀ k ∈ E(G.deleteDangling), ¬ G.IsDanglingEdge k := fun k hk ↦ by
    rw [edgeSet_deleteDangling] at hk
    exact hk.2
  have hcfin : (chain G e).Finite := (Set.toFinite E(G)).subset (chain_subset_edgeSet _)
  have hessG : (essentialVertices G).Finite :=
    (Set.toFinite V(G)).subset fun _ h ↦ vertexSet_deleteDangling_subset h.1
  have hessS : (essentialVertices (G.contract S)).Finite :=
    (Set.toFinite V(G.contract S)).subset fun _ h ↦ vertexSet_deleteDangling_subset h.1
  have hc'fin : (chain (G.contract S) f₀).Finite :=
    (Set.toFinite E(G.contract S)).subset (chain_subset_edgeSet _)
  have huE : u ∈ chainEnds G (chain G e) := by rw [hends]; simp
  have hvE : v ∈ chainEnds G (chain G e) := by rw [hends]; simp
  -- every end of `c` lies over an end of `c \ S`
  have hdir2 : ∀ w ∈ chainEnds G (chain G e),
      Quot.mk (G.ContractLink S) w ∈ chainEnds (G.contract S) (chain (G.contract S) f₀) := by
    intro w hw
    have hwess := mem_essentialVertices_of_mem_chainEnds hw
    by_contra hno
    have hno' : ∀ k ∈ chain G e, k ∉ S → ∀ y, G.Inc k y →
        Quot.mk (G.ContractLink S) y ≠ Quot.mk _ w := by
      intro k hk hkS y hy hyw
      refine hno (mem_chainEnds_of_inc hc'fin hessS (by rw [hcf]; exact ⟨hk, hkS⟩)
        (mk_mem_essentialVertices_contract hG hS hwess) ?_)
      exact (deleteDangling_contract_inc_iff hG hS).mpr ⟨hkS, hnd k hk.1, y, hy, hyw⟩
    set P : Set β := {k | k ∈ chain G e ∧
      ∃ y, G.Inc k y ∧ Quot.mk (G.ContractLink S) y = Quot.mk _ w} with hP
    have hPS : ∀ k ∈ P, k ∈ S := fun k hk ↦ by
      by_contra hkS
      obtain ⟨hkc, y, hy, hyw⟩ := hk
      exact hno' k hkc hkS y hy hyw
    have hclosed : ∀ k k', ChainStep G k k' → k ∈ P → k' ∈ P := by
      rintro k k' ⟨w₀, hw₀, hkw₀, hk'w₀⟩ hk
      have hkS := hPS k hk
      obtain ⟨hkc, y, hy, hyw⟩ := hk
      have hk'c : k' ∈ chain G e := by
        rw [← chain_eq_of_mem hkc]
        exact mem_chain_of_inc hw₀ hkw₀ hk'w₀
      exact ⟨hk'c, w₀, (deleteDangling_inc_iff.mp hk'w₀).1,
        (mk_eq_mk_of_inc_of_mem hkS (deleteDangling_inc_iff.mp hkw₀).1 hy).trans hyw⟩
    obtain ⟨k, hk, hkw⟩ := exists_inc_of_mem_chainEnds hw
    have hkP : k ∈ P := ⟨hk, w, (deleteDangling_inc_iff.mp hkw).1, rfl⟩
    have hsub := chain_subset_of_forall_chainStep hclosed hkP
    rw [chain_eq_of_mem hk] at hsub
    exact hcS fun k' hk' ↦ hPS k' (hsub hk')
  -- every end of `c \ S` lies over an end of `c`
  have hdir1 : ∀ Y ∈ chainEnds (G.contract S) (chain (G.contract S) f₀),
      Y = Quot.mk _ u ∨ Y = Quot.mk _ v := by
    intro Y hY
    have hYess := mem_essentialVertices_of_mem_chainEnds hY
    obtain ⟨f, hf, hfY⟩ := exists_inc_of_mem_chainEnds hY
    obtain ⟨a, rfl⟩ := Quot.exists_rep Y
    obtain ⟨-, hfd, w, hfw, hwa⟩ := (deleteDangling_contract_inc_iff hG hS).mp hfY
    rw [hcf] at hf
    have hfwK : G.deleteDangling.Inc f w := hfw.deleteDangling hfd
    have hwK : w ∈ V(G.deleteDangling) := hfwK.vertex_mem
    by_contra hne
    -- a vertex over `[w]` met by `c` is divalent
    have hdiv : ∀ y ∈ G.coreFiber S w, ∀ k ∈ chain G e, G.deleteDangling.Inc k y →
        G.deleteDangling.degree y = 2 := by
      intro y hy k hk hky
      by_contra h2
      have hyE := mem_chainEnds_of_inc hcfin hessG hk ⟨hy.1, h2⟩ hky
      rw [hends] at hyE
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hyE
      rcases hyE with h | h
      · exact hne (.inl (by rw [← hwa, ← hy.2, h]))
      · exact hne (.inr (by rw [← hwa, ← hy.2, h]))
    set Q : Set α := {y | G.deleteDangling.degree y = 2 ∧
      ∃ k ∈ chain G e, G.deleteDangling.Inc k y} with hQ
    have hwQ : w ∈ Q := ⟨hdiv w ⟨hwK, rfl⟩ f hf.1 hfwK, f, hf.1, hfwK⟩
    have hclosed : ∀ r y y', (G.deleteDangling.induce (G.coreFiber S w)).IsLink r y y' →
        y ∈ Q → y' ∈ Q := by
      rintro r y y' hr ⟨hy2, k, hk, hky⟩
      have hrc : r ∈ chain G e := by
        rw [← chain_eq_of_mem hk]
        exact mem_chain_of_inc hy2 hky hr.1.inc_left
      exact ⟨hdiv y' hr.2.2 r hrc hr.1.inc_right, r, hrc, hr.1.inc_right⟩
    have hall : ∀ y ∈ G.coreFiber S w, G.deleteDangling.degree y = 2 := fun y hy ↦
      ((reachable_induce_of_mk_eq_mk hG hwK hy.1 hy.2.symm).mem_of_forall_isLink hwQ hclosed).1
    have h2 := (degree_deleteDangling_contract_eq_two_iff hG hS hwK).mpr hall
    rw [hwa] at h2
    exact hYess.2 h2
  obtain ⟨P, Q, hPQ⟩ := chainEnds_eq_pair hG.contract hgS hf₀K'
  rw [hPQ] at hdir1 hdir2 ⊢
  have hP := hdir1 P (by simp)
  have hQ := hdir1 Q (by simp)
  have hu := hdir2 u huE
  have hv := hdir2 v hvE
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu hv
  exact Multiset.pair_eq_pair_of_mem hP hQ hu hv

/-- DV19, §5.4. The combinatorial type of `G / S`, for `S` a set of edges whose contraction keeps
the genus, is `H(G) / Z` with `Z` the chains inside `S`, by a certificate: an edge of the core
of `G / S` is labelled by its chain in `G`, and the vertex `[x]` of `H(G) / Z` goes to the vertex
`[x]` of `G / S`. That map is onto the essential vertices, and one-to-one since both sides have
the same number of vertices (`DV19.ncard_vertexSet_contract_combinatorialType`). -/
theorem isChainLabel_contract [Finite V(G)] [Finite E(G)] [G.Loopless]
    [(G.contract S).Loopless] (hG : G.Connected) (hg : 2 ≤ G.genus)
    (hgS : (G.contract S).genus = G.genus) (hZ : ∀ c ∈ E(combinatorialType G), c ∈ Z ↔ c ⊆ S)
    (hgZ : ((combinatorialType G).contract Z).genus = (combinatorialType G).genus) :
    IsChainLabel (G.contract S) ((combinatorialType G).contract Z) (contractTypeVertex G S Z)
      (chain G) := by
  classical
  have hS : G.CyclesLeave S := cyclesLeave_of_genus_contract_eq hgS
  have hZ' : ∀ c ∈ E(combinatorialType G), c ∈ Z → c ⊆ S := fun c hc ↦ (hZ c hc).mp
  have hgS' : 2 ≤ (G.contract S).genus := by omega
  have hσ := contractTypeVertex_mk hZ'
  have hmaps : Set.MapsTo (contractTypeVertex G S Z) V((combinatorialType G).contract Z)
      (essentialVertices (G.contract S)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ]
    exact mk_mem_essentialVertices_contract hG hS hx
  have hsurj : Set.SurjOn (contractTypeVertex G S Z) V((combinatorialType G).contract Z)
      (essentialVertices (G.contract S)) := by
    intro Y hY
    obtain ⟨x, hx, rfl⟩ := exists_mem_essentialVertices_of_mem_contract hG hS hY
    exact ⟨Quot.mk _ x, ⟨x, hx, rfl⟩, hσ x⟩
  have hbij : Set.BijOn (contractTypeVertex G S Z) V((combinatorialType G).contract Z)
      (essentialVertices (G.contract S)) := by
    refine ⟨hmaps, Set.injOn_of_ncard_image_eq ?_ (Set.toFinite _), hsurj⟩
    rw [hsurj.image_eq_of_mapsTo hmaps,
      ncard_vertexSet_contract_combinatorialType hG hg hgS hZ hgZ]
  have hiff : ∀ a ∈ essentialVertices G, ∀ b ∈ essentialVertices G,
      Quot.mk (G.ContractLink S) a = Quot.mk _ b ↔
        Quot.mk ((combinatorialType G).ContractLink Z) a = Quot.mk _ b := fun a ha b hb ↦
    ⟨fun h ↦ hbij.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (by rw [hσ, hσ, h]),
      mk_eq_mk_of_mk_eq_mk_contract hZ'⟩
  refine ⟨fun f hf ↦ ?_, fun f g hfg ↦ ?_, fun f hf g hg' h ↦ ?_, hbij, ?_⟩
  · obtain ⟨hfK, hfS⟩ := (mem_edgeSet_deleteDangling_contract_iff hG hS).mp hf
    have hc := chain_mem_edgeSet_combinatorialType hG hg hfK
    exact ⟨hc, fun hcZ ↦ hfS ((hZ _ hc).mp hcZ (mem_chain_self hfK))⟩
  · have hfg' := hfg
    obtain ⟨X, -, -, hgX⟩ := hfg'
    have hgK := ((mem_edgeSet_deleteDangling_contract_iff hG hS).mp hgX.edge_mem).1
    exact (chain_eq_of_mem ⟨hgK, eqvGen_chainStep_of_chainStep_contract hG hS hfg⟩).symm
  · obtain ⟨hfK, hfS⟩ := (mem_edgeSet_deleteDangling_contract_iff hG hS).mp hf
    obtain ⟨hgK, hgS₀⟩ := (mem_edgeSet_deleteDangling_contract_iff hG hS).mp hg'
    have hgc : g ∈ chain (G.contract S) f := by
      rw [chain_contract hG hS hfK hfS, h]
      exact ⟨mem_chain_self hgK, hgS₀⟩
    exact hgc.2
  · intro c hc X hX
    obtain ⟨hcH, hcZ⟩ := hc
    replace hcH : c ∈ E(combinatorialType G) := hcH
    obtain ⟨x, hx, rfl⟩ := hX
    obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet hcH
    have huv' := huv
    obtain ⟨⟨e, -, rfl⟩, hu, hv, hends⟩ := combinatorialType_isLink.mp huv'
    obtain ⟨f₀, hf₀, hf₀S⟩ := Set.not_subset.mp fun h ↦ hcZ ((hZ _ hcH).mpr h)
    have hcls : {f | f ∈ E((G.contract S).deleteDangling) ∧ chain G f = chain G e} =
        chain (G.contract S) f₀ := by
      rw [setOf_chain_eq_sdiff hG hS hcH, chain_contract hG hS hf₀.1 hf₀S, chain_eq_of_mem hf₀]
    have hfin : (chain (G.contract S) f₀).Finite :=
      (Set.toFinite E(G.contract S)).subset (chain_subset_edgeSet _)
    have hess : (essentialVertices (G.contract S)).Finite :=
      (Set.toFinite V(G.contract S)).subset fun _ h ↦ vertexSet_deleteDangling_subset h.1
    have hK : ((combinatorialType G).contract Z).IsLink (chain G e) (Quot.mk _ u)
        (Quot.mk _ v) := contract_isLink.mpr ⟨⟨u, v, huv, rfl, rfl⟩, hcZ⟩
    rw [hcls, hσ, finsum_mem_eq_finite_toFinset_sum _ hfin,
      ← count_chainEnds hfin hess (mk_mem_essentialVertices_contract hG hS hx),
      chainEnds_chain_contract hG hS hgS' hf₀ hf₀S hends, hK.incMult_eq_count]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    rw [hiff x hx u hu, hiff x hx v hv]

/-- DV19, §5.4. The metric graph `(H(G) / Z, ℓ_H)`, for `Z` the chains inside `S` and `ℓ` zero on
`S`, is the combinatorial type of `G / S` with its chain lengths. -/
theorem isLengthIso_contract_combinatorialType [Finite V(G)] [Finite E(G)] [G.Loopless]
    [(G.contract S).Loopless] (hG : G.Connected) (hg : 2 ≤ G.genus)
    (hgS : (G.contract S).genus = G.genus) (hZ : ∀ c ∈ E(combinatorialType G), c ∈ Z ↔ c ⊆ S)
    (hgZ : ((combinatorialType G).contract Z).genus = (combinatorialType G).genus) (ℓ : β → ℝ)
    (hℓ : ∀ f ∈ S, ℓ f = 0) :
    IsLengthIso ((combinatorialType G).contract Z) (chainLength ℓ)
      (combinatorialType (G.contract S)) (chainLength ℓ) := by
  have hS : G.CyclesLeave S := cyclesLeave_of_genus_contract_eq hgS
  refine (isChainLabel_contract hG hg hgS hZ hgZ).isLengthIso fun k hk ↦ ?_
  rw [setOf_chain_eq_sdiff hG hS hk.1, chainLength]
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext f
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Function.mem_support]
  constructor
  · rintro ⟨⟨hf, -⟩, h⟩
    exact ⟨hf, h⟩
  · rintro ⟨hf, h⟩
    exact ⟨⟨hf, fun hfS ↦ h (hℓ f hfS)⟩, h⟩

/-! ### Cycles inside `F` and inside the chains of `F`

Contracting a set `F` of edges keeps the genus of `G` exactly when contracting the chains inside
`F` keeps the genus of `H(G)` (`DV19.genus_contract_eq_of_genus_contract_combinatorialType`,
`DV19.genus_contract_combinatorialType_eq`): a cycle of either graph inside the contracted edges
gives one of the other, by `Graph.exists_isCycle_of_forall_inc`. -/

section Cycles

variable {F : Set β} [Finite V(G)] [Finite E(G)] [G.Loopless]

omit [Finite E(G)] [G.Loopless] in
/-- The edges of a cycle of a finite connected graph are edges of its core: a dangling edge is a
bridge. -/
theorem mem_edgeSet_deleteDangling_of_isCycle (hG : G.Connected) {u : α} {C : G.Walk u u}
    (hC : C.IsCycle) {f : β} (hf : f ∈ C.edges) : f ∈ E(G.deleteDangling) := by
  rw [edgeSet_deleteDangling]
  exact ⟨C.edges_subset_edgeSet hf, fun hd ↦ (hd.isBridge hG).notMem_edges_of_isCycle hC hf⟩

omit [G.Loopless] in
/-- A chain `c` meets an essential vertex `z` in `H(G)` exactly when `z` is one of its ends. -/
theorem inc_combinatorialType_chain_iff (hG : G.Connected) (hg : 2 ≤ G.genus) {e : β}
    (he : e ∈ E(G.deleteDangling)) {z : α} :
    (combinatorialType G).Inc (chain G e) z ↔ z ∈ chainEnds G (chain G e) := by
  constructor
  · rintro ⟨v, hv⟩
    rw [(combinatorialType_isLink.mp hv).2.2.2]
    simp
  · intro hz
    obtain ⟨a, b, hab⟩ := combinatorialType_isLink_chain hG hg he
    rw [(combinatorialType_isLink.mp hab).2.2.2] at hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [hab.inc_left, hab.inc_right]

/-- Two different edges of a chain at a vertex `z` make `z` an end of the chain twice. -/
theorem two_le_count_chainEnds [DecidableEq α] {e f f' : β} {z : α}
    (hz : z ∈ essentialVertices G) (hf : f ∈ chain G e) (hf' : f' ∈ chain G e) (hff' : f ≠ f')
    (hfz : G.deleteDangling.Inc f z) (hf'z : G.deleteDangling.Inc f' z) :
    2 ≤ (chainEnds G (chain G e)).count z := by
  classical
  have hfin : (chain G e).Finite := (Set.toFinite E(G)).subset (chain_subset_edgeSet _)
  have hess : (essentialVertices G).Finite :=
    (Set.toFinite V(G)).subset fun _ h ↦ vertexSet_deleteDangling_subset h.1
  rw [count_chainEnds hfin hess hz]
  have hsub : ({f, f'} : Finset β) ⊆ hfin.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa
  calc 2 = ∑ x ∈ ({f, f'} : Finset β), 1 := by simp [Finset.card_pair hff']
    _ ≤ ∑ x ∈ ({f, f'} : Finset β), G.deleteDangling.incMult x z := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.one_le_iff_ne_zero.mpr (by simp [incMult, hfz])
        · exact Nat.one_le_iff_ne_zero.mpr (by simp [incMult, hf'z])
    _ ≤ ∑ x ∈ hfin.toFinset, G.deleteDangling.incMult x z :=
        Finset.sum_le_sum_of_subset hsub

/-- A walk with an edge has an edge. -/
private theorem exists_mem_edges_of_isCycle {γ δ : Type*} {K : Graph γ δ} {u : γ} {C : K.Walk u u}
    (hC : C.IsCycle) : ∃ f, f ∈ C.edges := by
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons e h q => exact ⟨e, by simp⟩

/-- An edge with a positive multiplicity at `x` meets `x`. -/
private theorem inc_of_incMult_ne_zero {γ δ : Type*} {K : Graph γ δ} {e : δ} {x : γ}
    (h : K.incMult e x ≠ 0) : K.Inc e x := by
  unfold incMult at h
  split_ifs at h with h₁ h₂
  exacts [h₁.inc, h₂, absurd rfl h]

/-- DV19, §5.4 (Remark 80). Let `Z` be the chains of `G` inside `F`. If contracting `Z` keeps the
genus of `H(G)`, contracting `F` keeps the genus of `G`. A cycle of `G` inside `F` lies in `G̃` and
runs through each divalent vertex it meets along both of its edges, so the chains it meets lie
inside it, hence in `Z`; in `H(G)` no end of one of them is met by it alone, so they contain a
cycle of `H(G)` (`Graph.exists_isCycle_of_forall_inc`), which lies in `Z`. -/
theorem genus_contract_eq_of_genus_contract_combinatorialType (hG : G.Connected)
    (hg : 2 ≤ G.genus) (hZ : ∀ c ∈ E(combinatorialType G), c ∈ Z ↔ c ⊆ F)
    (hgZ : ((combinatorialType G).contract Z).genus = (combinatorialType G).genus) :
    (G.contract F).genus = G.genus := by
  classical
  refine CyclesLeave.genus_contract_eq fun u C hC ↦ ?_
  by_contra! hall
  have hZl := cyclesLeave_of_genus_contract_eq hgZ
  have hDL : G.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  have hnd : ∀ k ∈ E(G.deleteDangling), ¬ G.IsDanglingEdge k := fun k hk ↦ by
    rw [edgeSet_deleteDangling] at hk
    exact hk.2
  have hfin : ∀ e : β, (chain G e).Finite := fun e ↦
    (Set.toFinite E(G)).subset (chain_subset_edgeSet _)
  have hess : (essentialVertices G).Finite :=
    (Set.toFinite V(G)).subset fun _ h ↦ vertexSet_deleteDangling_subset h.1
  have hK : ∀ f ∈ C.edges, f ∈ E(G.deleteDangling) := fun f hf ↦
    mem_edgeSet_deleteDangling_of_isCycle hG hC hf
  -- the edges of `C` are closed under chain steps
  have hstep : ∀ k k', ChainStep G k k' → k ∈ {f | f ∈ C.edges} → k' ∈ {f | f ∈ C.edges} := by
    rintro k k' ⟨w, hw, ⟨z, hkwz⟩, hk'w⟩ hk
    by_cases hkk : k' = k
    · rw [hkk]
      exact hk
    obtain ⟨f, hf, hfk, hfw⟩ :=
      hC.exists_mem_edges_inc_ne hk (deleteDangling_le.isLink_mono hkwz) hkwz.ne
    have hfw' : G.deleteDangling.Inc f w := hfw.deleteDangling (hnd f (hK f hf))
    rcases exists_of_degree_eq_two hw with ⟨a, ha, -⟩ | ⟨a, b, -, -, hinc⟩
    · exact absurd ha (G.deleteDangling.not_isLoopAt a w)
    · have h1 := (hinc k).mp ⟨z, hkwz⟩
      have h2 := (hinc k').mp hk'w
      have h3 := (hinc f).mp hfw'
      have hk'f : k' = f := by
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
          simp_all
      rw [hk'f]
      exact hf
  have hsub : ∀ f ∈ C.edges, chain G f ⊆ {f | f ∈ C.edges} := fun f hf ↦
    chain_subset_of_forall_chainStep hstep hf
  set Cc : Set (Set β) := {c | ∃ f ∈ C.edges, c = chain G f} with hCc
  have hCcZ : ∀ c ∈ Cc, c ∈ Z := by
    rintro _ ⟨f, hf, rfl⟩
    exact (hZ _ (chain_mem_edgeSet_combinatorialType hG hg (hK f hf))).mpr
      fun x hx ↦ hall x (hsub f hf hx)
  obtain ⟨v, D, hD, hDC⟩ := exists_isCycle_of_forall_inc (G := combinatorialType G) (F := Cc)
    (by
      obtain ⟨f₀, hf₀⟩ := exists_mem_edges_of_isCycle hC
      exact ⟨chain G f₀, chain_mem_edgeSet_combinatorialType hG hg (hK f₀ hf₀), f₀, hf₀, rfl⟩)
    (by
      rintro _ ⟨f, hf, rfl⟩ z hz
      have hfK := hK f hf
      rw [inc_combinatorialType_chain_iff hG hg hfK] at hz
      have hzess := mem_essentialVertices_of_mem_chainEnds hz
      obtain ⟨a, b, hab⟩ := chainEnds_eq_pair hG hg hfK
      by_cases hloop : chainEnds G (chain G f) = {z, z}
      · exact .inl (combinatorialType_isLink.mpr ⟨⟨f, hfK, rfl⟩, hzess, hzess, hloop⟩)
      refine .inr ?_
      obtain ⟨e, he, y, hezy⟩ := exists_inc_of_mem_chainEnds hz
      obtain ⟨e', he', he'e, he'z⟩ := hC.exists_mem_edges_inc_ne (hsub f hf he)
        (deleteDangling_le.isLink_mono hezy) hezy.ne
      have he'K := hK e' he'
      have he'zK : G.deleteDangling.Inc e' z := he'z.deleteDangling (hnd e' he'K)
      refine ⟨chain G e', ⟨e', he', rfl⟩, fun hc ↦ hloop ?_,
        (inc_combinatorialType_chain_iff hG hg he'K).mpr
          (mem_chainEnds_of_inc (hfin e') hess (mem_chain_self he'K) hzess he'zK)⟩
      have he'c : e' ∈ chain G f := hc ▸ mem_chain_self he'K
      have h2 := two_le_count_chainEnds hzess he he'c (Ne.symm he'e) ⟨y, hezy⟩ he'zK
      rw [hab] at h2 ⊢
      by_cases ha : a = z <;> by_cases hb : b = z
      · rw [ha, hb]
      · subst ha
        simp [Ne.symm hb] at h2
      · subst hb
        simp [Ne.symm ha] at h2
      · simp [Ne.symm ha, Ne.symm hb] at h2)
  obtain ⟨c, hc, hcZ⟩ := hZl D hD
  exact hcZ (hCcZ c (hDC c hc))

/-- DV19, §5.4 (Remark 80). Let `Z` be the chains of `G` inside `F`. If contracting `F` keeps the
genus of `G`, contracting `Z` keeps the genus of `H(G)`. The edges of the chains on a cycle of
`H(G)` inside `Z` lie in `F`, and none of them is the only one of them at one of its ends: at a
divalent vertex the other edge is in the same chain, and at an end the cycle goes on along a
second chain or comes back along the same one. So they contain a cycle of `G` inside `F`
(`Graph.exists_isCycle_of_forall_inc`). -/
theorem genus_contract_combinatorialType_eq (hG : G.Connected) (hg : 2 ≤ G.genus)
    (hZ : ∀ c ∈ E(combinatorialType G), c ∈ Z ↔ c ⊆ F) (hgF : (G.contract F).genus = G.genus) :
    ((combinatorialType G).contract Z).genus = (combinatorialType G).genus := by
  classical
  have hF := cyclesLeave_of_genus_contract_eq hgF
  refine CyclesLeave.genus_contract_eq fun u C hC ↦ ?_
  by_contra! hall
  have hDL : G.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  have hnd : ∀ k ∈ E(G.deleteDangling), ¬ G.IsDanglingEdge k := fun k hk ↦ by
    rw [edgeSet_deleteDangling] at hk
    exact hk.2
  have hfin : ∀ c : Set β, c ∈ E(combinatorialType G) → c.Finite := fun c hc ↦ by
    obtain ⟨e, -, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
    exact (Set.toFinite E(G)).subset (chain_subset_edgeSet _)
  have hess : (essentialVertices G).Finite :=
    (Set.toFinite V(G)).subset fun _ h ↦ vertexSet_deleteDangling_subset h.1
  have hcH : ∀ c ∈ C.edges, c ∈ E(combinatorialType G) := fun c hc ↦ C.edges_subset_edgeSet hc
  set E' : Set β := {e | ∃ c ∈ C.edges, e ∈ c} with hE'
  obtain ⟨v, D, hD, hDE⟩ := exists_isCycle_of_forall_inc (G := G) (F := E')
    (by
      obtain ⟨c₀, hc₀⟩ := exists_mem_edges_of_isCycle hC
      obtain ⟨e₀, he₀, hce₀⟩ := exists_eq_chain_of_mem_edgeSet (hcH c₀ hc₀)
      have he₀c : e₀ ∈ c₀ := hce₀ ▸ mem_chain_self he₀
      exact ⟨e₀, edgeSet_deleteDangling_subset he₀, c₀, hc₀, he₀c⟩)
    (by
      rintro e ⟨c, hc, hec⟩ w hew
      refine .inr ?_
      have hcE := hcH c hc
      have hcv : c = chain G e := val_eq_chain_of_mem (h := ⟨c, hcE⟩) hec
      have heK : e ∈ E(G.deleteDangling) := mem_edgeSet_deleteDangling_of_mem (h := ⟨c, hcE⟩) hec
      have hewK : G.deleteDangling.Inc e w := hew.deleteDangling (hnd e heK)
      by_cases hw2 : G.deleteDangling.degree w = 2
      · rcases exists_of_degree_eq_two hw2 with ⟨a, ha, -⟩ | ⟨a, b, hab, -, hinc⟩
        · exact absurd ha (G.deleteDangling.not_isLoopAt a w)
        obtain ⟨e', he'ab, he'e⟩ : ∃ e', (e' = a ∨ e' = b) ∧ e' ≠ e := by
          rcases (hinc e).mp hewK with rfl | rfl
          exacts [⟨b, .inr rfl, hab.symm⟩, ⟨a, .inl rfl, hab⟩]
        have he'w : G.deleteDangling.Inc e' w := (hinc e').mpr he'ab
        refine ⟨e', ⟨c, hc, ?_⟩, he'e, (deleteDangling_inc_iff.mp he'w).1⟩
        rw [hcv]
        exact mem_chain_of_inc hw2 hewK he'w
      have hwess : w ∈ essentialVertices G := ⟨hewK.vertex_mem, hw2⟩
      obtain ⟨x, hcwx⟩ : (combinatorialType G).Inc c w := by
        rw [hcv, inc_combinatorialType_chain_iff hG hg heK]
        exact mem_chainEnds_of_inc (hfin _ (hcv ▸ hcE)) hess (mem_chain_self heK) hwess hewK
      by_cases hwx : w = x
      · -- `c` is a loop at `w` in `H(G)`: a second edge of `c` meets `w`
        subst hwx
        have hcount : (chainEnds G c).count w = 2 := by
          rw [(combinatorialType_isLink.mp hcwx).2.2.2]
          simp
        rw [count_chainEnds (hfin c hcE) hess hwess] at hcount
        obtain ⟨e', he'c, he'e, he'w⟩ : ∃ e' ∈ (hfin c hcE).toFinset, e' ≠ e ∧
            G.deleteDangling.incMult e' w ≠ 0 := by
          by_contra! hno
          rw [Finset.sum_eq_single_of_mem e ((hfin c hcE).mem_toFinset.mpr hec)
            fun b hb hbe ↦ hno b hb hbe] at hcount
          simp [incMult, hewK] at hcount
        exact ⟨e', ⟨c, hc, (hfin c hcE).mem_toFinset.mp he'c⟩, he'e,
          (deleteDangling_inc_iff.mp (inc_of_incMult_ne_zero he'w)).1⟩
      · obtain ⟨c', hc', hc'c, hc'w⟩ := hC.exists_mem_edges_inc_ne hc hcwx hwx
        obtain ⟨e'', he''K, hc'v⟩ := exists_eq_chain_of_mem_edgeSet (hcH c' hc')
        rw [hc'v, inc_combinatorialType_chain_iff hG hg he''K] at hc'w
        obtain ⟨e', he'c', he'w⟩ := exists_inc_of_mem_chainEnds hc'w
        refine ⟨e', ⟨c', hc', hc'v ▸ he'c'⟩, fun h ↦ hc'c ?_, (deleteDangling_inc_iff.mp he'w).1⟩
        rw [hc'v, hcv, ← h, chain_eq_of_mem he'c'])
  obtain ⟨f, hf, hfF⟩ := hF D hD
  obtain ⟨c, hc, hfc⟩ := hDE f hf
  exact hfF ((hZ c (hcH c hc)).mp (hall c hc) hfc)

end Cycles

end DV19
