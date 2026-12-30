/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.CoreChains
public import DV19.Background.ChainCert
public import DV19.ForMathlib.Graph.AddLollipop
public import DV19.ForMathlib.Graph.IsoDegree

/-!
# The combinatorial type after the lollipop is cut off

DV19, §5.4, the lollipop trick in the proof of Theorem 2 for odd genus. Let `G` have combinatorial
type `H = H₀ + lollipop` (`Graph.addLollipop`: an edge `c` of `H₀` split at `p`, a bridge from
`p` to `q` and a loop at `q`), through a certificate `(σ, lab)` (Background/ChainCert). Deleting
the leaf path of Lemma 79 and everything above it leaves a subgraph `C` whose core is the
subgraph of `G̃` without the edges labelled by the bridge and the loop (Background/CoreChains).
Then `C` has the certificate of `H₀` (`DV19.IsChainLabel.restrict_lollipop`): `p` has become
divalent, and the two halves of `c` form one chain again.

The counts at the vertices `σ v` come from the multiplicities of the certificate
(`DV19.IsChainLabel.sum_incMult_filter`): without the bridge and the loop, an old vertex keeps
valency 3, `p` has valency 2 and `q` none (`DV19.IsChainLabel.degree_restLabels_inl`, `_p`, `_q`).

## Main statements

* `DV19.IsChainLabel.sum_incMult_filter`, `DV19.IsChainLabel.degree_edgeInduce_restLabels`.
* `DV19.IsChainLabel.restrict_lollipop`.
-/

@[expose] public section

open Graph


namespace DV19

variable {αG βG α β : Type*} {G : Graph αG βG} {H₀ : Graph α β} {c : β} {a₁ a₂ : α}

section Cert

variable [G.Loopless] [Finite V(G)] [Finite E(G)] {σ : α ⊕ Bool → αG}
  {lab : βG → β ⊕ Option Bool} (hcert : IsChainLabel G (H₀.addLollipop c a₁ a₂) σ lab)

include hcert

omit [G.Loopless] [Finite V(G)] in
/-- An edge of `G̃` with label `h` meets `σ v` only if `h` meets `v`. -/
theorem IsChainLabel.not_inc_of_incMult_eq_zero {h : β ⊕ Option Bool}
    (hh : h ∈ E(H₀.addLollipop c a₁ a₂)) {v : α ⊕ Bool} (hv : v ∈ V(H₀.addLollipop c a₁ a₂))
    (h0 : (H₀.addLollipop c a₁ a₂).incMult h v = 0) {x : βG} (hx : x ∈ E(G.deleteDangling))
    (hlab : lab x = h) : ¬ G.deleteDangling.Inc x (σ v) := by
  intro hinc
  have hm := hcert.mult h hh v hv
  rw [h0] at hm
  have hfin : {f | f ∈ E(G.deleteDangling) ∧ lab f = h}.Finite :=
    (Set.toFinite E(G)).subset fun f hf ↦ edgeSet_deleteDangling_subset hf.1
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_eq_zero_iff] at hm
  have := hm x (hfin.mem_toFinset.mpr ⟨hx, hlab⟩)
  have := G.deleteDangling.one_le_incMult hinc
  omega

omit [G.Loopless] [Finite V(G)] in
open scoped Classical in
/-- The multiplicities at `σ v` of the edges of `G̃` with labels in `S` add up to those of the
edges of `S` at `v`. -/
theorem IsChainLabel.sum_incMult_filter [Finite E(H₀)] (S : Set (β ⊕ Option Bool))
    {v : α ⊕ Bool} (hv : v ∈ V(H₀.addLollipop c a₁ a₂)) :
    ∑ x ∈ (Set.toFinite E(G.deleteDangling)).toFinset with lab x ∈ S,
        G.deleteDangling.incMult x (σ v) =
      ∑ h ∈ (Set.toFinite E(H₀.addLollipop c a₁ a₂)).toFinset with h ∈ S,
        (H₀.addLollipop c a₁ a₂).incMult h v := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := lab)
    (t := (Set.toFinite E(H₀.addLollipop c a₁ a₂)).toFinset.filter (· ∈ S)) (fun x hx ↦ by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hx ⊢
      exact ⟨hcert.mem x hx.1, hx.2⟩)]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hh
  have hfin : {f | f ∈ E(G.deleteDangling) ∧ lab f = h}.Finite :=
    (Set.toFinite E(G)).subset fun f hf ↦ edgeSet_deleteDangling_subset hf.1
  rw [← hcert.mult h hh.1 v hv, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, -, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨hx, hh.2, rfl⟩

omit hcert in
/-- The labels other than the bridge and the loop of the lollipop. -/
def restLabels : Set (β ⊕ Option Bool) := {h | h ≠ .inr (some false) ∧ h ≠ .inr (some true)}

omit [G.Loopless] [Finite V(G)] in
open scoped Classical in
/-- At `σ v`, the subgraph of `G̃` without the edges labelled by the bridge and the loop has the
valency of `v` less the multiplicities of the bridge and the loop. -/
theorem IsChainLabel.degree_edgeInduce_restLabels [Finite E(H₀)] (hc : H₀.IsLink c a₁ a₂)
    {v : α ⊕ Bool} (hv : v ∈ V(H₀.addLollipop c a₁ a₂)) :
    (G.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).degree (σ v) +
        (H₀.addLollipop c a₁ a₂).incMult (.inr (some false)) v +
        (H₀.addLollipop c a₁ a₂).incMult (.inr (some true)) v =
      (H₀.addLollipop c a₁ a₂).degree v := by
  have : Finite E(G.deleteDangling) := Finite.Set.subset E(G) edgeSet_deleteDangling_subset
  have hEK : (Set.toFinite E(G.deleteDangling.edgeInduce (lab ⁻¹' restLabels))).toFinset =
      (Set.toFinite E(G.deleteDangling)).toFinset.filter (fun x ↦ lab x ∈ restLabels) := by
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, edgeSet_edgeInduce, Set.mem_inter_iff,
      Set.mem_preimage]
    exact and_comm
  have hnot : (Set.toFinite E(H₀.addLollipop c a₁ a₂)).toFinset.filter
      (fun h ↦ ¬ h ∈ restLabels) = {.inr (some false), .inr (some true)} := by
    ext h
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton, restLabels, Set.mem_ofPred_eq, not_and_or, not_not]
    constructor
    · rintro ⟨-, h | h⟩
      exacts [Or.inl h, Or.inr h]
    · rintro (rfl | rfl)
      · exact ⟨(addLollipop_isLink_bridge hc).edge_mem, Or.inl rfl⟩
      · exact ⟨(addLollipop_isLink_loop hc).edge_mem, Or.inr rfl⟩
  have hsum : ∑ x ∈ (Set.toFinite E(G.deleteDangling)).toFinset with lab x ∈ restLabels,
      (G.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).incMult x (σ v) =
      ∑ x ∈ (Set.toFinite E(G.deleteDangling)).toFinset with lab x ∈ restLabels,
        G.deleteDangling.incMult x (σ v) :=
    Finset.sum_congr rfl fun x hx ↦ incMult_edgeInduce_of_mem
      (show x ∈ lab ⁻¹' restLabels from (Finset.mem_filter.mp hx).2) _
  rw [degree_eq_sum_toFinset_incMult, hEK, hsum,
    hcert.sum_incMult_filter restLabels hv, degree_eq_sum_toFinset_incMult (H₀.addLollipop c a₁ a₂)]
  conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not _ (fun h ↦ h ∈ restLabels), hnot,
    Finset.sum_pair (by simp)]
  omega

variable [Finite E(H₀)] (hc : H₀.IsLink c a₁ a₂)
  (h3 : ∀ x ∈ V(H₀), H₀.degree x = 3)

omit [G.Loopless] [Finite V(G)] in
include hc h3 in
/-- An old vertex keeps valency 3 in the subgraph without the bridge and the loop. -/
theorem IsChainLabel.degree_restLabels_inl {a : α} (ha : a ∈ V(H₀)) :
    (G.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).degree (σ (.inl a)) = 3 := by
  classical
  have h := hcert.degree_edgeInduce_restLabels hc (v := .inl a) (Or.inr ⟨a, ha, rfl⟩)
  rw [incMult_addLollipop_bridge hc, incMult_addLollipop_loop hc, degree_addLollipop_inl hc,
    h3 a ha] at h
  simpa using h

omit [G.Loopless] [Finite V(G)] in
include hc in
/-- The split vertex `p` has valency 2 there: the bridge is gone. -/
theorem IsChainLabel.degree_restLabels_p :
    (G.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).degree (σ (.inr false)) = 2 := by
  classical
  have h := hcert.degree_edgeInduce_restLabels hc (v := .inr false) (Or.inl (Or.inl rfl))
  rw [incMult_addLollipop_bridge hc, incMult_addLollipop_loop hc, degree_addLollipop_p hc] at h
  simp at h
  omega

omit [G.Loopless] [Finite V(G)] in
include hc in
/-- The vertex `q` of the loop has valency 0 there. -/
theorem IsChainLabel.degree_restLabels_q :
    (G.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).degree (σ (.inr true)) = 0 := by
  classical
  have h := hcert.degree_edgeInduce_restLabels hc (v := .inr true) (Or.inl (Or.inr rfl))
  rw [incMult_addLollipop_bridge hc, incMult_addLollipop_loop hc, degree_addLollipop_q hc] at h
  simp at h
  omega

omit [Finite V(G)] [Finite E(G)] [Finite E(H₀)] in
/-- At a divalent vertex of `G̃` met by an edge without the bridge or loop label, the subgraph
without them is still divalent: the other edge at the vertex has the same label. -/
theorem IsChainLabel.degree_restLabels_of_degree_eq_two {w : αG}
    (hw : G.deleteDangling.degree w = 2) {y : βG} (hy : lab y ∈ restLabels)
    (hyw : G.deleteDangling.Inc y w) :
    (G.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).degree w = 2 := by
  have hinc : (G.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).incidenceSet w =
      G.deleteDangling.incidenceSet w := by
    ext z
    simp only [mem_incidenceSet]
    refine ⟨fun ⟨u, h⟩ ↦ ⟨u, (edgeInduce_isLink.mp h).2⟩, fun hz ↦ ?_⟩
    have hlab : lab y = lab z := hcert.step y z ⟨w, hw, hyw, hz⟩
    obtain ⟨u, hu⟩ := hz
    exact ⟨u, edgeInduce_isLink.mpr ⟨show lab z ∈ restLabels from hlab ▸ hy, hu⟩⟩
  rw [degree_eq_incidenceCount, incidenceCount_def, hinc, ← incidenceCount_def,
    ← degree_eq_incidenceCount, hw]

omit [Finite V(G)] [Finite E(G)] [Finite E(H₀)] in
/-- Chain steps of `G` between edges without the bridge or loop label are chain steps in the
subgraph without them, and labels are kept. -/
theorem IsChainLabel.eqvGen_chainStep_restLabels {x z : βG}
    (h : Relation.EqvGen (ChainStep G) x z) :
    (lab x ∈ restLabels ↔ lab z ∈ restLabels) ∧ (lab x ∈ restLabels →
      Relation.EqvGen (fun a b ↦ ∃ w,
        (G.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).degree w = 2 ∧
        (G.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).Inc a w ∧
        (G.deleteDangling.edgeInduce (lab ⁻¹' restLabels)).Inc b w) x z) := by
  induction h with
  | rel a b hab =>
    have hlab := hcert.step a b hab
    refine ⟨by rw [hlab], fun ha ↦ Relation.EqvGen.rel _ _ ?_⟩
    obtain ⟨w, hw, ⟨u, hu⟩, ⟨u', hu'⟩⟩ := hab
    exact ⟨w, hcert.degree_restLabels_of_degree_eq_two hw ha ⟨u, hu⟩,
      ⟨u, edgeInduce_isLink.mpr ⟨ha, hu⟩⟩,
      ⟨u', edgeInduce_isLink.mpr ⟨show lab b ∈ restLabels from hlab ▸ ha, hu'⟩⟩⟩
  | refl => exact ⟨Iff.rfl, fun _ ↦ Relation.EqvGen.refl _⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun hb ↦ (ih.2 (ih.1.mpr hb)).symm⟩
  | trans a b d _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun ha ↦ (ih₁.2 ha).trans _ _ _ (ih₂.2 (ih₁.1.mp ha))⟩

omit [Finite V(G)] in
include hc h3 in
/-- DV19, §5.4, the lollipop trick: a subgraph `C` of `G` whose core is the subgraph of `G̃`
without the edges labelled by the bridge and the loop has the certificate of `H₀`: an old vertex
`a` goes to `σ a`, an edge of `G̃` labelled by an old edge `e` gets `e`, and one labelled by the
second half of `c` gets `c` (the split vertex `p` is divalent once the bridge is gone). -/
theorem IsChainLabel.restrict_lollipop {C : Graph αG βG}
    (hCK : C.deleteDangling = G.deleteDangling.edgeInduce (lab ⁻¹' restLabels)) :
    IsChainLabel C H₀ (fun a ↦ σ (.inl a)) (fun x ↦ Sum.elim id (fun _ ↦ c) (lab x)) := by
  classical
  have : Finite E(G.deleteDangling) := Finite.Set.subset E(G) edgeSet_deleteDangling_subset
  set K := G.deleteDangling.edgeInduce (lab ⁻¹' restLabels) with hK
  set H := H₀.addLollipop c a₁ a₂ with hH
  have hcs : ChainStep C = fun x z ↦ ∃ w, K.degree w = 2 ∧ K.Inc x w ∧ K.Inc z w := by
    ext x z
    unfold ChainStep
    rw [hCK]
  have hEK : ∀ x, x ∈ E(K) ↔ x ∈ E(G.deleteDangling) ∧ lab x ∈ restLabels := fun x ↦ by
    rw [hK, edgeSet_edgeInduce]
    exact and_comm
  have hincK : ∀ x w, K.Inc x w ↔ lab x ∈ restLabels ∧ G.deleteDangling.Inc x w := fun x w ↦
    ⟨fun ⟨u, h⟩ ↦ ⟨(edgeInduce_isLink.mp h).1, u, (edgeInduce_isLink.mp h).2⟩,
      fun ⟨h1, u, h⟩ ↦ ⟨u, edgeInduce_isLink.mpr ⟨h1, h⟩⟩⟩
  have hEH : ∀ x ∈ E(G.deleteDangling), (∃ e ∈ E(H₀), lab x = .inl e) ∨ ∃ o, lab x = .inr o :=
    fun x hx ↦ by
      have hmem := hcert.mem x hx
      rw [edgeSet_addLollipop hc] at hmem
      rcases hmem with ⟨e, he, hxe⟩ | ⟨o, hxo⟩
      exacts [Or.inl ⟨e, he, hxe.symm⟩, Or.inr ⟨o, hxo.symm⟩]
  have hpV : (.inr false : α ⊕ Bool) ∈ V(H) := Or.inl (Or.inl rfl)
  have hqV : (.inr true : α ⊕ Bool) ∈ V(H) := Or.inl (Or.inr rfl)
  -- the labels at `σ p`
  have hp : ∀ y ∈ E(G.deleteDangling), lab y ∈ restLabels →
      G.deleteDangling.Inc y (σ (.inr false)) → lab y = .inl c ∨ lab y = .inr none := by
    intro y hy hr hyw
    rcases hEH y hy with ⟨e, he, hye⟩ | ⟨o, hyo⟩
    · by_cases hec : e = c
      · exact Or.inl (by rw [hye, hec])
      · exact absurd hyw (hcert.not_inc_of_incMult_eq_zero (h := .inl e)
          (by rw [edgeSet_addLollipop hc]; exact Or.inl ⟨e, he, rfl⟩) hpV
          (by rw [incMult_addLollipop_inl_of_ne hec he]; rfl) hy hye)
    · rcases o with _ | b
      · exact Or.inr hyo
      · exfalso
        cases b <;> simp [restLabels, hyo] at hr
  -- no edge of `K` at `σ q`
  have hq : ∀ y ∈ E(G.deleteDangling), lab y ∈ restLabels →
      ¬ G.deleteDangling.Inc y (σ (.inr true)) := by
    intro y hy hr
    rcases hEH y hy with ⟨e, he, hye⟩ | ⟨o, hyo⟩
    · refine hcert.not_inc_of_incMult_eq_zero (h := .inl e)
        (by rw [edgeSet_addLollipop hc]; exact Or.inl ⟨e, he, rfl⟩) hqV ?_ hy hye
      by_cases hec : e = c
      · subst hec
        rw [incMult_addLollipop_inl_self hc]
        simp
      · rw [incMult_addLollipop_inl_of_ne hec he]
        rfl
    · rcases o with _ | b
      · refine hcert.not_inc_of_incMult_eq_zero (h := .inr none)
          (by rw [edgeSet_addLollipop hc]; exact Or.inr ⟨none, rfl⟩) hqV ?_ hy hyo
        rw [incMult_addLollipop_half hc]
        simp
      · exfalso
        cases b <;> simp [restLabels, hyo] at hr
  -- an edge with label `h` at `σ p`, when `h` meets `p`
  have hex : ∀ h ∈ E(H), H.incMult h (.inr false) ≠ 0 →
      ∃ y ∈ E(G.deleteDangling), lab y = h ∧ G.deleteDangling.Inc y (σ (.inr false)) := by
    intro h hh h0
    by_contra hno
    push Not at hno
    refine h0 ?_
    rw [← hcert.mult h hh _ hpV]
    exact finsum_mem_eq_zero_of_forall_eq_zero fun y ⟨hy, hyh⟩ ↦
      G.deleteDangling.incMult_eq_zero (hno y hy hyh)
  -- the vertices of `H`
  have hVH : ∀ v ∈ V(H), v = .inr false ∨ v = .inr true ∨ ∃ a ∈ V(H₀), v = .inl a := by
    rintro v ((rfl | rfl) | ⟨a, ha, rfl⟩)
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨a, ha, rfl⟩)]
  refine ⟨fun x hx ↦ ?_, fun x z hxz ↦ ?_, fun x hx z hz hlab ↦ ?_, ⟨fun a ha ↦ ?_,
    fun a ha b hb hab ↦ ?_, fun w hw ↦ ?_⟩, fun e he a ha ↦ ?_⟩
  · -- mem
    rw [hCK] at hx
    obtain ⟨hxG, -⟩ := (hEK x).mp hx
    rcases hEH x hxG with ⟨e, he, hxe⟩ | ⟨o, hxo⟩
    · simpa [hxe] using he
    · simpa [hxo] using hc.edge_mem
  · -- step
    rw [hcs] at hxz
    obtain ⟨w, hw2, hxw, hzw⟩ := hxz
    rw [hincK] at hxw hzw
    by_cases hG2 : G.deleteDangling.degree w = 2
    · simp only [hcert.step x z ⟨w, hG2, hxw.2, hzw.2⟩]
    · obtain ⟨v, hv, rfl⟩ := hcert.bijOn.surjOn ⟨hxw.2.vertex_mem, hG2⟩
      rcases hVH v hv with rfl | rfl | ⟨a, ha, rfl⟩
      · rcases hp x hxw.2.edge_mem hxw.1 hxw.2 with h | h <;>
          rcases hp z hzw.2.edge_mem hzw.1 hzw.2 with h' | h' <;> simp [h, h']
      · rw [hcert.degree_restLabels_q hc] at hw2
        omega
      · rw [hcert.degree_restLabels_inl hc h3 ha] at hw2
        omega
  · -- conn
    rw [hcs]
    rw [hCK] at hx hz
    obtain ⟨hxG, hxr⟩ := (hEK x).mp hx
    obtain ⟨hzG, hzr⟩ := (hEK z).mp hz
    have same : ∀ y y', y ∈ E(G.deleteDangling) → y' ∈ E(G.deleteDangling) →
        lab y ∈ restLabels → lab y = lab y' →
        Relation.EqvGen (fun x z ↦ ∃ w, K.degree w = 2 ∧ K.Inc x w ∧ K.Inc z w) y y' :=
      fun y y' hy hy' hr heq ↦ (hcert.eqvGen_chainStep_restLabels (hcert.conn y hy y' hy' heq)).2 hr
    by_cases heq : lab x = lab z
    · exact same x z hxG hzG hxr heq
    have hcE : (.inl c : β ⊕ Option Bool) ∈ E(H) := (addLollipop_isLink_inl_self hc).edge_mem
    have hnE : (.inr none : β ⊕ Option Bool) ∈ E(H) := (addLollipop_isLink_half hc).edge_mem
    obtain ⟨x₁, hx₁, hlx₁, hix₁⟩ := hex _ hcE (by rw [incMult_addLollipop_inl_self hc]; simp)
    obtain ⟨z₁, hz₁, hlz₁, hiz₁⟩ := hex _ hnE (by rw [incMult_addLollipop_half hc]; simp)
    have hr₁ : lab x₁ ∈ restLabels := by
      rw [hlx₁]
      simp [restLabels]
    have hr₂ : lab z₁ ∈ restLabels := by
      rw [hlz₁]
      simp [restLabels]
    have h₁ : Relation.EqvGen (fun x z ↦ ∃ w, K.degree w = 2 ∧ K.Inc x w ∧ K.Inc z w) x₁ z₁ :=
      Relation.EqvGen.rel _ _ ⟨σ (.inr false), hcert.degree_restLabels_p hc,
        (hincK _ _).mpr ⟨hr₁, hix₁⟩, (hincK _ _).mpr ⟨hr₂, hiz₁⟩⟩
    have hr : ∀ y, lab y ∈ restLabels → (∃ e, lab y = .inl e) ∨ lab y = .inr none := by
      intro y hy
      rcases hly : lab y with e | (_ | b)
      · exact Or.inl ⟨e, rfl⟩
      · exact Or.inr rfl
      · exfalso
        cases b <;> simp [restLabels, hly] at hy
    rcases hr x hxr with ⟨e, hxe⟩ | hxn <;> rcases hr z hzr with ⟨e', hze⟩ | hzn
    · simp only [hxe, hze, Sum.elim_inl, id] at hlab
      exact absurd (by rw [hxe, hze, hlab]) heq
    · simp only [hxe, hzn, Sum.elim_inl, Sum.elim_inr, id] at hlab
      rw [hlab] at hxe
      exact (same x x₁ hxG hx₁ hxr (hxe.trans hlx₁.symm)).trans _ _ _
        (h₁.trans _ _ _ (same z₁ z hz₁ hzG hr₂ (hlz₁.trans hzn.symm)))
    · simp only [hxn, hze, Sum.elim_inl, Sum.elim_inr, id] at hlab
      rw [← hlab] at hze
      exact (same x z₁ hxG hz₁ hxr (hxn.trans hlz₁.symm)).trans _ _ _
        ((Relation.EqvGen.symm _ _ h₁).trans _ _ _ (same x₁ z hx₁ hzG hr₁ (hlx₁.trans hze.symm)))
    · exact absurd (hxn.trans hzn.symm) heq
  · -- mapsTo
    change σ (.inl a) ∈ V(C.deleteDangling) ∧ C.deleteDangling.degree (σ (.inl a)) ≠ 2
    rw [hCK]
    have h3' : K.degree (σ (.inl a)) = 3 := hcert.degree_restLabels_inl hc h3 ha
    refine ⟨?_, by omega⟩
    obtain ⟨y, hy⟩ := exists_inc_of_degree_ne_zero (G := K) (x := σ (.inl a)) (by omega)
    exact hy.vertex_mem
  · -- injOn
    exact Sum.inl_injective (hcert.bijOn.injOn (Or.inr ⟨a, ha, rfl⟩) (Or.inr ⟨b, hb, rfl⟩) hab)
  · -- surjOn
    obtain ⟨hwK, hw2⟩ : w ∈ V(K) ∧ K.degree w ≠ 2 := by
      rw [← hCK]
      exact hw
    obtain ⟨y, hy, hyw⟩ := mem_vertexSet_edgeInduce.mp hwK
    have hG2 : G.deleteDangling.degree w ≠ 2 := fun h2 ↦
      hw2 (hcert.degree_restLabels_of_degree_eq_two h2 hy hyw)
    obtain ⟨v, hv, rfl⟩ := hcert.bijOn.surjOn ⟨hyw.vertex_mem, hG2⟩
    rcases hVH v hv with rfl | rfl | ⟨a, ha, rfl⟩
    · exact absurd (hcert.degree_restLabels_p hc) hw2
    · exact absurd hyw (hq y hyw.edge_mem hy)
    · exact ⟨a, ha, rfl⟩
  · -- mult
    set S : Set (β ⊕ Option Bool) :=
      {h | h ∈ restLabels ∧ Sum.elim id (fun _ ↦ c) h = e} with hS
    have hset : {x | x ∈ E(C.deleteDangling) ∧ Sum.elim id (fun _ ↦ c) (lab x) = e} =
        {x | x ∈ E(G.deleteDangling) ∧ lab x ∈ S} := by
      ext x
      rw [hCK]
      simp only [Set.mem_ofPred_eq, hEK, hS]
      tauto
    have hfin : {x | x ∈ E(G.deleteDangling) ∧ lab x ∈ S}.Finite :=
      (Set.toFinite E(G)).subset fun x hx ↦ edgeSet_deleteDangling_subset hx.1
    have hts : hfin.toFinset =
        (Set.toFinite E(G.deleteDangling)).toFinset.filter (fun x ↦ lab x ∈ S) := by
      ext x
      simp
    have hsum : ∑ x ∈ (Set.toFinite E(G.deleteDangling)).toFinset with lab x ∈ S,
        C.deleteDangling.incMult x (σ (.inl a)) =
        ∑ x ∈ (Set.toFinite E(G.deleteDangling)).toFinset with lab x ∈ S,
          G.deleteDangling.incMult x (σ (.inl a)) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [hCK]
        exact incMult_edgeInduce_of_mem
          (show x ∈ lab ⁻¹' restLabels from (Finset.mem_filter.mp hx).2.1) _
    rw [hset, finsum_mem_eq_finite_toFinset_sum _ hfin, hts, hsum]
    refine (Eq.trans (by congr) (hcert.sum_incMult_filter S (Or.inr ⟨a, ha, rfl⟩))).trans ?_
    by_cases hec : e = c
    · trans ∑ h ∈ ({.inl c, .inr none} : Finset (β ⊕ Option Bool)),
        (H₀.addLollipop c a₁ a₂).incMult h (.inl a)
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext h
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
          Finset.mem_singleton, hS, Set.mem_ofPred_eq, restLabels, hec]
        constructor
        · rintro ⟨-, ⟨h1, h2⟩, h3⟩
          rcases h with e'' | (_ | b)
          · simp only [Sum.elim_inl, id] at h3
            exact Or.inl (by rw [h3])
          · exact Or.inr rfl
          · cases b <;> simp at h1 h2
        · rintro (rfl | rfl)
          · exact ⟨(addLollipop_isLink_inl_self hc).edge_mem, ⟨by simp, by simp⟩, rfl⟩
          · exact ⟨(addLollipop_isLink_half hc).edge_mem, ⟨by simp, by simp⟩, rfl⟩
      rw [Finset.sum_pair (by simp), incMult_addLollipop_inl_self hc, incMult_addLollipop_half hc,
        hec, hc.incMult_eq_count]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
        Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero, zero_add]
      omega
    · trans ∑ h ∈ ({.inl e} : Finset (β ⊕ Option Bool)),
        (H₀.addLollipop c a₁ a₂).incMult h (.inl a)
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext h
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_singleton, hS,
          Set.mem_ofPred_eq, restLabels]
        constructor
        · rintro ⟨-, ⟨h1, h2⟩, h3⟩
          rcases h with e'' | (_ | b)
          · simp only [Sum.elim_inl, id] at h3
            rw [h3]
          · exact absurd h3.symm hec
          · cases b <;> simp at h1 h2
        · rintro rfl
          refine ⟨?_, ⟨by simp, by simp⟩, rfl⟩
          rw [edgeSet_addLollipop hc]
          exact Or.inl ⟨e, he, rfl⟩
      rw [Finset.sum_singleton, incMult_addLollipop_inl_of_ne hec he]
      rfl

end Cert

end DV19
