/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartIII.TWallBranch
public import DV19.PartII.NWallSplit

/-!
# N-wall branches and points

Var26 §5.1 and Rem. 4.6 at a wall of the second kind (`|E(H₀)| + 1 = m`, the 4-valent vertex `A`
of `H₀`), for the star list of `star_nontrivalent` (Types `s`, members `N s q`).

* (P2) Within one Type, members that carry the same labelled datum are equal
  (`DV19.GluingDatum.star_nontrivalent_eq_of_sameBranch`).
* (P2b) If two edges `e a ≠ e b` at `A` lie on one chain of `G₀` (a loop of `H₀` at `A`), each
  member of Type `s` carries the same labelled datum as a member of Type `typeSwap a b s`
  (`DV19.GluingDatum.loopWall_sameBranch_of_chain`), with no leaf-edge hypotheses.

The route is the (PartIII/TWallBranch):
- rigidity on `H₀`, which has `2g - 3 ≥ 3` vertices;
- moved edges lie on loops of `H₀`;
- a loop that does not straddle the split of a member `N` is a loop of `H(N)`, through
  `H(N) / h₁ ≅ H₀` and the ends of `h₁` (PartII/NWallSplit, F2b and F2c), and `N`'s sheet swap
  lifts it.
`H₀` has at most one loop at `A`. A label-fixing automorphism that swaps the two darts of that loop
across the split changes the Type (`typeSwap`), so within a Type it does not occur. For the loop
pairing, the swap comes from a member of the Type that keeps the loop, and the loop-wall argument
of `loopWall_sameBranch` (`LoopWallInternal.sameBranch_typeSwap_of_iso`) does the rest.

## Main statements

* `DV19.isLink_chain_self_of_inc`.
* `DV19.GluingDatum.star_nontrivalent_eq_of_sameBranch` (P2).
* `DV19.GluingDatum.loopWall_sameBranch_of_chain` (P2b).
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type*} {G : Graph α β}

/-- Two different edges of `G̃` at an essential vertex `x` in one chain make that chain a loop of
`H` at `x`: `x` counts twice among its ends. -/
theorem isLink_chain_self_of_inc [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hg : 2 ≤ G.genus) {x : α} (hx : x ∈ essentialVertices G) {e₁ e₂ : β} (hne : e₁ ≠ e₂)
    (h₁ : G.deleteDangling.Inc e₁ x) (h₂ : G.deleteDangling.Inc e₂ x)
    (h₁₂ : e₂ ∈ chain G e₁) : (combinatorialType G).IsLink (chain G e₁) x x := by
  classical
  obtain ⟨u, v, huv⟩ := combinatorialType_isLink_chain hG hg h₁.edge_mem
  have hfin : (chain G e₁).Finite := (Set.toFinite E(G)).subset (chain_subset_edgeSet e₁)
  have hE : (essentialVertices G).Finite :=
    (Set.toFinite V(G)).subset fun z hz ↦ vertexSet_deleteDangling_subset hz.1
  have hcount := count_chainEnds hfin hE hx
  rw [huv.2.2.2] at hcount
  have hsub : ({e₁, e₂} : Finset β) ⊆ hfin.toFinset := by
    intro a ha
    rw [hfin.mem_toFinset]
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact mem_chain_self h₁.edge_mem
    · rw [Finset.mem_singleton.mp ha]
      exact h₁₂
  have hle := Finset.sum_le_sum_of_subset (f := fun e ↦ G.deleteDangling.incMult e x) hsub
  rw [Finset.sum_pair hne] at hle
  have := one_le_incMult G.deleteDangling h₁
  have := one_le_incMult G.deleteDangling h₂
  have h2 : 2 ≤ ({u, v} : Multiset α).count x := by omega
  have hu : u = x := by
    by_contra hu
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      Ne.symm hu, ite_false] at h2
    split_ifs at h2 <;> omega
  have hv : v = x := by
    by_contra hv
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      Ne.symm hv, ite_false] at h2
    split_ifs at h2 <;> omega
  rw [hu, hv] at huv
  exact huv

/-- The multiplicity of an essential vertex `x` on an edge `c` of `H` is the number of edges of
the chain `c` at `x`: `c` meets `x` as often as `x` occurs among its ends (`count_chainEnds`), and
each edge of `G̃` meets `x` at most once (`G` is loopless). -/
theorem incMult_combinatorialType_eq_ncard [G.Loopless] [Finite V(G)] [Finite E(G)] {c : Set β}
    (hc : c ∈ E(combinatorialType G)) {x : α} (hx : x ∈ essentialVertices G) :
    (combinatorialType G).incMult c x = {f | f ∈ c ∧ G.Inc f x}.ncard := by
  classical
  have : G.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet hc
  obtain ⟨e₀, -, rfl⟩ := huv.1
  have hfin : (chain G e₀).Finite := (Set.toFinite E(G)).subset (chain_subset_edgeSet e₀)
  have hE : (essentialVertices G).Finite :=
    (Set.toFinite V(G)).subset fun z hz ↦ vertexSet_deleteDangling_subset hz.1
  rw [huv.incMult_eq_count, ← huv.2.2.2, count_chainEnds hfin hE hx]
  have hset : {f | f ∈ chain G e₀ ∧ G.Inc f x} =
      ↑(hfin.toFinset.filter fun f ↦ G.deleteDangling.Inc f x) := by
    ext f
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    exact and_congr_right fun hf ↦ (IsSubgraph.inc_congr deleteDangling_le hf.1).symm
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  split_ifs with hi
  · exact incMult_of_not_isLoopAt _ hi (G.deleteDangling.not_isLoopAt _ _)
  · exact incMult_eq_zero _ hi

namespace GluingDatum

namespace NWallBranchInternal

section Transfer

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {L : M.Labelling m m}

/-- At an N-wall, a loop of `H₀` that does not straddle the split `S` of a member `N` (it does not
contain both an edge of `S` and an edge at `A` outside `S`) is, through `f`, a loop of `H(N)`:
`H(N) / h₁ ≅ H₀` (F2b) sends both ends of its chain in `H(N)` to the loop's vertex, so they are
equal or are the two ends `u₁ ≠ v₁` of `h₁`, and the latter would put an edge of `S` and one
outside `S` in the chain (F2c). -/
theorem isLoopAt_chain_edgeOver_of_split (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    {A : V(M₀.graph)} (hA : M₀.graph.ndDegree A.val = 4) {N : CompatibleMember L M₀}
    (hN : N.datum.InPStar g M₀) {f : M₀.Iso N.limit} {S : Set (M₀.graph.ndEdges A.val)}
    (hs : N.HasSplitVia f A S) {e : E(M₀.graph.deleteDangling)} {B}
    (hB : (combinatorialType M₀.graph).IsLink (chain M₀.graph e.val) B B)
    (hstr : ¬ ((∃ x ∈ S, x.val.val ∈ chain M₀.graph e.val) ∧
      ∃ z ∉ S, z.val.val ∈ chain M₀.graph e.val)) :
    ∃ U, (combinatorialType N.datum.graph).IsLink
      (chain N.datum.graph (N.isLimit.edgeOver (f.graphEdge e.val))) U U := by
  classical
  set hN₀ := N.isLimit
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  have : N.datum.graph.Loopless := N.datum.loopless_graph
  have hgN := N.genus_limit hM hg hN f
  have hGN := N.datum.connected_graph
  have hg2N : 2 ≤ N.datum.graph.genus := by rw [hN.1.2.1, ← hM.2.2]; exact hM.two_le_genus
  -- `h₁`, `Φ`, `u₁`, `v₁`
  have hm : Nat.card E(combinatorialType M.graph) = m := by
    rw [Nat.card_congr L.source, Nat.card_fin]
  have hmN : Nat.card E(combinatorialType N.datum.graph) = m := by
    rw [Nat.card_congr N.labelling.source, Nat.card_fin]
  have hHN : Nat.card E(combinatorialType N.limit.graph) + 1 =
      Nat.card E(combinatorialType N.datum.graph) := by
    rw [← Nat.card_congr f.typeEdgeEquiv, hH, hm, hmN]
  obtain ⟨h₁, hh₁, -⟩ := IsLimit.existsUnique_subset_edgesAbove hN₀ hgN hHN
  obtain ⟨Φ, hΦ⟩ := CompatibleMember.exists_contract_iso hM hg hH N hN f hh₁
  obtain ⟨u₁, v₁, hl₁, hne₁, hside⟩ := hs.exists_ends hM hg hH hA hN hh₁
  -- the edge `E` and its chain `c`
  set E := hN₀.edgeOver (f.graphEdge e.val)
  have heD : ¬ M₀.graph.IsDanglingEdge e.val :=
    ((Set.ext_iff.mp edgeSet_deleteDangling e.val).mp e.prop).2
  have hED : E ∈ E(N.datum.graph.deleteDangling) := by
    rw [edgeSet_deleteDangling]
    exact ⟨N.datum.mem_edgeSet_graph' _, (hN₀.isDanglingEdge_edgeOver_iff hgN _).not.mpr
      ((f.isDanglingEdge_graphEdge_iff _).not.mpr heD)⟩
  set c : E(combinatorialType N.datum.graph) :=
    ⟨_, chain_mem_edgeSet_combinatorialType hGN hg2N hED⟩
  have hEc : E ∈ c.val := mem_chain_self hED
  have hch₁ : c.val ≠ h₁.val := fun h' ↦ (hN₀.edgeOver_mem _).2 (hh₁ (h' ▸ hEc))
  obtain ⟨p, q, hpq⟩ := combinatorialType_isLink_chain hGN hg2N hED
  -- through `Φ`, both ends go to `B`
  have hΦc : (Φ.edgeEquiv ⟨c.val, c.prop, hch₁⟩).val = chain M₀.graph e.val := by
    have he : e.val ∈ (Φ.edgeEquiv ⟨c.val, c.prop, hch₁⟩).val := by
      rw [hΦ]
      exact hEc
    exact val_eq_chain_of_mem he
  have hl₀ := (Φ.map_isLink_iff ⟨c.val, c.prop, hch₁⟩ ⟨Quot.mk _ p, p, hpq.left_mem, rfl⟩
    ⟨Quot.mk _ q, q, hpq.right_mem, rfl⟩).mpr ⟨⟨p, q, hpq, rfl, rfl⟩, hch₁⟩
  rw [hΦc] at hl₀
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hl₀.eq_and_eq_or_eq_and_eq hB <;>
  · have hpq' : (Quot.mk _ p : Quot ((combinatorialType N.datum.graph).ContractLink {h₁.val})) =
        Quot.mk _ q := congrArg Subtype.val (Φ.vertexEquiv.injective (Subtype.ext
          (h1.trans h2.symm)))
    rcases (mk_eq_mk_iff_of_isLink' hl₁).mp hpq' with rfl | ⟨hp, hq⟩
    · exact ⟨p, hpq⟩
    by_cases hpq'' : p = q
    · exact ⟨p, hpq'' ▸ hpq⟩
    exfalso
    have hu : (combinatorialType N.datum.graph).Inc c.val u₁ ∧
        (combinatorialType N.datum.graph).Inc c.val v₁ := by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl hpq''
      · exact ⟨hpq.inc_left, hpq.inc_right⟩
      · exact ⟨hpq.inc_right, hpq.inc_left⟩
      · exact absurd rfl hpq''
    have hc₁ : c ≠ h₁ := fun h' ↦ hch₁ (congrArg Subtype.val h')
    obtain ⟨x, hx, hxc⟩ := ((hside c hc₁).1).mp hu.1
    obtain ⟨z, hz, hzc⟩ := ((hside c hc₁).2).mp hu.2
    have hmem : ∀ y : M₀.graph.ndEdges A.val,
        hN₀.edgeOver (f.graphEdge y.val.val) ∈ c.val → y.val.val ∈ chain M₀.graph e.val :=
      fun y hy ↦ by
        rw [← hΦc, hΦ]
        exact hy
    exact hstr ⟨⟨x, hx, hmem x hxc⟩, z, hz, hmem z hzc⟩

end Transfer

section Darts

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

omit [(T.contract {t.val}).Loopless] in
/-- At an N-wall `H₀` has `2g - 3 ≥ 3` vertices. -/
theorem two_lt_encard_vertexSet_of_nWall (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hg3 : 3 ≤ g) : 2 < V(combinatorialType M₀.graph).encard := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have hg2 := hM.two_le_genus
  obtain ⟨-, hEH, -, -⟩ := (M.toDTMorphism.isFullDimensional_iff M.hasDegree_toDTMorphism hM.1
    M.connected_graph hg2 M.isTree).mp hM.2.1
  rw [genus_combinatorialType M.connected_graph (by omega)] at hEH
  have hg₀ := genus_combinatorialType M₀.connected_graph (G := M₀.graph) (by omega)
  have hdef := genus_def (combinatorialType M₀.graph)
  rw [← Nat.card_coe_set_eq, hg₀, hg] at hdef
  have hfin : V(combinatorialType M₀.graph).Finite := by
    have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
    have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
    exact (Set.toFinite V(M₀.graph)).subset fun z hz ↦ vertexSet_deleteDangling_subset hz.1
  rw [← hfin.cast_ncard_eq]
  have := hM.2.2
  have h3 : (3 : ℤ) ≤ V(combinatorialType M₀.graph).ncard := by
    have hc : (Nat.card E(combinatorialType M₀.graph) : ℤ) + 1 =
        Nat.card E(combinatorialType M.graph) := by exact_mod_cast hH
    omega
  exact_mod_cast (show (2 : ℕ) < V(combinatorialType M₀.graph).ncard by omega)

end Darts

section Darts'

variable {α β : Type} {T : Graph α β} {d : ℕ} {t : E(T)}
  {M₀ : GluingDatum (T.contract {t.val}) d}

/-- The darts at `A` are edges of the core at `A`. -/
theorem dart_mem_core {A : V(M₀.graph)} (x : M₀.graph.ndEdges A.val) :
    x.val.val ∈ E(M₀.graph.deleteDangling) ∧ M₀.graph.deleteDangling.Inc x.val.val A.val := by
  have hinc := x.prop.1.deleteDangling x.prop.2
  exact ⟨hinc.edge_mem, hinc⟩

/-- A vertex of non-dangling valency 4 is essential. -/
theorem mem_essentialVertices_of_ndDegree {A : V(M₀.graph)} (hA : M₀.graph.ndDegree A.val = 4)
    (x : M₀.graph.ndEdges A.val) : A.val ∈ essentialVertices M₀.graph := by
  have : M₀.graph.Loopless := M₀.loopless_graph
  have : M₀.graph.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  refine ⟨(dart_mem_core x).2.vertex_mem, ?_⟩
  rw [degree_eq_incidenceCount]
  change M₀.graph.ndDegree A.val ≠ 2
  omega

/-- A loop of `H₀` at `A` through the dart `e a` holds exactly two darts: `A` counts twice among
its ends. -/
theorem eq_or_eq_of_mem_chain {A : V(M₀.graph)} (e : Fin 4 ≃ M₀.graph.ndEdges A.val) {a b : Fin 4}
    (hab : a ≠ b) (hloop : (combinatorialType M₀.graph).IsLink (chain M₀.graph (e a).val.val)
      A.val A.val) (hb : (e b).val.val ∈ chain M₀.graph (e a).val.val) {k : Fin 4}
    (hk : (e k).val.val ∈ chain M₀.graph (e a).val.val) : k = a ∨ k = b := by
  classical
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  by_contra hne
  simp only [not_or] at hne
  have hinj : ∀ i j : Fin 4, (e i).val.val = (e j).val.val → i = j := fun i j h' ↦
    e.injective (Subtype.ext (Subtype.ext h'))
  have hfin : (chain M₀.graph (e a).val.val).Finite :=
    (Set.toFinite E(M₀.graph)).subset (chain_subset_edgeSet _)
  have hE : (essentialVertices M₀.graph).Finite :=
    (Set.toFinite V(M₀.graph)).subset fun z hz ↦ vertexSet_deleteDangling_subset hz.1
  have hcount : ∑ y ∈ hfin.toFinset, M₀.graph.deleteDangling.incMult y A.val = 2 := by
    rw [← count_chainEnds hfin hE hloop.2.1, hloop.2.2.2, Multiset.insert_eq_cons,
      Multiset.count_cons_self, Multiset.count_singleton_self]
  have hsub : ({(e a).val.val, (e b).val.val, (e k).val.val} : Finset _) ⊆ hfin.toFinset := by
    intro y hy
    rw [hfin.mem_toFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact mem_chain_self (dart_mem_core _).1
    · exact hb
    · exact hk
  have hle := Finset.sum_le_sum_of_subset
    (f := fun y ↦ M₀.graph.deleteDangling.incMult y A.val) hsub
  have hnot : (e a).val.val ∉ ({(e b).val.val, (e k).val.val} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h' ↦ hab (hinj _ _ h'), fun h' ↦ hne.1 (hinj _ _ h').symm⟩
  rw [Finset.sum_insert hnot, Finset.sum_pair (fun h' ↦ hne.2 (hinj _ _ h').symm)] at hle
  have := one_le_incMult _ (dart_mem_core (e a)).2
  have := one_le_incMult _ (dart_mem_core (e b)).2
  have := one_le_incMult _ (dart_mem_core (e k)).2
  omega

/-- `typeSwap a b` fixes the Type `s` exactly when `a` and `b` lie on the same side of the split
`{0, s + 1}`. -/
theorem typeSwap_eq_self_iff {a b : Fin 4} (hab : a ≠ b) (s : Fin 3) :
    typeSwap a b s = s ↔
      (a ∈ ({0, s.succ} : Finset (Fin 4)) ↔ b ∈ ({0, s.succ} : Finset (Fin 4))) := by
  revert a b s
  decide

/-- An automorphism fixing `A` sends darts at `A` to darts at `A`. -/
theorem exists_graphEdge_eq_dart {A : V(M₀.graph)} (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (τ : M₀.Iso M₀) (hτA : τ.graphVertex A.val = A.val) (k : Fin 4) :
    ∃ i, τ.graphEdge (e k).val.val = (e i).val.val :=
  ⟨e.symm (τ.ndEdgesEquiv hτA (e k)), by rw [Equiv.apply_symm_apply, Iso.coe_ndEdgesEquiv]⟩

/-- A loop of `H₀` at `A` through the dart `e k` holds a second dart. -/
theorem exists_dart_mem_chain {A : V(M₀.graph)} (e : Fin 4 ≃ M₀.graph.ndEdges A.val) {k : Fin 4}
    (hloop : (combinatorialType M₀.graph).IsLink (chain M₀.graph (e k).val.val) A.val A.val) :
    ∃ k', k' ≠ k ∧ (e k').val.val ∈ chain M₀.graph (e k).val.val := by
  classical
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : M₀.graph.Loopless := M₀.loopless_graph
  have : M₀.graph.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  set D := M₀.graph.deleteDangling
  have hfin : (chain M₀.graph (e k).val.val).Finite :=
    (Set.toFinite E(M₀.graph)).subset (chain_subset_edgeSet _)
  have hE : (essentialVertices M₀.graph).Finite :=
    (Set.toFinite V(M₀.graph)).subset fun z hz ↦ vertexSet_deleteDangling_subset hz.1
  have hcount : ∑ y ∈ hfin.toFinset, D.incMult y A.val = 2 := by
    rw [← count_chainEnds hfin hE hloop.2.1, hloop.2.2.2, Multiset.insert_eq_cons,
      Multiset.count_cons_self, Multiset.count_singleton_self]
  have hk : (e k).val.val ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr (mem_chain_self (dart_mem_core _).1)
  rw [← Finset.add_sum_erase _ _ hk, incMult_of_not_isLoopAt D (dart_mem_core (e k)).2
    (D.not_isLoopAt _ _)] at hcount
  obtain ⟨y, hy, hyA⟩ : ∃ y ∈ hfin.toFinset.erase (e k).val.val, D.Inc y A.val := by
    by_contra! hno
    rw [Finset.sum_eq_zero fun y hy ↦ incMult_eq_zero D (hno y hy)] at hcount
    omega
  have hyc := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hy)
  have hyD : ¬ M₀.graph.IsDanglingEdge y := ((Set.ext_iff.mp edgeSet_deleteDangling y).mp hyc.1).2
  set z : M₀.graph.ndEdges A.val := ⟨⟨y, M₀.mem_edgeSet_graph' y⟩, hyA.mono deleteDangling_le, hyD⟩
  refine ⟨e.symm z, fun h' ↦ Finset.ne_of_mem_erase hy ?_, ?_⟩
  · rw [← h', Equiv.apply_symm_apply]
  · rw [Equiv.apply_symm_apply]
    exact hyc

/-- Four distinct elements of `Fin 4` are all of it. -/
theorem fin_four_cover {k k' i i' : Fin 4} (h1 : k' ≠ k) (h2 : i' ≠ i) (h3 : i ≠ k) (h4 : i ≠ k')
    (h5 : i' ≠ k) (h6 : i' ≠ k') (l : Fin 4) : l = k ∨ l = k' ∨ l = i ∨ l = i' := by
  revert k k' i i' l
  decide

/-- The dart of an edge of the core at `A`. -/
theorem exists_dart_eq {A : V(M₀.graph)} (e : Fin 4 ≃ M₀.graph.ndEdges A.val) {y}
    (hy : y ∈ E(M₀.graph.deleteDangling)) (hyA : M₀.graph.deleteDangling.Inc y A.val) :
    ∃ l, (e l).val.val = y := by
  have hyD : ¬ M₀.graph.IsDanglingEdge y := ((Set.ext_iff.mp edgeSet_deleteDangling y).mp hy).2
  exact ⟨e.symm ⟨⟨y, M₀.mem_edgeSet_graph' y⟩, hyA.mono deleteDangling_le, hyD⟩,
    by rw [Equiv.apply_symm_apply]⟩

/-- `H₀` has at most one loop at `A` when it has at least three vertices: two loops would hold all
four darts, and then no edge of `H₀` would leave `A`. -/
theorem chain_eq_of_isLink_self (hg2 : 2 ≤ M₀.graph.genus)
    (hV : 2 < V(combinatorialType M₀.graph).encard) {A : V(M₀.graph)}
    (e : Fin 4 ≃ M₀.graph.ndEdges A.val) {k i : Fin 4}
    (hk : (combinatorialType M₀.graph).IsLink (chain M₀.graph (e k).val.val) A.val A.val)
    (hi : (combinatorialType M₀.graph).IsLink (chain M₀.graph (e i).val.val) A.val A.val) :
    chain M₀.graph (e k).val.val = chain M₀.graph (e i).val.val := by
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  by_contra hne
  set H := combinatorialType M₀.graph
  obtain ⟨k', hk'k, hk'c⟩ := exists_dart_mem_chain e hk
  obtain ⟨i', hi'i, hi'c⟩ := exists_dart_mem_chain e hi
  have hnot : ∀ j, (e j).val.val ∈ chain M₀.graph (e i).val.val →
      (e j).val.val ∉ chain M₀.graph (e k).val.val := fun j hj hjk ↦
    hne ((chain_eq_of_mem hjk).symm.trans (chain_eq_of_mem hj))
  have hself : ∀ j, (e j).val.val ∈ chain M₀.graph (e j).val.val := fun j ↦
    mem_chain_self (dart_mem_core _).1
  have h3 : i ≠ k := fun h' ↦ hnot i (hself i) (h' ▸ hself k)
  have h4 : i ≠ k' := fun h' ↦ hnot i (hself i) (h' ▸ hk'c)
  have h5 : i' ≠ k := fun h' ↦ hnot i' hi'c (h' ▸ hself k)
  have h6 : i' ≠ k' := fun h' ↦ hnot i' hi'c (h' ▸ hk'c)
  -- an edge of `H₀` leaving `A`
  obtain ⟨c, w, hcw, hwA⟩ : ∃ c w, H.IsLink c A.val w ∧ w ≠ A.val := by
    by_contra! hall
    obtain ⟨B, hB, hBA⟩ : ∃ B ∈ V(H), B ≠ A.val := by
      by_contra! h'
      have : V(H) ⊆ {A.val} := fun B hB ↦ h' B hB
      have := (Set.encard_le_encard this).trans_eq (Set.encard_singleton _)
      exact absurd hV (not_lt.mpr (this.trans one_le_two))
    have hAV : A.val ∈ V(H) := hk.left_mem
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp
      ((connected_combinatorialType M₀.connected_graph hg2).reachable hB hAV)
    have key : ∀ u v, H.Walk u v → v = A.val → u = A.val := by
      intro u v q
      induction q with
      | nil => exact id
      | cons e' he' q ih => exact fun hv ↦ hall e' _ ((ih hv) ▸ he'.symm)
    exact hBA (key B A.val p rfl)
  -- its dart, and the loop it would lie on
  obtain ⟨e₀, he₀, hc⟩ := exists_eq_chain_of_mem_edgeSet hcw.edge_mem
  obtain ⟨y, hy, hyA⟩ := exists_inc_of_mem_chainEnds (G := M₀.graph) (h := c) (x := A.val)
    (by rw [hcw.2.2.2]; exact Multiset.mem_cons_self _ _)
  have hyD : y ∈ E(M₀.graph.deleteDangling) := hyA.edge_mem
  obtain ⟨l, rfl⟩ := exists_dart_eq e hyD hyA
  have hcl : c = chain M₀.graph (e l).val.val := by
    rw [hc] at hy ⊢
    exact (chain_eq_of_mem hy).symm
  have hloop : H.IsLink c A.val A.val := by
    rcases fin_four_cover hk'k hi'i h3 h4 h5 h6 l with rfl | rfl | rfl | rfl
    · rwa [hcl]
    · rwa [hcl, chain_eq_of_mem hk'c]
    · rwa [hcl]
    · rwa [hcl, chain_eq_of_mem hi'c]
  rcases hcw.eq_and_eq_or_eq_and_eq hloop with ⟨-, h'⟩ | ⟨-, h'⟩ <;> exact hwA h'

end Darts'

section Fix

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {L : M.Labelling m m}

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
open TWallInternal in
open scoped Classical in
/-- The N-wall analogue of `labelAut_sameBranchVia`: a label-fixing automorphism of `M₀` that keeps
the two sides `I`, `Iᶜ` of a split of the darts at `A` fixes the branch of `(N, F)`, given that
every loop of `H₀` not straddling the split is a loop of `H(N)` (`htrans`). Its moved edges lie on
loops of `H₀`; a moved edge on a loop at `A` moves a dart (else the chain is fixed from that dart),
so the loop does not straddle; each such loop swap lifts. -/
theorem sameBranchVia_of_side (hg2 : 2 ≤ M₀.graph.genus)
    (hV : 2 < V(combinatorialType M₀.graph).encard) {A : V(M₀.graph)}
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (N : CompatibleMember L M₀) (F : M₀.Iso N.limit) (hN : N.datum.IsFD g)
    (hgN : N.limit.graph.genus = N.datum.graph.genus) (I : Finset (Fin 4))
    (htrans : ∀ (e₀ : E(M₀.graph.deleteDangling)) B,
      (combinatorialType M₀.graph).IsLink (chain M₀.graph e₀.val) B B →
      ¬ ((∃ k ∈ I, (e k).val.val ∈ chain M₀.graph e₀.val) ∧
        ∃ j ∉ I, (e j).val.val ∈ chain M₀.graph e₀.val) →
      ∃ U, (combinatorialType N.datum.graph).IsLink
        (chain N.datum.graph (N.isLimit.edgeOver (F.graphEdge e₀.val))) U U)
    (σ : labelAut M₀)
    (hside : ∀ k j, (σ.val.2 ⟨(e k).val.val, (dart_mem_core _).1⟩).val = (e j).val.val →
      (k ∈ I ↔ j ∈ I)) :
    N.SameBranchVia ((labelIso σ).trans F) N F := by
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite E(M₀.graph.deleteDangling) :=
    (Set.toFinite E(M₀.graph)).subset edgeSet_deleteDangling_subset
  have := Fintype.ofFinite E(M₀.graph.deleteDangling)
  set D : Fin 4 → E(M₀.graph.deleteDangling) := fun k ↦ ⟨(e k).val.val, (dart_mem_core _).1⟩
  have hDinj : ∀ i j, D i = D j → i = j := fun i j h' ↦
    e.injective (Subtype.ext (Subtype.ext
      (congrArg (fun x : E(M₀.graph.deleteDangling) ↦ x.val) h')))
  have hAe := mem_essentialVertices_of_ndDegree hA (e 0)
  -- label-fixing automorphisms fix `A` and send darts to darts
  have hdart : ∀ σ' : labelAut M₀, ∀ k, ∃ i, σ'.val.2 (D k) = D i := fun σ' k ↦ by
    have hA' := graphVertex_eq_of_xMap_mem hg2 hV (xMap_labelIso_mem σ') hAe
    obtain ⟨i, hi⟩ := exists_graphEdge_eq_dart e (labelIso σ') hA' k
    refine ⟨i, Subtype.ext ?_⟩
    rw [← autX.graphEdge_iso ⟨σ'.val, labelAut_le_autX M₀ σ'.prop⟩ (D k)]
    exact hi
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
      (∀ k j, (σ.val.2 (D k)).val = (e j).val.val → (k ∈ I ↔ j ∈ I)) →
      (Finset.univ.filter fun c ↦ σ.val.2 c ≠ c).card = n →
      N.SameBranchVia ((labelIso σ).trans F) N F from key _ σ hside rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro σ hσs hn
  by_cases h0 : ∀ c, σ.val.2 c = c
  · refine (CompatibleMember.SameBranchVia.refl N F).of_xMap_eq hgN ?_ rfl
    rw [Iso.xMap_trans, labelIso, autX.xMap_iso]
    have h1 : σ.val.1 = 1 := σ.prop.2.1
    have h2 : σ.val.2 = 1 := Equiv.ext h0
    rw [h1, h2]
    rfl
  simp only [not_forall] at h0
  obtain ⟨e₀, he⟩ := h0
  set e₀' := σ.val.2 e₀ with he₀'def
  obtain ⟨B, hB⟩ := labelAut_isLoopAt_of_ne hg2 hV σ he
  have he' : e₀'.val ∈ chain M₀.graph e₀.val := by
    rw [← σ.prop.2.2 e₀]
    exact mem_chain_self e₀'.prop
  -- the loop does not straddle the split
  have hstr : ¬ ((∃ k ∈ I, (e k).val.val ∈ chain M₀.graph e₀.val) ∧
      ∃ j ∉ I, (e j).val.val ∈ chain M₀.graph e₀.val) := by
    rintro ⟨⟨k, hkI, hkc⟩, j, hjI, hjc⟩
    have hfin : (chain M₀.graph e₀.val).Finite :=
      (Set.toFinite E(M₀.graph)).subset (chain_subset_edgeSet _)
    have hE : (essentialVertices M₀.graph).Finite :=
      (Set.toFinite V(M₀.graph)).subset fun z hz ↦ vertexSet_deleteDangling_subset hz.1
    have hAB : A.val = B := by
      have := mem_chainEnds_of_inc hfin hE hkc hAe (dart_mem_core (e k)).2
      rw [hB.2.2.2] at this
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self]
        at this
      exact this
    have hck : chain M₀.graph (e k).val.val = chain M₀.graph e₀.val := chain_eq_of_mem hkc
    have hloopk : (combinatorialType M₀.graph).IsLink (chain M₀.graph (e k).val.val)
        A.val A.val := by rw [hck, hAB]; exact hB
    have hkj : k ≠ j := fun h' ↦ hjI (h' ▸ hkI)
    obtain ⟨i, hi⟩ := hdart σ k
    have hic : (e i).val.val ∈ chain M₀.graph (e k).val.val := by
      have := σ.prop.2.2 (D k)
      rw [hi] at this
      change chain M₀.graph (e i).val.val = chain M₀.graph (e k).val.val at this
      rw [← this]
      exact mem_chain_self (dart_mem_core _).1
    rcases eq_or_eq_of_mem_chain e hkj hloopk (hck ▸ hjc) hic with h' | h'
    · -- `σ` fixes the dart `e k`, hence the whole chain
      rw [h'] at hi
      set τ := labelIso σ
      have hτA := graphVertex_eq_of_xMap_mem hg2 hV (xMap_labelIso_mem σ) hAe
      have hτk : τ.graphEdge (e k).val.val = (e k).val.val := by
        have h1 := autX.graphEdge_iso ⟨σ.val, labelAut_le_autX M₀ σ.prop⟩ (D k)
        change τ.graphEdge (e k).val.val = _ at h1
        rw [h1, hi]
      obtain ⟨w, hw⟩ := (dart_mem_core (e k)).2
      have hw' := τ.isLink_deleteDangling hw
      rw [hτk, hτA] at hw'
      have hfix := eq_of_mem_chain_of_fix (G := M₀.graph) τ.graphEdge_bijective.1
        (fun _ _ _ h'' ↦ τ.isLink_deleteDangling h'') (mem_chain_self (dart_mem_core (e k)).1)
        hτk hw hτA (hw.right_unique hw').symm (hck ▸ mem_chain_self e₀.prop)
      refine he (Subtype.ext ?_)
      have h1 := autX.graphEdge_iso ⟨σ.val, labelAut_le_autX M₀ σ.prop⟩ e₀
      change τ.graphEdge e₀.val = _ at h1
      exact h1.symm.trans hfix
    · rw [h'] at hi
      exact hjI ((hσs k j (congrArg Subtype.val hi)).mp hkI)
  -- the swap of the loop lifts
  obtain ⟨τ, hτx, hτb⟩ := exists_swap_sameBranchVia_of_isLoopAt N F hN hgN (Ne.symm he)
    (htrans e₀ B hB hstr) he'
  have hρ : ((1 : Equiv.Perm E(T.contract {t.val})), Equiv.swap e₀ e₀') ∈ labelAut M₀ := by
    refine ⟨⟨τ, hτx⟩, rfl, fun c ↦ ?_⟩
    change chain M₀.graph (Equiv.swap e₀ e₀' c).val = chain M₀.graph c.val
    by_cases h1 : c = e₀
    · rw [h1, Equiv.swap_apply_left]
      exact chain_eq_of_mem he'
    by_cases h2 : c = e₀'
    · rw [h2, Equiv.swap_apply_right]
      exact (chain_eq_of_mem he').symm
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  set ρ : labelAut M₀ := ⟨_, hρ⟩ with hρdef
  have hPρ : N.SameBranchVia ((labelIso ρ).trans F) N F := by
    refine hτb.of_xMap_eq hgN (xMap_trans_eq ?_ F) rfl
    rw [hτx, labelIso, autX.xMap_iso]
  have hρσ : ∀ c, (ρ * σ).val.2 c = Equiv.swap e₀ e₀' (σ.val.2 c) := fun _ ↦ rfl
  have hlt : (Finset.univ.filter fun c ↦ (ρ * σ).val.2 c ≠ c).card < n := by
    rw [← hn]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c hc ↦ ?_).mpr ⟨e₀, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hρσ] at hc ⊢
      intro hfix
      refine hc ?_
      have hce : c ≠ e₀ := fun h' ↦ he (by subst h'; exact hfix)
      have hce' : c ≠ e₀' := fun h' ↦ he (σ.val.2.injective (by rw [← h', hfix]; exact h'))
      rw [hfix, Equiv.swap_apply_of_ne_of_ne hce hce']
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact he
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hρσ, ← he₀'def,
        Equiv.swap_apply_right, ne_eq, not_true_eq_false, not_false_eq_true]
  -- `ρ * σ` still keeps the sides
  have hσs' : ∀ k j, ((ρ * σ).val.2 (D k)).val = (e j).val.val → (k ∈ I ↔ j ∈ I) := by
    intro k j hkj
    have hkj' : (ρ * σ).val.2 (D k) = D j := Subtype.ext hkj
    rw [hρσ] at hkj'
    obtain ⟨i, hi⟩ := hdart σ k
    rw [hi] at hkj'
    have hki := hσs k i (congrArg Subtype.val hi)
    by_cases h1 : D i = e₀
    · rw [h1, Equiv.swap_apply_left] at hkj'
      have hij := hσs i j (by rw [h1]; exact congrArg Subtype.val hkj')
      exact hki.trans hij
    by_cases h2 : D i = e₀'
    · rw [h2, Equiv.swap_apply_right] at hkj'
      have : D k = e₀ := σ.val.2.injective (hi.trans h2)
      rw [hDinj j k (hkj'.symm.trans this.symm)]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hkj'
    rw [← hDinj i j hkj']
    exact hki
  have hP' := ih _ hlt (ρ * σ) hσs' rfl
  have hρρ : ρ * ρ = 1 :=
    Subtype.ext (Prod.ext (mul_one (1 : Equiv.Perm E(T.contract {t.val})))
      (Equiv.swap_mul_self e₀ e₀'))
  have hσeq : ρ * (ρ * σ) = σ := by rw [← mul_assoc, hρρ, one_mul]
  rw [← hσeq]
  exact hmul ρ (ρ * σ) hPρ hP'

end Fix

end NWallBranchInternal

section LoopWall

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

open NWallBranchInternal TWallInternal in
/-- P2b (Var26 §5.1) at an N-wall, from `H₀` alone: if two edges `e a ≠ e b` at the 4-valent vertex
`A` lie on one chain of `G₀` (a loop of `H₀` at `A`), each member of Type `s` carries the same
labelled datum as a member of Type `typeSwap a b s`. The automorphism comes from a member `N'` of
the Type that keeps the loop: the loop is a loop of `H(N')` (`isLoopAt_chain_edgeOver_of_split`,
through `H(N') / h₁ ≅ H₀`), and `N'`'s sheet swap induces it
(`exists_swap_sameBranchVia_of_isLoopAt`). This settles, at N-walls, the case left open in
`DV19.GluingDatum.loopWall_sameBranch`, whose leaf-edge hypotheses it does not need. -/
theorem loopWall_sameBranch_of_chain (L : M.Labelling m m) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hg3 : 3 ≤ g) (A : V(M₀.graph)) (hA : M₀.graph.ndDegree A.val = 4)
    (e : Fin 4 ≃ M₀.graph.ndEdges A.val) {n : ℕ} {N : Fin 3 → Fin n → CompatibleMember L M₀}
    {f : ∀ s q, M₀.Iso (N s q).limit}
    (hs : IsStarList g L M₀ (fun p : Fin (3 * n) ↦
        N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (fun p ↦ f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))
    (hsplit : ∀ s q, (N s q).HasSplitVia (f s q) A {e 0, e s.succ}) {a b : Fin 4} (hab : a ≠ b)
    (hch : chain M₀.graph (e a).val.val = chain M₀.graph (e b).val.val) :
    ∀ s q, ∃ q', (N s q).SameBranch (N (typeSwap a b s) q') := by
  classical
  intro s q
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hg2₀ : 2 ≤ M₀.graph.genus := by rw [hg]; exact hM.two_le_genus
  have hV := two_lt_encard_vertexSet_of_nWall hM hg hH hg3
  -- the loop of `H₀` at `A`
  have hAe := mem_essentialVertices_of_ndDegree hA (e a)
  have hbch : (e b).val.val ∈ chain M₀.graph (e a).val.val :=
    hch ▸ mem_chain_self (dart_mem_core (e b)).1
  have hinj : ∀ i j : Fin 4, (e i).val.val = (e j).val.val → i = j := fun i j h' ↦
    e.injective (Subtype.ext (Subtype.ext h'))
  have hloop := isLink_chain_self_of_inc M₀.connected_graph hg2₀ hAe
    (fun h' ↦ hab (hinj _ _ h')) (dart_mem_core (e a)).2 (dart_mem_core (e b)).2 hbch
  -- a member of the Type that keeps the loop
  set s₀ := splitIdx {a, b}
  have hsp : (N s₀ q).HasSplitVia (f s₀ q) A (e '' ↑({a, b} : Finset (Fin 4))) := by
    rcases image_eq_or_compl_eq_of_card_eq_two e {a, b} (Finset.card_pair hab) with h' | h'
    · rw [h']
      exact hsplit s₀ q
    · rw [← CompatibleMember.hasSplitVia_compl_iff, h']
      exact hsplit s₀ q
  have hfd : (N s₀ q).datum.IsFD g := by
    have key : ∀ x : Fin 3 × Fin n, x = (s₀, q) → (N x.1 x.2).datum.IsFD g →
        (N s₀ q).datum.IsFD g := by
      rintro _ rfl h'
      exact h'
    exact key _ (Equiv.symm_apply_apply _ _) (hs.2.1 (finProdFinEquiv (s₀, q)))
  have hP : (N s₀ q).datum.InPStar g M₀ :=
    InCStar.inPStar ⟨hfd, (N s₀ q).edge, (N s₀ q).limit, (N s₀ q).isLimit, ⟨(f s₀ q).symm⟩⟩
  have hgN := (N s₀ q).genus_limit hM hg hP (f s₀ q)
  -- the loop is a loop of `H(N s₀ q)`, and its sheet swap
  set Ea : E(M₀.graph.deleteDangling) := ⟨(e a).val.val, (dart_mem_core _).1⟩
  set Eb : E(M₀.graph.deleteDangling) := ⟨(e b).val.val, (dart_mem_core _).1⟩
  have hEab : Ea ≠ Eb := fun h' ↦
    hab (hinj _ _ (congrArg (fun x : E(M₀.graph.deleteDangling) ↦ x.val) h'))
  have hlN := isLoopAt_chain_edgeOver_of_split hM hg hH hA hP hsp (e := Ea) hloop (by
    rintro ⟨-, z, hz, hzc⟩
    obtain ⟨k, rfl⟩ := e.surjective z
    exact hz (Set.mem_image_of_mem e (by
      rcases eq_or_eq_of_mem_chain e hab hloop hbch hzc with rfl | rfl <;> simp)))
  obtain ⟨τ, hτx, -⟩ := exists_swap_sameBranchVia_of_isLoopAt (N s₀ q) (f s₀ q) hfd hgN hEab hlN
    hbch
  have hτl : τ.xMap ∈ labelAut M₀ := by
    refine ⟨⟨τ, rfl⟩, by rw [hτx], fun c ↦ ?_⟩
    rw [hτx]
    change chain M₀.graph (Equiv.swap Ea Eb c).val = chain M₀.graph c.val
    by_cases h1 : c = Ea
    · rw [h1, Equiv.swap_apply_left]
      exact hch.symm
    by_cases h2 : c = Eb
    · rw [h2, Equiv.swap_apply_right]
      exact hch
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hτA : τ.graphVertex A.val = A.val := graphVertex_eq_of_xMap_mem hg2₀ hV hτl hAe
  refine LoopWallInternal.sameBranch_typeSwap_of_iso L huv hM h hg hH A hA e hs hsplit τ hτl hτA
    (fun k ↦ Subtype.ext (Subtype.ext ?_)) s q
  rw [Iso.coe_ndEdgesEquiv]
  have hk : τ.graphEdge (e k).val.val =
      (Equiv.swap Ea Eb ⟨(e k).val.val, (dart_mem_core _).1⟩).val := by
    have := congrArg (fun p : Equiv.Perm E(T.contract {t.val}) ×
      Equiv.Perm E(M₀.graph.deleteDangling) ↦ (p.2 ⟨(e k).val.val, (dart_mem_core _).1⟩).val) hτx
    exact this
  rw [hk]
  by_cases h1 : k = a
  · subst h1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  by_cases h2 : k = b
  · subst h2
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  have hka : (⟨(e k).val.val, (dart_mem_core _).1⟩ : E(M₀.graph.deleteDangling)) ≠ Ea :=
    fun h' ↦ h1 (hinj _ _ (congrArg (fun x : E(M₀.graph.deleteDangling) ↦ x.val) h'))
  have hkb : (⟨(e k).val.val, (dart_mem_core _).1⟩ : E(M₀.graph.deleteDangling)) ≠ Eb :=
    fun h' ↦ h2 (hinj _ _ (congrArg (fun x : E(M₀.graph.deleteDangling) ↦ x.val) h'))
  rw [Equiv.swap_apply_of_ne_of_ne hka hkb, Equiv.swap_apply_of_ne_of_ne h1 h2]

open NWallBranchInternal TWallInternal in
open scoped Classical in
/-- P2 (Var26 §5.1, Rem. 4.6) at an N-wall: within one Type of the star list of
`star_nontrivalent`, members that carry the same labelled datum are equal; the marked points of a
Type are its branches. S1 gives a label-fixing `σ` with `σ · [N_{s,q}] = [N_{s,q'}]`. If `σ` keeps
the two sides of the split of Type `s`, it fixes the branch (`sameBranchVia_of_side`, its loops
lifting by `isLoopAt_chain_edgeOver_of_split`), and the star list lists each branch once.
Otherwise it swaps two darts `e k`, `e j` on opposite sides, which lie on the one loop of `H₀` at
`A`, and fixes the other two; then the Type of `σ · [N_{s,q}]` is `typeSwap k j s ≠ s`, while that
of `[N_{s,q'}]` is `s`. -/
theorem star_nontrivalent_eq_of_sameBranch (L : M.Labelling m m) {u v : V(T)}
    (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hg3 : 3 ≤ g) (A : V(M₀.graph)) (hA : M₀.graph.ndDegree A.val = 4)
    (e : Fin 4 ≃ M₀.graph.ndEdges A.val) {n : ℕ} {N : Fin 3 → Fin n → CompatibleMember L M₀}
    {f : ∀ s q, M₀.Iso (N s q).limit}
    (hs : IsStarList g L M₀ (fun p : Fin (3 * n) ↦
        N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (fun p ↦ f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))
    (hsplit : ∀ s q, (N s q).HasSplitVia (f s q) A {e 0, e s.succ}) (s : Fin 3) {q q' : Fin n}
    (hq : (N s q).SameBranch (N s q')) : q = q' := by
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hgM : 2 ≤ M.graph.genus := hM.two_le_genus
  have hg2₀ : 2 ≤ M₀.graph.genus := by rw [hg]; exact hgM
  have hV := two_lt_encard_vertexSet_of_nWall hM hg hH hg3
  have hAe := mem_essentialVertices_of_ndDegree hA (e 0)
  -- the list, member by member
  have hc : ∀ s q, CompatibleVia L (N s q).labelling (f s q) := fun s q ↦ by
    have := hs.1 (finProdFinEquiv (s, q))
    beta_reduce at this
    rwa [Equiv.symm_apply_apply] at this
  have hfd : ∀ s q, (N s q).datum.IsFD g := fun s q ↦ by
    have key : ∀ x : Fin 3 × Fin n, x = (s, q) → (N x.1 x.2).datum.IsFD g →
        (N s q).datum.IsFD g := by
      rintro _ rfl h'
      exact h'
    exact key _ (Equiv.symm_apply_apply _ _) (hs.2.1 (finProdFinEquiv (s, q)))
  have hP : ∀ s q, (N s q).datum.InPStar g M₀ := fun s q ↦
    InCStar.inPStar ⟨hfd s q, (N s q).edge, (N s q).limit, (N s q).isLimit, ⟨(f s q).symm⟩⟩
  have hgen : ∀ s q, (N s q).limit.graph.genus = (N s q).datum.graph.genus := fun s q ↦
    (N s q).genus_limit hM hg (hP s q) (f s q)
  have hdist : ∀ q₁ q₂, (N s q₁).SameBranchVia (f s q₁) (N s q₂) (f s q₂) → q₁ = q₂ := by
    intro q₁ q₂ hb
    have key : ∀ x y : Fin 3 × Fin n, x = (s, q₁) → y = (s, q₂) →
        (N x.1 x.2).SameBranchVia (f x.1 x.2) (N y.1 y.2) (f y.1 y.2) →
        finProdFinEquiv x = finProdFinEquiv y := by
      rintro _ _ rfl rfl hb'
      have := hs.2.2.1 (finProdFinEquiv (s, q₁)) (finProdFinEquiv (s, q₂))
      beta_reduce at this
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
      exact this hb'
    have := finProdFinEquiv.injective (key _ _ rfl rfl hb)
    exact (Prod.mk.inj this).2
  -- S1
  let rep : Fin 3 → Fin n → BranchRep L M₀ := fun s q ↦ ⟨⟨N s q, f s q⟩, hc s q, hgen s q⟩
  obtain ⟨σ, hσ⟩ := (sameBranch_iff_exists_labelAut h hg hgM (rep s q) (rep s q')).mp hq
  change (N s q).SameBranchVia ((labelIso σ⁻¹).trans (f s q)) (N s q') (f s q') at hσ
  set I : Finset (Fin 4) := {0, s.succ}
  have hmemI : ∀ x : M₀.graph.ndEdges A.val,
      x ∈ ({e 0, e s.succ} : Set (M₀.graph.ndEdges A.val)) ↔ e.symm x ∈ I := fun x ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, I, Finset.mem_insert,
      Finset.mem_singleton, Equiv.symm_apply_eq]
  set D : Fin 4 → E(M₀.graph.deleteDangling) := fun k ↦ ⟨(e k).val.val, (dart_mem_core _).1⟩
  by_cases hside : ∀ k j, ((σ⁻¹).val.2 (D k)).val = (e j).val.val → (k ∈ I ↔ j ∈ I)
  · -- `σ⁻¹` keeps the sides: it fixes the branch
    have hfix := sameBranchVia_of_side hg2₀ hV hA e (N s q) (f s q) (hfd s q) (hgen s q) I
      (fun e₀ B hB hstr ↦ isLoopAt_chain_edgeOver_of_split hM hg hH hA (hP s q) (hsplit s q) hB
        (by
          rintro ⟨⟨x, hx, hxc⟩, z, hz, hzc⟩
          refine hstr ⟨⟨e.symm x, (hmemI x).mp hx, ?_⟩, e.symm z, fun h' ↦ hz ((hmemI z).mpr h'),
            ?_⟩
          · rwa [Equiv.apply_symm_apply]
          · rwa [Equiv.apply_symm_apply])) σ⁻¹ hside
    exact hdist q q' ((hfix.symm (hgen s q) (hgen s q)).trans hσ)
  -- otherwise `σ⁻¹` swaps two darts on opposite sides
  exfalso
  simp only [not_forall] at hside
  obtain ⟨k, j, hkj, hkjI⟩ := hside
  set ψ := labelIso σ⁻¹
  have hψl := xMap_labelIso_mem σ⁻¹
  have hψA := graphVertex_eq_of_xMap_mem hg2₀ hV hψl hAe
  have hψD : ∀ l, ψ.graphEdge (e l).val.val = ((σ⁻¹).val.2 (D l)).val := fun l ↦
    autX.graphEdge_iso ⟨(σ⁻¹).val, labelAut_le_autX M₀ (σ⁻¹).prop⟩ (D l)
  have hkj' : k ≠ j := fun h' ↦ hkjI (by rw [h'])
  have hDinj : ∀ i l, (e i).val.val = (e l).val.val → i = l := fun i l h' ↦
    e.injective (Subtype.ext (Subtype.ext h'))
  -- a moved dart lies on the loop at `A`
  have hloopOf : ∀ l, ((σ⁻¹).val.2 (D l)) ≠ D l →
      (combinatorialType M₀.graph).IsLink (chain M₀.graph (e l).val.val) A.val A.val := by
    intro l hl
    obtain ⟨B, hB⟩ := labelAut_isLoopAt_of_ne hg2₀ hV σ⁻¹ hl
    have hfin : (chain M₀.graph (e l).val.val).Finite :=
      (Set.toFinite E(M₀.graph)).subset (chain_subset_edgeSet _)
    have hE : (essentialVertices M₀.graph).Finite :=
      (Set.toFinite V(M₀.graph)).subset fun z hz ↦ vertexSet_deleteDangling_subset hz.1
    have := mem_chainEnds_of_inc hfin hE (mem_chain_self (dart_mem_core (e l)).1) hAe
      (dart_mem_core (e l)).2
    change A.val ∈ chainEnds M₀.graph (chain M₀.graph (D l).val) at this
    rw [hB.2.2.2] at this
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self]
      at this
    subst this
    exact hB
  have hk : (σ⁻¹).val.2 (D k) = D j := Subtype.ext hkj
  have hloopk := hloopOf k (by rw [hk]; exact fun h' ↦ hkj' (hDinj _ _
    (congrArg (fun x : E(M₀.graph.deleteDangling) ↦ x.val) h').symm))
  have hjc : (e j).val.val ∈ chain M₀.graph (e k).val.val := by
    have := (σ⁻¹).prop.2.2 (D k)
    rw [hk] at this
    rw [← this]
    exact mem_chain_self (dart_mem_core _).1
  -- the action on the darts is the transposition of `k` and `j`
  have hψe : ∀ l, ψ.ndEdgesEquiv hψA (e l) = e (Equiv.swap k j l) := by
    intro l
    refine Subtype.ext (Subtype.ext ?_)
    rw [Iso.coe_ndEdgesEquiv, hψD]
    obtain ⟨i, hi⟩ := exists_graphEdge_eq_dart e ψ hψA l
    rw [hψD] at hi
    have hic : (e i).val.val ∈ chain M₀.graph (e l).val.val := by
      have := (σ⁻¹).prop.2.2 (D l)
      rw [← this, hi]
      exact mem_chain_self (dart_mem_core _).1
    by_cases h1 : l = k
    · rw [h1, Equiv.swap_apply_left, hk]
    by_cases h2 : l = j
    · rw [h2, Equiv.swap_apply_right]
      rw [h2] at hi hic
      rw [chain_eq_of_mem hjc] at hic
      rcases eq_or_eq_of_mem_chain e hkj' hloopk hjc hic with h' | h'
      · rw [hi, h']
      · exfalso
        rw [h'] at hi
        have : (σ⁻¹).val.2 (D j) = (σ⁻¹).val.2 (D k) := by rw [hk]; exact Subtype.ext hi
        exact hkj' (hDinj _ _ (congrArg (fun x : E(M₀.graph.deleteDangling) ↦ x.val)
          ((σ⁻¹).val.2.injective this)).symm)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    by_contra hne
    have hmoved : (σ⁻¹).val.2 (D l) ≠ D l := fun h' ↦ hne (by rw [h'])
    have hloopl := hloopOf l hmoved
    have hl : (e l).val.val ∈ chain M₀.graph (e k).val.val := by
      rw [chain_eq_of_isLink_self hg2₀ hV e hloopk hloopl]
      exact mem_chain_self (dart_mem_core _).1
    rcases eq_or_eq_of_mem_chain e hkj' hloopk hjc hl with h' | h'
    · exact h1 h'
    · exact h2 h'
  -- the Type of `σ⁻¹ · [N_{s,q}]` is `typeSwap k j s`, and also `s`
  have hc₁ : CompatibleVia L (N s q).labelling (ψ.trans (f s q)) :=
    CompatibleVia.trans_of_self h hg hgM (compatibleVia_of_xMap_mem_labelAut h hg L hψl) (hc s q)
  have hsp₁ := LoopWallInternal.hasSplitVia_trans_typeSwap e (hsplit s q) ψ hψA hψe
  have hsp₂ := LoopWallInternal.hasSplitVia_of_sameBranchVia huv hM h hg hH hA e (hP s q')
    (hP s q) (hc s q') hc₁ (hsplit s q') (hσ.symm (hgen s q) (hgen s q'))
  obtain ⟨s₁, -, hu⟩ := CompatibleMember.existsUnique_hasSplitVia hM h hg hH A hA e (N s q)
    (hP s q) (ψ.trans (f s q))
  have hts : typeSwap k j s = s := (hu _ hsp₁).trans (hu _ hsp₂).symm
  exact hkjI ((typeSwap_eq_self_iff hkj' s).mp hts)

end LoopWall

namespace NWallBranchInternal

/-- The statement of `eq_or_typeSwap_of_agree` for a map `r : Fin 4 → Fin 4`, checked by
`decide`. -/
def AgreeTypeSwap (r : Fin 4 → Fin 4) (s s' : Fin 3) (S' : Finset (Fin 4)) : Prop :=
  (∀ i j k, r i = r j → r j = r k → i = j ∨ j = k ∨ i = k) →
  (S' = {0, s'.succ} ∨ S'ᶜ = {0, s'.succ}) →
  (∀ k, (∃ i ∈ ({0, s.succ} : Finset (Fin 4)), r i = r k) ↔ ∃ i ∈ S', r i = r k) →
  (∀ k, (∃ i ∉ ({0, s.succ} : Finset (Fin 4)), r i = r k) ↔ ∃ i ∉ S', r i = r k) →
  s' = s ∨ ∃ a b, a ≠ b ∧ r a = r b ∧ s' = typeSwap a b s

set_option synthInstance.maxHeartbeats 400000 in
-- The instance search unfolds five nested decidable propositions; the default limits are too
-- small for it.
set_option synthInstance.maxSize 1024 in
instance (r : Fin 4 → Fin 4) (s s' : Fin 3) (S' : Finset (Fin 4)) :
    Decidable (AgreeTypeSwap r s s' S') := by
  unfold AgreeTypeSwap
  infer_instance

theorem agreeTypeSwap : ∀ r s s' S', AgreeTypeSwap r s s' S' := by
  decide +kernel

/-- The first index with the same value. -/
noncomputable def firstIdx {γ : Type*} (ch : Fin 4 → γ) (i : Fin 4) : Fin 4 :=
  open Classical in
  if ch 0 = ch i then 0 else if ch 1 = ch i then 1 else if ch 2 = ch i then 2 else 3

theorem firstIdx_eq_iff {γ : Type*} (ch : Fin 4 → γ) (i j : Fin 4) :
    firstIdx ch i = firstIdx ch j ↔ ch i = ch j := by
  classical
  have hself : ∀ i, ch (firstIdx ch i) = ch i := by
    intro i
    unfold firstIdx
    split_ifs with h0 h1 h2
    · exact h0
    · exact h1
    · exact h2
    · fin_cases i
      · exact absurd rfl h0
      · exact absurd rfl h1
      · exact absurd rfl h2
      · rfl
  refine ⟨fun h ↦ by rw [← hself i, h, hself j], fun h ↦ ?_⟩
  unfold firstIdx
  simp only [h]

end NWallBranchInternal

open NWallBranchInternal in
/-- Four darts, three Types. Let `ch` give the chain of each dart at `A`, with at most two darts
per chain, and let the split `S'` (of Type `s'`) meet exactly the chains met by `{0, s + 1}`, and
its complement exactly those met by the complement. Then `s' = s`, or two darts `a ≠ b` on one
chain are split by `{0, s + 1}` and `s' = typeSwap a b s`. -/
theorem eq_or_typeSwap_of_agree {γ : Type*} (ch : Fin 4 → γ)
    (hch : ∀ i j k, ch i = ch j → ch j = ch k → i = j ∨ j = k ∨ i = k)
    {s s' : Fin 3} {S' : Finset (Fin 4)} (hS' : S' = {0, s'.succ} ∨ S'ᶜ = {0, s'.succ})
    (hin : ∀ c, (∃ i ∈ ({0, s.succ} : Finset (Fin 4)), ch i = c) ↔ ∃ i ∈ S', ch i = c)
    (hout : ∀ c, (∃ i ∉ ({0, s.succ} : Finset (Fin 4)), ch i = c) ↔ ∃ i ∉ S', ch i = c) :
    s' = s ∨ ∃ a b, a ≠ b ∧ ch a = ch b ∧ s' = typeSwap a b s := by
  have hr := firstIdx_eq_iff ch
  rcases agreeTypeSwap (firstIdx ch) s s' S'
      (fun i j k h₁ h₂ ↦ hch i j k ((hr i j).mp h₁) ((hr j k).mp h₂)) hS'
      (fun k ↦ by simpa only [hr] using hin (ch k))
      (fun k ↦ by simpa only [hr] using hout (ch k)) with h | ⟨a, b, hab, h₁, h₂⟩
  · exact .inl h
  · exact .inr ⟨a, b, hab, (hr a b).mp h₁, h₂⟩


end GluingDatum

end DV19
