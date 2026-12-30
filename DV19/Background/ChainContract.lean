/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.CombinatorialType
public import DV19.Background.DanglingContract
public import DV19.Background.DanglingIso
public import DV19.ForMathlib.Graph.DegreeSum

/-!
# Chains under contraction

DV19, §5.2. Let `G` be a finite connected loopless graph and `S` a set of edges such that every
cycle of `G` leaves `S` (`Graph.CyclesLeave`, which holds when contracting `S` keeps the genus) and
`G / S` is loopless. Then the chains of `G / S` (the edges of its combinatorial type) are the chains
of `G` with the edges of `S` removed: `chain (G / S) e = chain G e \ S` for every non-dangling edge
`e ∉ S` (`DV19.chain_contract`). This is what the paper uses when it compares the edge-length maps
of `M` and of its limit `M₀` (Lemmas 69–71).

The proof works fibre by fibre. The non-dangling vertices of `G` over a vertex `X` of `G / S` span
a tree (`Graph.isTree_induce_coreFiber`): they are joined through non-dangling edges of `S`
(a dangling edge between two of them would put one on its tree side), and a cycle among them would
lie in `S`. So the valency of `X` in the core of `G / S` is `∑ (val w - 2) + 2` over those vertices
(`Graph.sum_degree_add_two_of_isTree`). It is `2` exactly when every one of them is divalent, and
then the chain of `G` runs through the fibre. Conversely, a chain of `G` that enters the fibre and
leaves it again runs through divalent vertices only, and the same count shows that then the whole
fibre is divalent (`Graph.degree_deleteDangling_contract_eq_two`).

## Main statements

* `Graph.eq_or_reachable_restrict_of_mk_eq_mk`, `Graph.reachable_induce_of_mk_eq_mk`: the fibres.
* `DV19.chain_contract`: `chain (G / S) e = chain G e \ S`.
-/

@[expose] public section

open Graph
open scoped Finset

namespace Graph

variable {α β : Type*} {G : Graph α β} {S : Set β}

instance [Finite V(G)] : Finite V(G.contract S) := by
  rw [vertexSet_contract]
  infer_instance

instance [Finite E(G)] : Finite E(G.contract S) := by
  rw [edgeSet_contract]
  infer_instance

theorem induce_le_induce {X Y : Set α} (h : X ⊆ Y) : G.induce X ≤ G.induce Y :=
  ⟨h, fun _ _ _ hl ↦ ⟨hl.1, h hl.2.1, h hl.2.2⟩⟩

theorem deleteDangling_inc_iff {e : β} {x : α} :
    G.deleteDangling.Inc e x ↔ G.Inc e x ∧ ¬ G.IsDanglingEdge e := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨h, he⟩ ↦ h.deleteDangling he⟩
  obtain ⟨hl, he, -, -⟩ := deleteDangling_isLink.mp hy
  exact ⟨hl.inc_left, he⟩

/-! ### The fibres of `G / S` -/

/-- Two vertices identified in `G / S` are equal or joined through edges of `S`. -/
theorem eq_or_reachable_restrict_of_mk_eq_mk {a b : α}
    (h : Quot.mk (G.ContractLink S) a = Quot.mk _ b) : a = b ∨ (G.restrict S).Reachable a b := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel x y hxy =>
    obtain ⟨e, he, hl⟩ := hxy
    exact .inr (IsLink.reachable (G := G.restrict S) ⟨he, hl⟩)
  | refl => exact .inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | h
    exacts [.inl rfl, .inr h.symm]
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · exact ih₂
    rcases ih₂ with rfl | h₂
    exacts [.inr h₁, .inr (h₁.trans h₂)]

/-- Vertices joined through edges of `S` are identified in `G / S`. -/
theorem mk_eq_mk_of_reachable_restrict {a b : α} (h : (G.restrict S).Reachable a b) :
    Quot.mk (G.ContractLink S) a = Quot.mk _ b := by
  refine (h.mem_of_forall_isLink (S := {w | Quot.mk (G.ContractLink S) w = Quot.mk _ a}) rfl
    fun e u v huv hu ↦ ?_).symm
  obtain ⟨he, hl⟩ := huv
  exact (mk_eq_mk_of_isLink he hl).symm.trans hu

/-- A dangling edge `g` has an end `c` whose side is dangling: every vertex reachable from `c` in
`G - g` is a dangling vertex. -/
theorem IsDanglingEdge.exists_forall_reachable [Finite V(G)] (hG : G.Connected) {g : β}
    (hg : G.IsDanglingEdge g) : ∃ c z, G.IsLink g c z ∧
      ∀ y, (G.deleteEdges {g}).Reachable c y → G.IsDanglingVertex y := by
  obtain ⟨c, z, K, hcz, hK, hc, -⟩ := hg.exists_isTree hG
  refine ⟨c, z, hcz, fun y hy ↦ isDanglingVertex_of_mem_vertexSet_isTree hG hg hcz hK ?_⟩
  rw [ConnectedComponent.eq_connectedComponentOf hc]
  exact (mem_vertexSet_connectedComponentOf_iff _).mpr hy

/-- A walk avoiding `g` gives reachability in `G - g`. -/
theorem reachable_deleteEdges_of_walk {H : Graph α β} (hHG : H ≤ G) {g : β} {x y : α}
    (p : H.Walk x y) (hx : x ∈ V(G)) (hp : g ∉ p.edges) : (G.deleteEdges {g}).Reachable x y := by
  have hE : ∀ e ∈ (p.mapLe hHG).edges, e ∈ E(G.deleteEdges {g}) := fun e he ↦ by
    rw [Walk.edges_mapLe_eq_edges] at he
    refine ⟨(p.mapLe hHG).edges_subset_edgeSet (by rwa [Walk.edges_mapLe_eq_edges]), ?_⟩
    rintro rfl
    exact hp he
  exact ((p.mapLe hHG).transfer deleteEdges_le hE).reachable hx

/-- A path through edges of `S` between two non-dangling vertices uses non-dangling edges only: at a
dangling edge, one of the two parts of the path would join an end of its dangling side to an end of
the path. -/
theorem not_isDanglingEdge_of_mem_edges_of_isPath [Finite V(G)] (hG : G.Connected) {a b : α}
    (ha : ¬ G.IsDanglingVertex a) (hb : ¬ G.IsDanglingVertex b) {p : (G.restrict S).Walk a b}
    (hp : p.IsPath) {g : β} (hg : g ∈ p.edges) : ¬ G.IsDanglingEdge g := by
  intro hgd
  obtain ⟨c, z, hcz, hc⟩ := hgd.exists_forall_reachable hG
  obtain ⟨u, v, huv, q, r, rfl⟩ := Walk.mem_edges_iff_exists_append.mp hg
  have hnd := (Walk.isTrail_def _).mp hp.isTrail
  rw [Walk.edges_append, Walk.edges_cons] at hnd
  have hq : g ∉ q.edges := fun h ↦ (List.nodup_append.mp hnd).2.2 g h g List.mem_cons_self rfl
  have hr : g ∉ r.edges := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  rcases huv.2.eq_and_eq_or_eq_and_eq hcz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ha (hc a ?_)
    exact reachable_deleteEdges_of_walk restrict_le q.reverse huv.2.left_mem
      (by rwa [Walk.edges_reverse, List.mem_reverse])
  · exact hb (hc b (reachable_deleteEdges_of_walk restrict_le r huv.2.right_mem hr))

/-- The non-dangling vertices of `G` over the vertex `[a]` of `G / S`. -/
def coreFiber (G : Graph α β) (S : Set β) (a : α) : Set α :=
  {w | w ∈ V(G.deleteDangling) ∧ Quot.mk (G.ContractLink S) w = Quot.mk _ a}

theorem mem_coreFiber {a w : α} :
    w ∈ G.coreFiber S a ↔ w ∈ V(G.deleteDangling) ∧ Quot.mk (G.ContractLink S) w = Quot.mk _ a :=
  Iff.rfl

/-- The non-dangling vertices over a vertex of `G / S` are joined, inside the core of `G`, through
edges of `S` between them. -/
theorem reachable_induce_of_mk_eq_mk [Finite V(G)] (hG : G.Connected) {a b : α}
    (ha : a ∈ V(G.deleteDangling)) (hb : b ∈ V(G.deleteDangling))
    (h : Quot.mk (G.ContractLink S) a = Quot.mk _ b) :
    (G.deleteDangling.induce (G.coreFiber S a)).Reachable a b := by
  have haC : a ∈ G.coreFiber S a := ⟨ha, rfl⟩
  rcases eq_or_reachable_restrict_of_mk_eq_mk h with rfl | hr
  · exact Reachable.refl haC
  simp only [vertexSet_deleteDangling, Set.mem_sdiff, Set.mem_ofPred_eq] at ha hb
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hnd : ∀ g ∈ p.edges, ¬ G.IsDanglingEdge g := fun g hg ↦
    not_isDanglingEdge_of_mem_edges_of_isPath hG ha.2 hb.2 hp hg
  clear hp hb h
  -- walk along `p`
  suffices key : ∀ x, x ∈ G.coreFiber S a → ∀ q : (G.restrict S).Walk x b,
      (∀ g ∈ q.edges, ¬ G.IsDanglingEdge g) →
      (G.deleteDangling.induce (G.coreFiber S a)).Reachable x b from key a haC p hnd
  clear hnd p hr
  intro x hx q
  induction q with
  | nil => exact fun _ ↦ Reachable.refl hx
  | @cons x y z e he q ih =>
    intro hq
    have heS : e ∈ S := he.1
    have hl : G.IsLink e x y := he.2
    have hne : ¬ G.IsDanglingEdge e := hq e (by simp)
    have hy : y ∈ G.coreFiber S a := by
      refine ⟨?_, (mk_eq_mk_of_isLink heS hl).symm.trans hx.2⟩
      simp only [vertexSet_deleteDangling, Set.mem_sdiff, Set.mem_ofPred_eq]
      exact ⟨hl.right_mem, fun hyd ↦ hne (hyd.2 e hl.inc_right)⟩
    have hxy : (G.deleteDangling.induce (G.coreFiber S a)).IsLink e x y :=
      ⟨deleteDangling_isLink.mpr ⟨hl, hne, fun hxd ↦ hne (hxd.2 e hl.inc_left),
        fun hyd ↦ hne (hyd.2 e hl.inc_right)⟩, hx, hy⟩
    exact hxy.reachable.trans (ih hy fun g hg ↦ hq g (by simp [hg]))

/-! ### The valency of a vertex of the core of `G / S` -/

/-- An edge outside `S` does not have both ends over one vertex of `G / S`, when `G / S` is
loopless. -/
theorem mk_ne_mk_of_isLink [(G.contract S).Loopless] {e : β} {x y : α} (h : G.IsLink e x y)
    (heS : e ∉ S) : Quot.mk (G.ContractLink S) x ≠ Quot.mk _ y := fun hxy ↦
  (G.contract S).not_isLoopAt e (Quot.mk _ x) (contract_isLink.mpr ⟨⟨x, y, h, rfl, hxy.symm⟩, heS⟩)

/-- The edges of the core of `G / S` at `[a]` are the non-dangling edges outside `S` with an end
over `[a]`. -/
theorem deleteDangling_contract_inc_iff [Finite V(G)] (hG : G.Connected) (hS : G.CyclesLeave S)
    {e : β} {a : α} :
    (G.contract S).deleteDangling.Inc e (Quot.mk _ a) ↔
      e ∉ S ∧ ¬ G.IsDanglingEdge e ∧
        ∃ w, G.Inc e w ∧ Quot.mk (G.ContractLink S) w = Quot.mk _ a := by
  rw [deleteDangling_inc_iff]
  constructor
  · rintro ⟨⟨Y, ⟨u, v, huv, hu, -⟩, heS⟩, hnd⟩
    exact ⟨heS, (isDanglingEdge_contract_iff hG hS heS).not.mp hnd, u, huv.inc_left, hu⟩
  · rintro ⟨heS, hnd, w, ⟨v, hwv⟩, hw⟩
    exact ⟨⟨Quot.mk _ v, ⟨w, v, hwv, hw, rfl⟩, heS⟩,
      (isDanglingEdge_contract_iff hG hS heS).not.mpr hnd⟩

theorem coreFiber_finite [Finite V(G)] (a : α) : (G.coreFiber S a).Finite := by
  refine (Set.toFinite V(G)).subset fun w hw ↦ ?_
  exact vertexSet_deleteDangling_subset hw.1

open scoped Classical in
/-- The valency of `[a]` in the core of `G / S` is the number of edges of the core of `G` with
exactly one end over `[a]`. -/
theorem degree_deleteDangling_contract [Finite V(G)] [G.Loopless] [(G.contract S).Loopless]
    [Fintype E(G.deleteDangling)] (hG : G.Connected) (hS : G.CyclesLeave S) {a : α}
    (W : Finset α) (hW : ↑W = G.coreFiber S a) :
    (G.contract S).deleteDangling.degree (Quot.mk _ a) =
      #{e : E(G.deleteDangling) | #{w ∈ W | G.deleteDangling.Inc e.val w} = 1} := by
  have : (G.contract S).deleteDangling.Loopless := Loopless.anti deleteDangling_le
  have : G.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  have hset : (G.contract S).deleteDangling.incidenceSet (Quot.mk _ a) =
      Subtype.val '' (({e : E(G.deleteDangling) |
        #{w ∈ W | G.deleteDangling.Inc e.val w} = 1} : Finset _) : Set E(G.deleteDangling)) := by
    ext e
    simp only [mem_incidenceSet, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    rw [deleteDangling_contract_inc_iff hG hS]
    constructor
    · rintro ⟨heS, hnd, w, ⟨y, hwy⟩, hw⟩
      have heK : e ∈ E(G.deleteDangling) := by
        rw [edgeSet_deleteDangling]
        exact ⟨hwy.edge_mem, hnd⟩
      refine ⟨heK, ?_⟩
      have hK : G.deleteDangling.IsLink e w y := deleteDangling_isLink.mpr
        ⟨hwy, hnd, fun h ↦ hnd (h.2 e hwy.inc_left), fun h ↦ hnd (h.2 e hwy.inc_right)⟩
      rw [card_filter_inc_eq_one_iff hK hK.ne]
      have hwW : w ∈ W := by
        rw [← Finset.mem_coe, hW]
        exact ⟨hK.left_mem, hw⟩
      have hyW : y ∉ W := by
        rw [← Finset.mem_coe, hW]
        exact fun hy ↦ mk_ne_mk_of_isLink hwy heS (hw.trans hy.2.symm)
      exact .inl ⟨hwW, hyW⟩
    · rintro ⟨heK, hc⟩
      obtain ⟨x, y, hK⟩ := exists_isLink_of_mem_edgeSet heK
      obtain ⟨hxy, hnd, -, -⟩ := deleteDangling_isLink.mp hK
      rw [card_filter_inc_eq_one_iff hK hK.ne, ← Finset.mem_coe, ← Finset.mem_coe, hW] at hc
      have heS : e ∉ S := fun heS ↦ by
        have hm := mk_eq_mk_of_isLink heS hxy
        rcases hc with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hy ⟨hK.right_mem, hm.symm.trans hx.2⟩
        · exact hx ⟨hK.left_mem, hm.trans hy.2⟩
      refine ⟨heS, hnd, ?_⟩
      rcases hc with ⟨hx, -⟩ | ⟨-, hy⟩
      exacts [⟨x, hxy.inc_left, hx.2⟩, ⟨y, hxy.inc_right, hy.2⟩]
  rw [degree_eq_incidenceCount, incidenceCount_def, hset,
    Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-- The non-dangling vertices over a vertex of `G / S`, and their edges in the core of `G`, form a
forest: a cycle among them would lie in `S`. -/
theorem isForest_induce_coreFiber [(G.contract S).Loopless] (hS : G.CyclesLeave S) (a : α) :
    (G.deleteDangling.induce (G.coreFiber S a)).IsForest := by
  have hle : G.deleteDangling.induce (G.coreFiber S a) ≤ G :=
    (induce_le fun w (hw : w ∈ G.coreFiber S a) ↦ hw.1).trans deleteDangling_le
  refine isForest_def.mpr fun u p hp ↦ ?_
  obtain ⟨f, hf, hfS⟩ := hS (p.mapLe hle) ((Walk.isCycle_mapLe hle p).mpr hp)
  rw [Walk.edges_mapLe_eq_edges] at hf
  obtain ⟨x, y, hxy, hx, hy⟩ := p.edges_subset_edgeSet hf
  exact mk_ne_mk_of_isLink (deleteDangling_isLink.mp hxy).1 hfS (hx.2.trans hy.2.symm)

/-- A set of non-dangling vertices over one vertex of `G / S` that spans a connected graph spans a
tree. -/
theorem isTree_induce_of_subset [(G.contract S).Loopless] (hS : G.CyclesLeave S) {a : α}
    {W : Set α} (hW : W ⊆ G.coreFiber S a) (hc : (G.deleteDangling.induce W).Connected) :
    (G.deleteDangling.induce W).IsTree := by
  exact ⟨hc, (isForest_induce_coreFiber hS a).anti (induce_le_induce hW)⟩

/-- The non-dangling vertices over `[a]` span a tree. -/
theorem isTree_induce_coreFiber [Finite V(G)] [(G.contract S).Loopless] (hG : G.Connected)
    (hS : G.CyclesLeave S) {a : α} (ha : a ∈ V(G.deleteDangling)) :
    (G.deleteDangling.induce (G.coreFiber S a)).IsTree := by
  refine isTree_induce_of_subset hS subset_rfl (connected_iff_forall_reachable.mpr
    ⟨⟨a, ha, rfl⟩, fun u w hu hw ↦ ?_⟩)
  exact (reachable_induce_of_mk_eq_mk hG ha hu.1 hu.2.symm).symm.trans
    (reachable_induce_of_mk_eq_mk hG ha hw.1 hw.2.symm)

open scoped Classical in
/-- DV19, §5.2. The valency of `[a]` in the core of `G / S`: if `W` spans a tree of non-dangling
vertices over `[a]`, then `∑_{w ∈ W} val w + 2 = 2 |W| + |∂W|` in the core of `G`; for the whole
fibre, `|∂W|` is the valency of `[a]` in the core of `G / S`. -/
theorem degree_deleteDangling_contract_add [Finite V(G)] [Finite E(G)] [G.Loopless]
    [(G.contract S).Loopless] (hG : G.Connected) (hS : G.CyclesLeave S) {a : α}
    (ha : a ∈ V(G.deleteDangling)) (W : Finset α) (hW : ↑W = G.coreFiber S a) :
    (G.contract S).deleteDangling.degree (Quot.mk _ a) + 2 * #W =
      ∑ w ∈ W, G.deleteDangling.degree w + 2 := by
  have : G.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  have := Fintype.ofFinite E(G.deleteDangling)
  have hT : (G.deleteDangling.induce ↑W).IsTree := hW ▸ isTree_induce_coreFiber hG hS ha
  rw [sum_degree_add_two_of_isTree W hT, degree_deleteDangling_contract hG hS W hW]
  omega

/-- DV19, §5.2. The vertex `[a]` is divalent in the core of `G / S` iff every non-dangling vertex
of `G` over it is divalent in the core of `G`. -/
theorem degree_deleteDangling_contract_eq_two_iff [Finite V(G)] [Finite E(G)] [G.Loopless]
    [(G.contract S).Loopless] (hG : G.Connected) (hS : G.CyclesLeave S) {a : α}
    (ha : a ∈ V(G.deleteDangling)) :
    (G.contract S).deleteDangling.degree (Quot.mk _ a) = 2 ↔
      ∀ w ∈ G.coreFiber S a, G.deleteDangling.degree w = 2 := by
  set W := (coreFiber_finite (G := G) (S := S) a).toFinset
  have hW : ↑W = G.coreFiber S a := Set.Finite.coe_toFinset _
  have h := degree_deleteDangling_contract_add hG hS ha W hW
  have hle : ∀ w ∈ W, 2 ≤ G.deleteDangling.degree w := fun w hw ↦
    two_le_degree_deleteDangling hG (by rw [← Finset.mem_coe, hW] at hw; exact hw.1)
  have hsum : ∑ w ∈ W, 2 = 2 * #W := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hiff := Finset.sum_eq_sum_iff_of_le hle
  simp only [← Finset.mem_coe, hW] at hiff
  constructor
  · intro h2 w hw
    exact ((hiff.mp (by omega)) w hw).symm
  · intro hall
    have := hiff.mpr fun w hw ↦ (hall w hw).symm
    omega

/-- Inside the vertices reachable from `x`, everything reachable from `x` stays reachable. -/
theorem Reachable.induce_setOf_reachable {H : Graph α β} {x y : α} (h : H.Reachable x y) :
    (H.induce {w | H.Reachable x w}).Reachable x y := by
  obtain ⟨hx, ⟨p⟩⟩ := reachable_def.mp h
  suffices key : ∀ u, H.Reachable x u → ∀ q : H.Walk u y,
      (H.induce {w | H.Reachable x w}).Reachable u y from key x (Reachable.refl hx) p
  clear p h
  intro u hu q
  induction q with
  | nil => exact Reachable.refl (G := H.induce _) hu
  | @cons u v z e he q ih =>
    have hv : H.Reachable x v := hu.trans he.reachable
    exact (IsLink.reachable (G := H.induce {w | H.Reachable x w}) ⟨he, hu, hv⟩).trans (ih hv)

/-- The divalent vertices of the core of `G` over `[a]`. -/
def divalentFiber (G : Graph α β) (S : Set β) (a : α) : Set α :=
  {w | w ∈ G.coreFiber S a ∧ G.deleteDangling.degree w = 2}

open scoped Classical in
/-- DV19, §5.2. A chain of `G` that enters the fibre over `[w₁]` by an edge `g ∉ S` at `w₁`, runs
through divalent vertices of the fibre to `w₂`, and leaves it by another edge `h ∉ S`, shows that
`[w₁]` is divalent in the core of `G / S`, and that every non-dangling vertex over `[w₁]` is reached
from `w₁` through divalent vertices of the fibre. The divalent vertices reachable from `w₁` span a
tree with exactly two outgoing edges, `g` and `h`; so no edge of the fibre leaves it, and it is the
whole fibre. -/
theorem degree_deleteDangling_contract_eq_two_and_reachable [Finite V(G)] [Finite E(G)]
    [G.Loopless] [(G.contract S).Loopless] (hG : G.Connected) (hS : G.CyclesLeave S)
    {w₁ w₂ : α} (h₁₂ : (G.deleteDangling.induce (G.divalentFiber S w₁)).Reachable w₁ w₂)
    {g h : β} (hgS : g ∉ S) (hhS : h ∉ S) (hg : G.deleteDangling.Inc g w₁)
    (hh : G.deleteDangling.Inc h w₂) (hgh : g ≠ h) :
    (G.contract S).deleteDangling.degree (Quot.mk _ w₁) = 2 ∧
      ∀ u ∈ G.coreFiber S w₁, (G.deleteDangling.induce (G.divalentFiber S w₁)).Reachable w₁ u := by
  have : G.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  have := Fintype.ofFinite E(G.deleteDangling)
  set D := G.divalentFiber S w₁ with hD
  set B : Set α := {w | (G.deleteDangling.induce D).Reachable w₁ w} with hB
  have hBD : B ⊆ D := fun _ hw ↦ hw.right_mem
  have hBC : B ⊆ G.coreFiber S w₁ := fun _ hw ↦ (hBD hw).1
  have hw₁B : w₁ ∈ B := Reachable.refl h₁₂.left_mem
  have hw₂B : w₂ ∈ B := h₁₂
  have hw₁K : w₁ ∈ V(G.deleteDangling) := hg.vertex_mem
  have hconn : (G.deleteDangling.induce B).Connected := by
    refine connected_iff_forall_reachable.mpr ⟨⟨w₁, hw₁B⟩, fun u v hu hv ↦ ?_⟩
    have hle : (G.deleteDangling.induce D).induce B ≤ G.deleteDangling.induce B :=
      ⟨subset_rfl, fun _ _ _ hl ↦ ⟨hl.1.1, hl.2.1, hl.2.2⟩⟩
    exact ((Reachable.induce_setOf_reachable
      (show (G.deleteDangling.induce D).Reachable w₁ u from hu)).mono hle).symm.trans
      ((Reachable.induce_setOf_reachable
        (show (G.deleteDangling.induce D).Reachable w₁ v from hv)).mono hle)
  have hT := isTree_induce_of_subset hS hBC hconn
  have hBfin : B.Finite := (coreFiber_finite w₁).subset hBC
  set WB := hBfin.toFinset
  have hWB : (↑WB : Set α) = B := Set.Finite.coe_toFinset _
  have hcount := sum_degree_add_two_of_isTree WB (hWB ▸ hT)
  have hsum : ∑ w ∈ WB, G.deleteDangling.degree w = 2 * #WB := by
    rw [Finset.sum_congr rfl fun w hw ↦ (hBD ((Set.Finite.mem_toFinset _).mp hw)).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  -- an edge of the core with one end `w ∈ B` and the other end outside the fibre
  have hout : ∀ k : E(G.deleteDangling), ∀ w, w ∈ B → G.deleteDangling.Inc k.val w → k.val ∉ S →
      #{x ∈ WB | G.deleteDangling.Inc k.val x} = 1 := by
    rintro k w hw ⟨y, hwy⟩ hkS
    rw [card_filter_inc_eq_one_iff hwy hwy.ne, ← Finset.mem_coe, ← Finset.mem_coe, hWB]
    refine .inl ⟨hw, fun hy ↦ ?_⟩
    exact mk_ne_mk_of_isLink (deleteDangling_le.isLink_mono hwy) hkS
      ((hBC hw).2.trans (hBC hy).2.symm)
  set g' : E(G.deleteDangling) := ⟨g, hg.edge_mem⟩
  set h' : E(G.deleteDangling) := ⟨h, hh.edge_mem⟩
  set Δ : Finset E(G.deleteDangling) := {e | #{x ∈ WB | G.deleteDangling.Inc e.val x} = 1}
  have hgΔ : g' ∈ Δ := by simpa [Δ] using hout g' w₁ hw₁B hg hgS
  have hhΔ : h' ∈ Δ := by simpa [Δ] using hout h' w₂ hw₂B hh hhS
  have hΔ : Δ = {g', h'} := by
    have hne : g' ≠ h' := fun e ↦ hgh (congrArg Subtype.val e)
    refine (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hgΔ, hhΔ])
      ?_).symm
    rw [Finset.card_pair hne]
    omega
  -- no edge of the fibre leaves `B`
  have hclosed : ∀ r u v, (G.deleteDangling.induce (G.coreFiber S w₁)).IsLink r u v → u ∈ B →
      v ∈ B := by
    intro r u v hr hu
    by_contra hv
    have hr' : G.deleteDangling.IsLink r u v := hr.1
    have hrΔ : (⟨r, hr'.edge_mem⟩ : E(G.deleteDangling)) ∈ Δ := by
      simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [card_filter_inc_eq_one_iff hr' hr'.ne, ← Finset.mem_coe, ← Finset.mem_coe, hWB]
      exact .inl ⟨hu, hv⟩
    have hrS : r ∉ S := by
      rw [hΔ, Finset.mem_insert, Finset.mem_singleton] at hrΔ
      rcases hrΔ with h₀ | h₀
      · have : r = g := congrArg Subtype.val h₀
        exact this ▸ hgS
      · have : r = h := congrArg Subtype.val h₀
        exact this ▸ hhS
    exact mk_ne_mk_of_isLink (deleteDangling_le.isLink_mono hr') hrS (hr.2.1.2.trans hr.2.2.2.symm)
  have hall : ∀ u ∈ G.coreFiber S w₁, u ∈ B := fun u hu ↦
    (reachable_induce_of_mk_eq_mk hG hw₁K hu.1 hu.2.symm).mem_of_forall_isLink hw₁B hclosed
  exact ⟨(degree_deleteDangling_contract_eq_two_iff hG hS hw₁K).mpr fun u hu ↦ (hBD (hall u hu)).2,
    hall⟩

open scoped Classical in
/-- DV19, §5.2. A chain of `G` that enters the fibre over `[w₁]` by an edge `g ∉ S` at `w₁`, runs
through divalent vertices of the fibre to `w₂`, and leaves it by another edge `h ∉ S`, shows that
`[w₁]` is divalent in the core of `G / S`. -/
theorem degree_deleteDangling_contract_eq_two_of_reachable [Finite V(G)] [Finite E(G)]
    [G.Loopless] [(G.contract S).Loopless] (hG : G.Connected) (hS : G.CyclesLeave S)
    {w₁ w₂ : α} (h₁₂ : (G.deleteDangling.induce (G.divalentFiber S w₁)).Reachable w₁ w₂)
    {g h : β} (hgS : g ∉ S) (hhS : h ∉ S) (hg : G.deleteDangling.Inc g w₁)
    (hh : G.deleteDangling.Inc h w₂) (hgh : g ≠ h) :
    (G.contract S).deleteDangling.degree (Quot.mk _ w₁) = 2 :=
  (degree_deleteDangling_contract_eq_two_and_reachable hG hS h₁₂ hgS hhS hg hh hgh).1

open scoped Classical in
/-- In the situation of `degree_deleteDangling_contract_eq_two_of_reachable`, every non-dangling
vertex over `[w₁]` is reached from `w₁` through divalent vertices of the fibre: the fibre is the
run of the chain between `g` and `h`. -/
theorem reachable_divalentFiber_of_mem_coreFiber [Finite V(G)] [Finite E(G)]
    [G.Loopless] [(G.contract S).Loopless] (hG : G.Connected) (hS : G.CyclesLeave S)
    {w₁ w₂ : α} (h₁₂ : (G.deleteDangling.induce (G.divalentFiber S w₁)).Reachable w₁ w₂)
    {g h : β} (hgS : g ∉ S) (hhS : h ∉ S) (hg : G.deleteDangling.Inc g w₁)
    (hh : G.deleteDangling.Inc h w₂) (hgh : g ≠ h) {u : α} (hu : u ∈ G.coreFiber S w₁) :
    (G.deleteDangling.induce (G.divalentFiber S w₁)).Reachable w₁ u :=
  (degree_deleteDangling_contract_eq_two_and_reachable hG hS h₁₂ hgS hhS hg hh hgh).2 u hu

end Graph


/-! ### Chains under isomorphisms -/

namespace Graph.Iso

variable {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}

/-- An isomorphism of finite connected graphs preserves the incidences of the cores. -/
theorem deleteDangling_inc_iff [Finite V(G)] (f : G.Iso H) (hG : G.Connected) (e : E(G))
    (x : V(G)) :
    H.deleteDangling.Inc (f.edgeEquiv e) (f.vertexEquiv x) ↔ G.deleteDangling.Inc e x := by
  rw [Graph.deleteDangling_inc_iff, Graph.deleteDangling_inc_iff, f.map_inc_iff,
    f.isDanglingEdge_edgeEquiv_iff hG]

/-- An isomorphism of finite connected loopless graphs preserves the valencies in the cores. -/
theorem degree_deleteDangling [Finite V(G)] [G.Loopless] [H.Loopless] (f : G.Iso H)
    (hG : G.Connected) (x : V(G)) :
    H.deleteDangling.degree (f.vertexEquiv x) = G.deleteDangling.degree x := by
  have : G.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  have : H.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  rw [degree_eq_incidenceCount, degree_eq_incidenceCount, incidenceCount_def,
    incidenceCount_def]
  symm
  refine Set.ncard_congr
    (fun e he ↦ (f.edgeEquiv ⟨e, (Graph.deleteDangling_inc_iff.mp he).1.edge_mem⟩).val)
    (fun e he ↦ (f.deleteDangling_inc_iff hG _ x).mpr he) (fun a b _ _ hab ↦ ?_) fun e' he' ↦ ?_
  · exact congrArg Subtype.val (f.edgeEquiv.injective (Subtype.ext hab))
  · have he'E : e' ∈ E(H) := (Graph.deleteDangling_inc_iff.mp he').1.edge_mem
    refine ⟨(f.edgeEquiv.symm ⟨e', he'E⟩).val, (f.deleteDangling_inc_iff hG _ x).mp ?_, by simp⟩
    simpa using he'

/-- An isomorphism of finite connected loopless graphs preserves chain steps. -/
theorem chainStep_iff [Finite V(G)] [G.Loopless] [H.Loopless] (f : G.Iso H) (hG : G.Connected)
    (e₁ e₂ : E(G)) :
    DV19.ChainStep H (f.edgeEquiv e₁) (f.edgeEquiv e₂) ↔ DV19.ChainStep G e₁ e₂ := by
  constructor
  · rintro ⟨X, hX, h₁, h₂⟩
    have hXV : X ∈ V(H) := (Graph.deleteDangling_inc_iff.mp h₁).1.vertex_mem
    set x := f.vertexEquiv.symm ⟨X, hXV⟩
    have hx : (f.vertexEquiv x : α') = X := by simp [x]
    rw [← hx] at hX h₁ h₂
    exact ⟨x, (f.degree_deleteDangling hG x).symm.trans hX,
      (f.deleteDangling_inc_iff hG _ _).mp h₁, (f.deleteDangling_inc_iff hG _ _).mp h₂⟩
  · rintro ⟨x, hx, h₁, h₂⟩
    have hxV : x ∈ V(G) := (Graph.deleteDangling_inc_iff.mp h₁).1.vertex_mem
    exact ⟨f.vertexEquiv ⟨x, hxV⟩, (f.degree_deleteDangling hG _).trans hx,
      (f.deleteDangling_inc_iff hG _ ⟨x, hxV⟩).mpr h₁,
      (f.deleteDangling_inc_iff hG _ ⟨x, hxV⟩).mpr h₂⟩

/-- Chain equivalence in `G` carried to `H`. -/
theorem eqvGen_chainStep_of_eqvGen [Finite V(G)] [G.Loopless] [H.Loopless] (f : G.Iso H)
    (hG : G.Connected) {a b : β} (hab : Relation.EqvGen (DV19.ChainStep G) a b) :
    a = b ∨ ∃ (ha : a ∈ E(G)) (hb : b ∈ E(G)),
      Relation.EqvGen (DV19.ChainStep H) (f.edgeEquiv ⟨a, ha⟩) (f.edgeEquiv ⟨b, hb⟩) := by
  induction hab with
  | rel x y hxy =>
    obtain ⟨v, -, hxv, hyv⟩ := id hxy
    have hx : x ∈ E(G) := (Graph.deleteDangling_inc_iff.mp hxv).1.edge_mem
    have hy : y ∈ E(G) := (Graph.deleteDangling_inc_iff.mp hyv).1.edge_mem
    exact .inr ⟨hx, hy, .rel _ _ ((f.chainStep_iff hG ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy)⟩
  | refl => exact .inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | ⟨hx, hy, h⟩
    exacts [.inl rfl, .inr ⟨hy, hx, .symm _ _ h⟩]
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨hx, hy, h₁⟩
    · exact ih₂
    rcases ih₂ with rfl | ⟨_, hz, h₂⟩
    · exact .inr ⟨hx, hy, h₁⟩
    exact .inr ⟨hx, hz, .trans _ _ _ h₁ h₂⟩

/-- An isomorphism of finite connected loopless graphs carries chains to chains. -/
theorem mem_chain_iff [Finite V(G)] [G.Loopless] [H.Loopless] (f : G.Iso H)
    (hG : G.Connected) (e e' : E(G)) :
    (f.edgeEquiv e' : β') ∈ DV19.chain H (f.edgeEquiv e) ↔ (e' : β) ∈ DV19.chain G e := by
  have hH : H.Connected := f.connected_iff.mpr hG
  have : Finite V(H) := Finite.of_equiv _ f.vertexEquiv
  constructor
  · rintro ⟨he'K, hee'⟩
    refine ⟨?_, ?_⟩
    · rw [edgeSet_deleteDangling] at he'K ⊢
      exact ⟨e'.prop, (f.isDanglingEdge_edgeEquiv_iff hG e').not.mp he'K.2⟩
    · rcases f.symm.eqvGen_chainStep_of_eqvGen hH hee' with h | ⟨_, _, h⟩
      · rw [f.edgeEquiv.injective (Subtype.ext h)]
        exact .refl _
      · simpa [Iso.symm_edgeEquiv] using h
  · rintro ⟨he'K, hee'⟩
    refine ⟨?_, ?_⟩
    · rw [edgeSet_deleteDangling] at he'K ⊢
      exact ⟨(f.edgeEquiv e').prop, (f.isDanglingEdge_edgeEquiv_iff hG e').not.mpr he'K.2⟩
    · rcases f.eqvGen_chainStep_of_eqvGen hG hee' with h | ⟨_, _, h⟩
      · rw [Subtype.ext h]
        exact .refl _
      · simpa using h

end Graph.Iso

namespace DV19

variable {α β : Type*} {G : Graph α β} {S : Set β}

/-- Along a walk through divalent vertices of the core, consecutive edges are chain steps. -/
theorem eqvGen_chainStep_of_walk {C : Set α} (hC : ∀ w ∈ C, G.deleteDangling.degree w = 2)
    {u z : α} (q : (G.deleteDangling.induce C).Walk u z) (hu : u ∈ C) {h : β}
    (hz : G.deleteDangling.Inc h z) {k : β} (hk : G.deleteDangling.Inc k u) :
    Relation.EqvGen (ChainStep G) k h := by
  induction q generalizing k with
  | nil => exact .rel _ _ ⟨_, hC _ hu, hk, hz⟩
  | @cons u v z r hr q ih =>
    exact .trans _ _ _ (.rel _ _ ⟨u, hC u hu, hk, hr.1.inc_left⟩)
      (ih hr.2.2 hz hr.1.inc_right)

/-- A finite connected loopless graph with an essential vertex has genus at least 2: its core
is connected, every vertex there has valency at least 2 and the essential one at least 3, so the
core has more edges than vertices (handshake lemma). (Genus 0 is excluded since then every edge is
dangling and the core has no edges.) -/
theorem two_le_genus_of_mem_essentialVertices [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {x : α} (hx : x ∈ essentialVertices G) : 2 ≤ G.genus := by
  classical
  have : G.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  have h3 : 3 ≤ G.deleteDangling.degree x := by
    have := two_le_degree_deleteDangling hG hx.1
    have := hx.2
    omega
  have hg1 : 1 ≤ G.genus := by
    by_contra hlt
    have hg0 : G.genus = 0 := le_antisymm (by omega) hG.genus_nonneg
    have hT := (isTree_iff_connected_and_genus_eq_zero G).mpr ⟨hG, hg0⟩
    have h0 : G.deleteDangling.degree x = 0 := by
      have hempty : G.deleteDangling.incidenceSet x = ∅ := by
        ext e
        simp only [mem_incidenceSet, Set.mem_empty_iff_false, iff_false]
        intro he
        obtain ⟨hi, hnd⟩ := Graph.deleteDangling_inc_iff.mp he
        exact hnd (hT.isDanglingEdge hi.edge_mem)
      rw [degree_eq_incidenceCount, incidenceCount_def, hempty, Set.ncard_empty]
    omega
  have := Fintype.ofFinite V(G.deleteDangling)
  have : Finite E(G.deleteDangling) :=
    ((Set.toFinite E(G)).subset edgeSet_deleteDangling_subset).to_subtype
  have := Fintype.ofFinite E(G.deleteDangling)
  have hs := G.deleteDangling.sum_degree_eq_two_mul_card_edgeSet
  have hlt : ∑ _v : V(G.deleteDangling), 2 < ∑ v : V(G.deleteDangling), G.deleteDangling.degree v :=
    Finset.sum_lt_sum (fun v _ ↦ two_le_degree_deleteDangling hG v.prop)
      ⟨⟨x, hx.1⟩, Finset.mem_univ _, by change 2 < G.deleteDangling.degree x; omega⟩
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  have hgK := genus_deleteDangling hG hg1
  rw [genus_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at hgK
  omega

/-- An edge of `H(G)` exists only when `g(G) ≥ 2`. -/
theorem two_le_genus_of_mem_edgeSet_combinatorialType [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {h : Set β} (hh : h ∈ E(combinatorialType G)) : 2 ≤ G.genus := by
  obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet hh
  exact two_le_genus_of_mem_essentialVertices hG huv.2.1

/-- A chain step of `G / S` comes from chain steps of `G`: the fibre of the divalent vertex is
divalent throughout, and the chain of `G` runs through it. -/
theorem eqvGen_chainStep_of_chainStep_contract [Finite V(G)] [Finite E(G)] [G.Loopless]
    [(G.contract S).Loopless] (hG : G.Connected) (hS : G.CyclesLeave S) {g h : β}
    (hgh : ChainStep (G.contract S) g h) : Relation.EqvGen (ChainStep G) g h := by
  obtain ⟨X, hX, hg, hh⟩ := hgh
  obtain ⟨a, rfl⟩ := Quot.exists_rep X
  rw [deleteDangling_contract_inc_iff hG hS] at hg hh
  obtain ⟨-, hgd, wg, hwg, hwga⟩ := hg
  obtain ⟨-, hhd, wh, hwh, hwha⟩ := hh
  have hwgK : wg ∈ V(G.deleteDangling) := (hwg.deleteDangling hgd).vertex_mem
  have hwhK : wh ∈ V(G.deleteDangling) := (hwh.deleteDangling hhd).vertex_mem
  rw [← hwga, degree_deleteDangling_contract_eq_two_iff hG hS hwgK] at hX
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp
    (reachable_induce_of_mk_eq_mk hG hwgK hwhK (hwga.trans hwha.symm))
  exact eqvGen_chainStep_of_walk hX p ⟨hwgK, rfl⟩ (hwh.deleteDangling hhd) (hwg.deleteDangling hgd)

theorem eqvGen_chainStep_of_eqvGen_contract [Finite V(G)] [Finite E(G)] [G.Loopless]
    [(G.contract S).Loopless] (hG : G.Connected) (hS : G.CyclesLeave S) {g h : β}
    (hgh : Relation.EqvGen (ChainStep (G.contract S)) g h) : Relation.EqvGen (ChainStep G) g h := by
  induction hgh with
  | rel x y hxy => exact eqvGen_chainStep_of_chainStep_contract hG hS hxy
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The edges of the core of `G / S` are the edges of the core of `G` outside `S`. -/
theorem mem_edgeSet_deleteDangling_contract_iff [Finite V(G)] (hG : G.Connected)
    (hS : G.CyclesLeave S) {f : β} :
    f ∈ E((G.contract S).deleteDangling) ↔ f ∈ E(G.deleteDangling) ∧ f ∉ S := by
  simp only [edgeSet_deleteDangling, edgeSet_contract, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hf, hfS⟩, hnd⟩
    exact ⟨⟨hf, (isDanglingEdge_contract_iff hG hS hfS).not.mp hnd⟩, hfS⟩
  · rintro ⟨⟨hf, hnd⟩, hfS⟩
    exact ⟨⟨hf, hfS⟩, (isDanglingEdge_contract_iff hG hS hfS).not.mpr hnd⟩

/-- DV19, §5.2. If every cycle of `G` leaves `S` and `G / S` is loopless, the chain of a
non-dangling edge `e ∉ S` in `G / S` is its chain in `G` without the edges of `S`. -/
theorem chain_contract [Finite V(G)] [Finite E(G)] [G.Loopless] [(G.contract S).Loopless]
    (hG : G.Connected) (hS : G.CyclesLeave S) {e : β} (he : e ∈ E(G.deleteDangling))
    (heS : e ∉ S) : chain (G.contract S) e = chain G e \ S := by
  have heK' : e ∈ E((G.contract S).deleteDangling) :=
    (mem_edgeSet_deleteDangling_contract_iff hG hS).mpr ⟨he, heS⟩
  ext f
  constructor
  · rintro ⟨hf, hef⟩
    obtain ⟨hfK, hfS⟩ := (mem_edgeSet_deleteDangling_contract_iff hG hS).mp hf
    exact ⟨⟨hfK, eqvGen_chainStep_of_eqvGen_contract hG hS hef⟩, hfS⟩
  rintro ⟨⟨hfK, hef⟩, hfS⟩
  set D := fun w ↦ G.divalentFiber S w
  -- the edges of `G` reached so far: outside `S`, in the chain of `G / S`; in `S`, inside a run
  -- of divalent vertices entered from that chain
  let Q : β → Prop := fun k ↦ k ∈ E(G.deleteDangling) ∧
    (k ∉ S → k ∈ chain (G.contract S) e) ∧
    (k ∈ S → ∃ w₁ g, g ∈ chain (G.contract S) e ∧ g ∉ S ∧ G.deleteDangling.Inc g w₁ ∧
      ∃ w, (G.deleteDangling.induce (D w₁)).Reachable w₁ w ∧ G.deleteDangling.Inc k w)
  -- the run reaches the vertex of the next chain step
  have hreach : ∀ k w, Q k → G.deleteDangling.Inc k w → G.deleteDangling.degree w = 2 →
      ∃ w₁ g, g ∈ chain (G.contract S) e ∧ g ∉ S ∧ G.deleteDangling.Inc g w₁ ∧
        (G.deleteDangling.induce (D w₁)).Reachable w₁ w := by
    intro k w hk hkw hw
    have hwK : w ∈ V(G.deleteDangling) := hkw.vertex_mem
    by_cases hkS : k ∈ S
    · obtain ⟨w₁, g, hg, hgS, hgw₁, w₀, hr, hkw₀⟩ := hk.2.2 hkS
      refine ⟨w₁, g, hg, hgS, hgw₁, ?_⟩
      by_cases hww₀ : w = w₀
      · exact hww₀ ▸ hr
      have hw₀D : w₀ ∈ D w₁ := hr.right_mem
      obtain ⟨y, hky⟩ := hkw₀
      have hyw : y = w := by
        rcases hkw.eq_or_eq_of_isLink hky with h | h
        exacts [absurd h hww₀, h.symm]
      rw [hyw] at hky
      have hwD : w ∈ D w₁ := ⟨⟨hwK, (mk_eq_mk_of_isLink hkS
        (deleteDangling_le.isLink_mono hky)).symm.trans hw₀D.1.2⟩, hw⟩
      exact hr.trans (IsLink.reachable (G := G.deleteDangling.induce (D w₁)) ⟨hky, hw₀D, hwD⟩)
    · refine ⟨w, k, hk.2.1 hkS, hkS, hkw, Reachable.refl ⟨⟨hwK, rfl⟩, hw⟩⟩
  have hstep : ∀ k k', ChainStep G k k' → Q k → Q k' := by
    rintro k k' ⟨w, hw, hkw, hk'w⟩ hk
    obtain ⟨w₁, g, hg, hgS, hgw₁, hr⟩ := hreach k w hk hkw hw
    refine ⟨hk'w.edge_mem, fun hk'S ↦ ?_, fun _ ↦ ⟨w₁, g, hg, hgS, hgw₁, w, hr, hk'w⟩⟩
    by_cases hgk' : g = k'
    · exact hgk' ▸ hg
    have h2 := degree_deleteDangling_contract_eq_two_of_reachable hG hS hr hgS hk'S hgw₁ hk'w
      hgk'
    have hk'K' : k' ∈ E((G.contract S).deleteDangling) :=
      (mem_edgeSet_deleteDangling_contract_iff hG hS).mpr ⟨hk'w.edge_mem, hk'S⟩
    have hgd : ¬ G.IsDanglingEdge g := (deleteDangling_inc_iff.mp hgw₁).2
    have hk'd : ¬ G.IsDanglingEdge k' := (deleteDangling_inc_iff.mp hk'w).2
    refine ⟨hk'K', .trans _ _ _ hg.2 (.rel _ _ ⟨Quot.mk _ w₁, h2, ?_, ?_⟩)⟩
    · exact (deleteDangling_contract_inc_iff hG hS).mpr
        ⟨hgS, hgd, w₁, (deleteDangling_inc_iff.mp hgw₁).1, rfl⟩
    · exact (deleteDangling_contract_inc_iff hG hS).mpr
        ⟨hk'S, hk'd, w, (deleteDangling_inc_iff.mp hk'w).1, hr.right_mem.1.2⟩
  have hiff : ∀ k k', Relation.EqvGen (ChainStep G) k k' → (Q k ↔ Q k') := by
    intro k k' hkk'
    induction hkk' with
    | rel x y hxy =>
      obtain ⟨w, hw, hx, hy⟩ := hxy
      exact ⟨hstep x y ⟨w, hw, hx, hy⟩, hstep y x ⟨w, hw, hy, hx⟩⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hQe : Q e := ⟨he, fun _ ↦ mem_chain_self heK', fun h ↦ absurd h heS⟩
  exact ((hiff e f hef).mp hQe).2.1 hfS

end DV19
