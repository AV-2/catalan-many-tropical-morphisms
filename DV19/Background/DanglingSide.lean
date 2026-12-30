/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.CombinatorialType

/-!
# The side of a dangling edge, and edges between non-dangling edges

DV19, Def. 4 and §2.3 (`DV19/Background/Dangling.lean` has `Graph.IsDanglingEdge`, which is DV19's
own notion, so these lemmas cannot live in `ForMathlib/`). A dangling edge has a tree side
(`Graph.IsDanglingEdge.exists_side`): every other edge at a vertex of the side is dangling and
stays in the side. Hence an edge with non-dangling edges at its ends, or on a short path between
two non-dangling edges, is not dangling.

## Main statements

* `Graph.IsDanglingEdge.exists_side`.
* `Graph.not_isDanglingEdge_of_isLink_of_inc`: `f = xy`, non-dangling `a ≠ f` at `x` and
  `b ≠ f` at `y`.
* `Graph.not_isDanglingEdge_of_isLink_of_isLink`: the same for `f = xy` followed by `b = yz`.
* `Graph.not_isDanglingEdge_of_path₃`: the middle edge of a path of three edges.
* `Graph.not_isDanglingEdge_of_inc_of_forall`: at a vertex with a non-dangling edge, an edge is
  non-dangling when all the others there are dangling.
* `Graph.deleteDangling_degree_ne_two_of_three`: three non-dangling edges at a vertex.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- One side `K` of a dangling edge `f`: it contains exactly one of the two ends of `f`, and every
other edge at a vertex of `K` is dangling and has both ends in `K`. -/
theorem IsDanglingEdge.exists_side [Finite V(G)] (hG : G.Connected) {f : β}
    (hf : G.IsDanglingEdge f) {x y : α} (hxy : G.IsLink f x y) :
    ∃ K : Set α, ((x ∈ K ∧ y ∉ K) ∨ (y ∈ K ∧ x ∉ K)) ∧
      ∀ z ∈ K, ∀ e, e ≠ f → G.Inc e z →
        G.IsDanglingEdge e ∧ ∀ z', G.IsLink e z z' → z' ∈ K := by
  obtain ⟨c, z, K, hl, hK, hc, hz⟩ := hf.exists_isTree hG
  have hb := hf.isBridge hG
  have hcl := K.prop.isClosedSubgraph
  refine ⟨V(K.val), ?_, fun v hv e he hev ↦ ?_⟩
  · rcases hxy.eq_and_eq_or_eq_and_eq hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl ⟨hc, hz⟩, .inr ⟨hc, hz⟩]
  · have hdel : ∀ z', G.IsLink e v z' → (G.deleteEdges {f}).IsLink e v z' := fun z' hz' ↦ by
      simp only [deleteEdges_isLink, Set.mem_singleton_iff]
      exact ⟨hz', he⟩
    obtain ⟨z', hz'⟩ := hev
    exact ⟨isDanglingEdge_of_mem_edgeSet_isTree hG hb hl hK (hcl.closed (hdel z' hz').inc_left hv),
      fun z'' h ↦ (hcl.mem_iff_of_isLink (hdel z'' h)).mp hv⟩

/-- In a connected graph, an edge `f = xy` with a non-dangling edge `a ≠ f` at `x` and a
non-dangling edge `b ≠ f` at `y` is not dangling: the tree side of a dangling `f` contains an
end of `f`, and every other edge at that end is dangling
(`Graph.exists_isTree_of_isLink_of_isTree`). -/
theorem not_isDanglingEdge_of_isLink_of_inc [Finite V(G)] (hG : G.Connected) {f a b : β}
    {x y : α} (hf : G.IsLink f x y) (ha : G.Inc a x) (haf : a ≠ f) (hna : ¬ G.IsDanglingEdge a)
    (hb : G.Inc b y) (hbf : b ≠ f) (hnb : ¬ G.IsDanglingEdge b) : ¬ G.IsDanglingEdge f := by
  intro hd
  obtain ⟨c, z, K, hl, hK, hc, -⟩ := hd.exists_isTree hG
  have hbr := hd.isBridge hG
  rcases hl.left_eq_or_eq hf with rfl | rfl
  · obtain ⟨y', hy'⟩ := ha
    exact hna (exists_isTree_of_isLink_of_isTree hG hbr hl hK hc hy' haf).1
  · obtain ⟨y', hy'⟩ := hb
    exact hnb (exists_isTree_of_isLink_of_isTree hG hbr hl hK hc hy' hbf).1

/-- In a connected graph, an edge `f = xy` followed by an edge `b = yz`, with a non-dangling edge
`a ≠ f` at `x` and a non-dangling edge `c ≠ b` at `z`, is not dangling: a tree side of `f` at `x`
would make `a` dangling, and one at `y` would make `b`, and then `c`, dangling
(`Graph.exists_isTree_of_isLink_of_isTree`). -/
theorem not_isDanglingEdge_of_isLink_of_isLink [Finite V(G)] (hG : G.Connected) {f b a c : β}
    {x y z : α} (hf : G.IsLink f x y) (hb : G.IsLink b y z) (hbf : b ≠ f) (ha : G.Inc a x)
    (haf : a ≠ f) (hna : ¬ G.IsDanglingEdge a) (hc : G.Inc c z) (hcb : c ≠ b)
    (hnc : ¬ G.IsDanglingEdge c) : ¬ G.IsDanglingEdge f := by
  intro hd
  obtain ⟨c₀, z₀, K, hl, hK, hc₀, -⟩ := hd.exists_isTree hG
  have hbr := hd.isBridge hG
  rcases hl.left_eq_or_eq hf with rfl | rfl
  · obtain ⟨y', hy'⟩ := ha
    exact hna (exists_isTree_of_isLink_of_isTree hG hbr hl hK hc₀ hy' haf).1
  · obtain ⟨hdb, D, hD, hzD, -⟩ := exists_isTree_of_isLink_of_isTree hG hbr hl hK hc₀ hb hbf
    obtain ⟨z', hz'⟩ := hc
    exact hnc (exists_isTree_of_isLink_of_isTree hG (hdb.isBridge hG) hb.symm hD hzD hz' hcb).1

/-- The middle edge of a path of three edges, with a non-dangling edge at each end, is not
dangling. -/
theorem not_isDanglingEdge_of_path₃ [Finite V(G)] (hG : G.Connected) {f₁ f₂ f₃ a c : β}
    {x₀ x₁ x₂ x₃ : α} (h₁ : G.IsLink f₁ x₀ x₁) (h₂ : G.IsLink f₂ x₁ x₂)
    (h₃ : G.IsLink f₃ x₂ x₃) (ha : G.Inc a x₀) (haf : a ≠ f₂) (hna : ¬ G.IsDanglingEdge a)
    (hc : G.Inc c x₃) (hcf : c ≠ f₂) (hnc : ¬ G.IsDanglingEdge c) (h₁₂ : f₁ ≠ f₂)
    (h₃₂ : f₃ ≠ f₂) : ¬ G.IsDanglingEdge f₂ := by
  intro hd
  obtain ⟨K, hK, hKe⟩ := hd.exists_side hG h₂
  rcases hK with ⟨hx, -⟩ | ⟨hy, -⟩
  · obtain ⟨-, hK₁⟩ := hKe x₁ hx f₁ h₁₂ h₁.inc_right
    exact hna (hKe x₀ (hK₁ x₀ h₁.symm) a haf ha).1
  · obtain ⟨-, hK₃⟩ := hKe x₂ hy f₃ h₃₂ h₃.inc_left
    exact hnc (hKe x₃ (hK₃ x₃ h₃) c hcf hc).1

/-- At a vertex `x` with a non-dangling edge `a`, an edge `f` is non-dangling when every other
edge at `x` is dangling (otherwise `a` would be dangling,
`isDanglingEdge_of_forall_inc_isDanglingEdge`). -/
theorem not_isDanglingEdge_of_inc_of_forall [G.Loopless] [Finite V(G)] (hG : G.Connected)
    {a f : β} {x : α} (ha : G.Inc a x)
    (hnd : ¬ G.IsDanglingEdge a)
    (hrest : ∀ f', G.Inc f' x → f' ≠ a → f' ≠ f → G.IsDanglingEdge f') :
    ¬ G.IsDanglingEdge f := by
  intro hf
  obtain ⟨z, hz⟩ := ha
  refine hnd (isDanglingEdge_of_forall_inc_isDanglingEdge hG hz hz.ne fun f' hf' hne ↦ ?_)
  by_cases h : f' = f
  · exact h ▸ hf
  · exact hrest f' hf' hne h

/-- A vertex with three distinct non-dangling edges is not divalent in `G̃`. -/
theorem deleteDangling_degree_ne_two_of_three [G.Loopless] [Finite E(G)] {x : α}
    {e₁ e₂ e₃ : β} (h12 : e₁ ≠ e₂)
    (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (h₁ : G.Inc e₁ x) (h₂ : G.Inc e₂ x) (h₃ : G.Inc e₃ x)
    (hn₁ : ¬ G.IsDanglingEdge e₁) (hn₂ : ¬ G.IsDanglingEdge e₂)
    (hn₃ : ¬ G.IsDanglingEdge e₃) : G.deleteDangling.degree x ≠ 2 := by
  have hsub : ({e₁, e₂, e₃} : Set β) ⊆ G.deleteDangling.incidenceSet x := by
    rintro _ (rfl | rfl | rfl)
    exacts [h₁.deleteDangling hn₁, h₂.deleteDangling hn₂, h₃.deleteDangling hn₃]
  have hfin : (G.deleteDangling.incidenceSet x).Finite :=
    (Set.toFinite E(G)).subset fun e he ↦ DV19.edgeSet_deleteDangling_subset he.edge_mem
  have h3 : ({e₁, e₂, e₃} : Set β).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩
  have := Set.ncard_le_ncard hsub hfin
  rw [degree_eq_incidenceCount, incidenceCount_def]
  omega

/-- A path of edges `f₁, …, f_r` from `x` to `z`. -/
inductive PathFrom (G : Graph α β) : α → List β → α → Prop
  | nil (x : α) : PathFrom G x [] x
  | cons {f : β} {x y z : α} {l : List β} :
      G.IsLink f x y → PathFrom G y l z → PathFrom G x (f :: l) z

/-- If the side of a dangling edge `f₀` contains the start of a path that does not use `f₀`, it
contains its end. -/
theorem PathFrom.mem_of_side {K : Set α} {f₀ : β}
    (hK : ∀ z ∈ K, ∀ e, e ≠ f₀ → G.Inc e z →
      G.IsDanglingEdge e ∧ ∀ z', G.IsLink e z z' → z' ∈ K)
    {x z : α} {l : List β} (hp : PathFrom G x l z) (hf : f₀ ∉ l) (hx : x ∈ K) : z ∈ K := by
  induction hp with
  | nil => exact hx
  | cons hl hp ih =>
    rename_i f x y z l
    have hff : f ≠ f₀ := fun h ↦ hf (h ▸ List.mem_cons_self)
    exact ih (fun h ↦ hf (List.mem_cons_of_mem _ h)) ((hK x hx f hff hl.inc_left).2 y hl)

/-- The edges of a path of distinct edges between two non-dangling edges are not dangling. -/
theorem PathFrom.not_isDanglingEdge [Finite V(G)] (hG : G.Connected) {a c : β} {x z : α}
    {l : List β} (hp : PathFrom G x l z) (hnd : l.Nodup) (ha : G.Inc a x)
    (hna : ¬ G.IsDanglingEdge a) (hc : G.Inc c z) (hnc : ¬ G.IsDanglingEdge c)
    (hal : a ∉ l) (hcl : c ∉ l) : ∀ f ∈ l, ¬ G.IsDanglingEdge f := by
  induction hp generalizing a with
  | nil => simp
  | cons hl hp ih =>
    rename_i f x y z l
    have hf : ¬ G.IsDanglingEdge f := by
      intro hd
      obtain ⟨K, hK, hKe⟩ := hd.exists_side hG hl
      have hfl : f ∉ l := (List.nodup_cons.mp hnd).1
      rcases hK with ⟨hx, -⟩ | ⟨hy, -⟩
      · exact hna (hKe x hx a (fun h ↦ hal (h ▸ List.mem_cons_self)) ha).1
      · have hz := hp.mem_of_side hKe hfl hy
        exact hnc (hKe z hz c (fun h ↦ hcl (h ▸ List.mem_cons_self)) hc).1
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hf
    · exact ih (List.nodup_cons.mp hnd).2 hl.inc_right hf hc (List.nodup_cons.mp hnd).1
        (fun h ↦ hcl (List.mem_cons_of_mem _ h)) g hg

end Graph
