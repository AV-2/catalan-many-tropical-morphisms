/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Whitehead
public import DV19.ForMathlib.Graph.AddLollipop
public import DV19.ForMathlib.Graph.MapEdge
public import DV19.ForMathlib.Graph.HomIso
public import DV19.ForMathlib.Graph.IsoDegree

/-!
# Whitehead connectivity of trivalent graphs

Any two finite connected graphs whose vertices all have valency 3 (loops counted twice), of the
same genus, are linked by Whitehead moves up to isomorphism
(`Graph.exists_reflTransGen_isWhiteheadMove_iso`; Var26, step 4 of Theorem 1; Caporaso's linkage,
cubic case). The genus is then at least 2 (`Graph.two_le_genus_of_forall_degree_eq_three`).

The route is Pflueger's (`CubicGraphs/Whitehead*.lean`, on darts), by induction on the genus
towards a canonical graph `cat n` of genus `n + 2` (the dumbbell, then lollipops on the newest
bridge), on `Graph` and on the graph's own labels:
* (a) make a loop: a cycle with at least two edges gets one edge shorter by a move
  (`IsCycleData.exists_shrink`), and a maximal path closes up (`exists_isCycleData`), hence
  `Graph.exists_reflTransGen_isLoopAt`;
* (b) peel it: the graph is the dumbbell, or `K.addLollipop c b₁ b₂` for a connected trivalent `K`
  of genus one less on the same labels (`exists_peel`);
* (c) lift the moves of `K` to the lollipop graph (`IsWhiteheadMoveAt.exists_addLollipop`; one
  move, or a slide first when the move is at `c`), and carry the lollipop along `K ≅ cat n`
  (`Iso.exists_addLollipop`);
* (d) slide the lollipop to the standard edge: a slide to an edge at the same vertex is one move
  (`isWhiteheadMove_addLollipop_slide`), and in a connected graph it reaches every edge
  (`reachesIso_addLollipop_of_connected`).

Cycles, paths, `ReachesIso` and the canonical graphs are proof devices, in the namespace
`Graph.WhiteheadInternal`; cycles and paths are indexed (`IsCycleData`, `IsPathData`) rather than
Tau Ceti's `Walk.IsCycle`, so that shortening is a shift of the indices.

## Main statements

* `Graph.exists_reflTransGen_isWhiteheadMove_iso`.
* `Graph.exists_reflTransGen_isLoopAt`, `Graph.two_le_genus_of_forall_degree_eq_three`.
* `Graph.exists_inc_notMem_of_sum_lt`, `Graph.mem_of_inc_of_degree_le_sum`, `Graph.incMult_le_two`.
-/

@[expose] public section

open Finset

namespace Graph

variable {α β : Type*} {G H : Graph α β} {x : α}

/-- An edge meets a vertex at most twice. -/
theorem incMult_le_two (G : Graph α β) (e : β) (x : α) : G.incMult e x ≤ 2 := by
  classical
  rw [incMult_eq_add]
  split_ifs <;> omega

/-- A vertex meets an edge outside `S` if the multiplicities of `S` at it add up to less than its
valency. -/
theorem exists_inc_notMem_of_sum_lt [Finite E(G)] (S : Finset β)
    (h : ∑ e ∈ S, G.incMult e x < G.degree x) : ∃ f ∉ S, G.Inc f x := by
  classical
  by_contra! hne
  refine h.not_ge ?_
  rw [degree_eq_sum_toFinset_incMult, ← Finset.sum_filter_of_ne (p := (· ∈ S)) fun e _ he ↦ by
    by_contra hS
    exact he (G.incMult_eq_zero (hne e hS))]
  exact Finset.sum_le_sum_of_subset fun e he ↦ (Finset.mem_filter.mp he).2

/-- If the multiplicities at `x` of the edges of `S` make up its valency, every edge at `x` is in
`S`. -/
theorem mem_of_inc_of_degree_le_sum [Finite E(G)] {S : Finset β} (hS : ∀ e ∈ S, e ∈ E(G))
    (h : G.degree x ≤ ∑ e ∈ S, G.incMult e x) {e : β} (he : G.Inc e x) : e ∈ S := by
  classical
  by_contra heS
  have hle := sum_incMult_le_degree (G := G) (F := insert e S) (fun e' he' ↦ by
    rcases Finset.mem_insert.mp he' with rfl | h'
    exacts [he.edge_mem, hS _ h']) x
  rw [Finset.sum_insert heS] at hle
  have := G.one_le_incMult he
  omega

/-- A finite nonempty graph whose vertices all have valency 3 has genus at least 2: twice the
number of edges is three times the number of vertices. -/
theorem two_le_genus_of_forall_degree_eq_three [Finite V(H)] [Finite E(H)]
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hne : V(H).Nonempty) : 2 ≤ H.genus := by
  have hs := H.sum_toFinset_degree
  rw [Finset.sum_congr rfl fun x hx ↦ h3 x ((Set.toFinite _).mem_toFinset.mp hx), sum_const,
    smul_eq_mul, ← Set.ncard_eq_toFinset_card _ (Set.toFinite V(H))] at hs
  have hpos : 0 < V(H).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
  rw [genus_def]
  omega

/-! Proof devices for step (a), not API: indexed cycles and paths. The public notions are Tau
Ceti's `Graph.Walk.IsCycle` and `Graph.Walk.IsPath`. -/
namespace WhiteheadInternal

/-- A cycle of `H` with `n + 1` edges: distinct vertices `v 0, …, v n` and distinct edges
`e 0, …, e n`, where `e i` links `v i` to `v (i + 1)` and `e n` links `v n` to `v 0`. Values
beyond `n` play no role. For `n = 0` it is a loop, for `n = 1` two parallel edges. The nearest
Tau Ceti notion is `Graph.Walk.IsCycle`; the indexed form makes shortening a shift. -/
structure IsCycleData (H : Graph α β) (n : ℕ) (v : ℕ → α) (e : ℕ → β) : Prop where
  vertex_inj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j
  edge_inj : ∀ i ≤ n, ∀ j ≤ n, e i = e j → i = j
  isLink : ∀ i < n, H.IsLink (e i) (v i) (v (i + 1))
  close : H.IsLink (e n) (v n) (v 0)

/-- A path of `H` with `n` edges: distinct vertices `v 0, …, v n` of `H`, `e i` linking `v i` to
`v (i + 1)`. The nearest Tau Ceti notion is `Graph.Walk.IsPath`. -/
structure IsPathData (H : Graph α β) (n : ℕ) (v : ℕ → α) (e : ℕ → β) : Prop where
  vertex_inj : ∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j
  mem : ∀ i ≤ n, v i ∈ V(H)
  isLink : ∀ i < n, H.IsLink (e i) (v i) (v (i + 1))

variable {n : ℕ} {v : ℕ → α} {e : ℕ → β}

/-- Shortening a cycle by one move: at `h = e 0` (from `v 0` to `v 1`), the closing edge `e n`
moves its end from `v 0` to `v 1`, and the third edge at `v 1` moves to `v 0`. -/
theorem IsCycleData.exists_shrink [Finite E(H)] (h3 : ∀ x ∈ V(H), H.degree x = 3)
    (C : IsCycleData H (n + 1) v e) :
    ∃ H', IsWhiteheadMove H H' ∧ IsCycleData H' n (fun i ↦ v (i + 1)) (fun i ↦ e (i + 1)) := by
  classical
  have h0 : H.IsLink (e 0) (v 0) (v 1) := C.isLink 0 (by omega)
  have hv01 : v 0 ≠ v 1 := fun h ↦ absurd (C.vertex_inj 0 (by omega) 1 (by omega) h) (by omega)
  obtain ⟨w, h1, hw⟩ : ∃ w, H.IsLink (e 1) (v 1) w ∧ w ≠ v 1 := by
    rcases n with _ | n
    · exact ⟨v 0, C.close, hv01⟩
    · exact ⟨v 2, C.isLink 1 (by omega),
        fun h ↦ absurd (C.vertex_inj 2 (by omega) 1 (by omega) h) (by omega)⟩
  have he01 : e 0 ≠ e 1 := fun h ↦ absurd (C.edge_inj 0 (by omega) 1 (by omega) h) (by omega)
  obtain ⟨r, hrS, hr⟩ := exists_inc_notMem_of_sum_lt (G := H) (x := v 1) {e 0, e 1} (by
    have hA := H.incMult_of_not_isLoopAt h0.inc_right fun hl ↦ hv01 (h0.symm.right_unique hl)
    have hB := H.incMult_of_not_isLoopAt h1.inc_left fun hl ↦ hw (h1.right_unique hl)
    rw [Finset.sum_pair he01, h3 _ h0.right_mem]
    omega)
  simp only [mem_insert, mem_singleton, not_or] at hrS
  obtain ⟨hr0, hr1⟩ := hrS
  -- The third edge `r` at `v 1` is none of `e 2, …, e (n + 1)`.
  have hrk : ∀ k, 2 ≤ k → k ≤ n + 1 → r ≠ e k := by
    rintro k hk2 hk rfl
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · rcases hr.eq_or_eq_of_isLink (C.isLink k hk') with h | h
      · exact absurd (C.vertex_inj 1 (by omega) k (by omega) h) (by omega)
      · exact absurd (C.vertex_inj 1 (by omega) (k + 1) (by omega) h) (by omega)
    · obtain rfl : k = n + 1 := by omega
      rcases hr.eq_or_eq_of_isLink C.close with h | h
      · exact absurd (C.vertex_inj 1 (by omega) (n + 1) (by omega) h) (by omega)
      · exact hv01 h.symm
  have hra : r ≠ e (n + 1) := by
    rcases n with _ | n
    · exact hr1
    · exact hrk _ (by omega) le_rfl
  have hm : IsWhiteheadMoveAt H ((H.moveEnd (e (n + 1)) (v 0) (v 1)).moveEnd r (v 1) (v 0))
      (e 0) (e (n + 1)) r (v 0) (v 1) :=
    ⟨h0, hv01, fun h ↦ absurd (C.edge_inj _ le_rfl 0 (by omega) h) (by omega), hr0, hra.symm,
      C.close.inc_right, hr, rfl⟩
  refine ⟨_, ⟨_, _, _, _, _, hm⟩, ⟨fun i hi j hj h ↦ ?_, fun i hi j hj h ↦ ?_, fun i hi ↦ ?_,
    (hm.isLink_a C.close.symm).symm⟩⟩
  · have := C.vertex_inj (i + 1) (by omega) (j + 1) (by omega) h
    omega
  · have := C.edge_inj (i + 1) (by omega) (j + 1) (by omega) h
    omega
  · refine (hm.isLink_of_ne (fun h ↦ ?_) ?_).mpr (C.isLink (i + 1) (by omega))
    · exact absurd (C.edge_inj (i + 1) (by omega) (n + 1) le_rfl h) (by omega)
    · rcases i with _ | i
      · exact Ne.symm hr1
      · exact (hrk _ (by omega) (by omega)).symm

/-- A cycle shrinks to a loop by moves. -/
theorem IsCycleData.exists_loop [Finite E(H)] (h3 : ∀ x ∈ V(H), H.degree x = 3)
    (C : IsCycleData H n v e) :
    ∃ K, Relation.ReflTransGen IsWhiteheadMove H K ∧ ∃ f y, K.IsLoopAt f y := by
  induction n generalizing H v e with
  | zero => exact ⟨H, .refl, e 0, v 0, C.close⟩
  | succ n ih =>
    obtain ⟨H', hm, C'⟩ := C.exists_shrink h3
    have : Finite E(H') := by rw [hm.edgeSet_eq]; infer_instance
    obtain ⟨K, hK, hl⟩ := ih (fun x hx ↦ by
      rw [hm.degree_eq]
      exact h3 x (hm.vertexSet_eq ▸ hx)) C'
    exact ⟨K, .head hm hK, hl⟩

/-- A path has at most as many vertices as the graph. -/
theorem IsPathData.le_card [Finite V(H)] (P : IsPathData H n v e) : n + 1 ≤ Nat.card V(H) := by
  have := Nat.card_le_card_of_injective (fun i : Fin (n + 1) ↦ (⟨v i, P.mem i (by omega)⟩ : V(H)))
    fun i j h ↦ Fin.ext (P.vertex_inj i (by omega) j (by omega) (congrArg Subtype.val h))
  simpa using this

/-- Two edges of a path are equal only if their indices are. -/
theorem IsPathData.edge_inj (P : IsPathData H n v e) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : e i = e j) : i = j := by
  rcases (P.isLink i hi).eq_and_eq_or_eq_and_eq (h ▸ P.isLink j hj) with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact P.vertex_inj i (by omega) j (by omega) h1
  · have := P.vertex_inj i (by omega) (j + 1) (by omega) h1
    have := P.vertex_inj (i + 1) (by omega) j (by omega) h2
    omega

/-- A finite nonempty graph whose vertices all have valency 3 has a cycle: a path of maximal
length closes up at its last vertex. -/
theorem exists_isCycleData [Finite V(H)] [Finite E(H)] (h3 : ∀ x ∈ V(H), H.degree x = 3)
    (hne : V(H).Nonempty) : ∃ n v e, IsCycleData H n v e := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨f₀, -⟩ := H.exists_inc_of_degree_ne_zero (x := x) (by rw [h3 x hx]; omega)
  obtain ⟨N, ⟨v, e, hp⟩, hmax⟩ : ∃ N, (∃ v e, IsPathData H N v e) ∧
      ∀ m, (∃ v e, IsPathData H m v e) → m ≤ N := by
    have hP0 : ∃ v e, IsPathData H 0 v e :=
      ⟨fun _ ↦ x, fun _ ↦ f₀, fun i _ j _ _ ↦ by omega, fun _ _ ↦ hx, fun i hi ↦ by omega⟩
    refine ⟨_, Nat.findGreatest_spec (P := fun m ↦ ∃ v e, IsPathData H m v e)
      (Nat.zero_le (Nat.card V(H))) hP0, fun m hm ↦ ?_⟩
    obtain ⟨v, e, hp⟩ := hm
    exact Nat.le_findGreatest (by have := hp.le_card; omega) ⟨v, e, hp⟩
  have hvN := hp.mem N le_rfl
  obtain ⟨f, hfS, w, hf⟩ := exists_inc_notMem_of_sum_lt (G := H) (x := v N) {e (N - 1)} (by
    rw [Finset.sum_singleton, h3 _ hvN]
    have := H.incMult_le_two (e (N - 1)) (v N)
    omega)
  rw [Finset.mem_singleton] at hfS
  -- `f` is none of the path's edges.
  have hfe : ∀ i < N, e i ≠ f := by
    rintro i hi rfl
    rcases hf.inc_left.eq_or_eq_of_isLink (hp.isLink i hi) with h | h
    · exact absurd (hp.vertex_inj N le_rfl i (by omega) h) (by omega)
    · obtain rfl : i = N - 1 := by have := hp.vertex_inj N le_rfl (i + 1) (by omega) h; omega
      exact hfS rfl
  by_cases hw : ∃ j ≤ N, v j = w
  · -- The path closes up at `v j`: the cycle `v j, …, v N`.
    obtain ⟨j, hj, rfl⟩ := hw
    obtain ⟨k, rfl⟩ : ∃ k, N = j + k := ⟨N - j, by omega⟩
    refine ⟨k, fun i ↦ v (j + i), fun i ↦ if i < k then e (j + i) else f,
      fun a ha b hb h ↦ ?_, fun a ha b hb h ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · have := hp.vertex_inj (j + a) (by omega) (j + b) (by omega) h
      omega
    · split_ifs at h with h1 h2 h2
      · have := hp.edge_inj (by omega) (by omega) h
        omega
      · exact absurd h (hfe _ (by omega))
      · exact absurd h.symm (hfe _ (by omega))
      · omega
    · have := hp.isLink (j + i) (by omega)
      rw [Nat.add_assoc] at this
      simpa only [hi, ↓reduceIte] using this
    · simpa only [lt_irrefl, ↓reduceIte, Nat.add_zero] using hf
  · -- Otherwise the path extends by `f`, against maximality.
    simp only [not_exists, not_and] at hw
    have := hmax (N + 1) ⟨fun i ↦ if i ≤ N then v i else w, fun i ↦ if i < N then e i else f,
      fun a ha b hb h ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · omega
    · split_ifs at h with h1 h2 h2
      · exact hp.vertex_inj a h1 b h2 h
      · exact absurd h (hw a h1)
      · exact absurd h.symm (hw b h2)
      · omega
    · split_ifs with h1
      · exact hp.mem i h1
      · exact hf.right_mem
    · rcases Nat.lt_or_ge i N with h1 | h1
      · simpa only [h1.le, h1, Nat.succ_le_of_lt h1, ↓reduceIte] using hp.isLink i h1
      · obtain rfl : i = N := by omega
        simpa only [le_rfl, lt_irrefl, Nat.not_succ_le_self, ↓reduceIte] using hf

end WhiteheadInternal

open WhiteheadInternal in
/-- Step (a): a finite nonempty graph whose vertices all have valency 3 reaches, by moves, a
graph with a loop. -/
theorem exists_reflTransGen_isLoopAt [Finite V(H)] [Finite E(H)]
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hne : V(H).Nonempty) :
    ∃ K, Relation.ReflTransGen IsWhiteheadMove H K ∧ ∃ f y, K.IsLoopAt f y := by
  obtain ⟨n, v, e, C⟩ := exists_isCycleData h3 hne
  exact C.exists_loop h3

/-! ## Moves up to isomorphism, and sliding a lollipop -/

namespace WhiteheadInternal

variable {α' β' α'' β'' : Type*}

/-- Moves, then an isomorphism: the shape of the main theorem. -/
def ReachesIso (H : Graph α β) (H' : Graph α' β') : Prop :=
  ∃ K, Relation.ReflTransGen IsWhiteheadMove H K ∧ Nonempty (K.Iso H')

theorem ReachesIso.of_iso {H' : Graph α' β'} (φ : H.Iso H') : ReachesIso H H' :=
  ⟨H, .refl, ⟨φ⟩⟩

theorem ReachesIso.of_reflTransGen {H' : Graph α β}
    (h : Relation.ReflTransGen IsWhiteheadMove H H') : ReachesIso H H' :=
  ⟨H', h, ⟨Iso.refl H'⟩⟩

theorem ReachesIso.trans {H₁ : Graph α' β'} {H₂ : Graph α'' β''} (h : ReachesIso H H₁)
    (h' : ReachesIso H₁ H₂) : ReachesIso H H₂ := by
  obtain ⟨K, hK, ⟨φ⟩⟩ := h
  obtain ⟨K₁, hK₁, ⟨ψ⟩⟩ := h'
  obtain ⟨K₂, hK₂, ⟨χ⟩⟩ := exists_reflTransGen_of_iso φ.symm hK₁
  exact ⟨K₂, hK.trans hK₂, ⟨χ.symm.trans ψ⟩⟩

theorem ReachesIso.symm {H' : Graph α' β'} (h : ReachesIso H H') : ReachesIso H' H := by
  obtain ⟨K, hK, ⟨φ⟩⟩ := h
  obtain ⟨K₂, hK₂, ⟨χ⟩⟩ := exists_reflTransGen_of_iso φ (reflTransGen_isWhiteheadMove_symm hK)
  exact ⟨K₂, hK₂, ⟨χ.symm⟩⟩

variable {K : Graph α β} {c d : β} {a b : α}

/-- (d) Sliding the lollipop from `c` to an edge `d` at the same vertex `x` is one move, at the
half of `c` at `x`: the other half of `c` takes the end of `d` at `x`, and `d` takes `p`. -/
theorem isWhiteheadMove_addLollipop_slide (hc : K.IsLink c a x) (hd : K.IsLink d x b)
    (hcd : c ≠ d) : IsWhiteheadMove (K.addLollipop c a x) (K.addLollipop d b x) := by
  have hdc : (.inl d : β ⊕ Option Bool) ≠ .inl c := by simpa using hcd.symm
  have hdL := (addLollipop_isLink_inl_of_ne (a₁ := a) (a₂ := x) hcd.symm).mpr hd
  have hcL := (addLollipop_isLink_inl_self hc).symm
  refine ⟨.inr none, .inl c, .inl d, .inr false, .inl x, addLollipop_isLink_half hc, by simp,
    by simp, by simp, hdc.symm, hcL.inc_left, hdL.inc_left, Graph.ext rfl fun e y z ↦ ?_⟩
  rcases e with e | _ | _ | _
  · by_cases hed : e = d
    · subst hed
      rw [moveEnd_isLink_self, moveEnd_isLink_of_ne hdc, moveEnd_isLink_of_ne hdc,
        hdL.isLink_iff_eq, hdL.isLink_iff_eq, addLollipop_isLink_inl]
      simp only [ne_eq, not_true_eq_false, false_and, true_and, false_or, vertexSet_moveEnd,
        vertexSet_addLollipop, Set.mem_union, Set.mem_insert_iff, true_or, hd.symm]
      tauto
    by_cases hec : e = c
    · subst hec
      rw [moveEnd_isLink_of_ne (by simpa using hcd), moveEnd_isLink_self, hcL.isLink_iff_eq,
        hcL.isLink_iff_eq, addLollipop_isLink_inl]
      simp only [hcd, ne_eq, not_false_eq_true, true_and, false_and, or_false, hc.isLink_iff,
        vertexSet_addLollipop, Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
        hc.right_mem, or_true]
      constructor
      · rintro ⟨u, v, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl, rfl⟩ <;> tauto
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [⟨x, a, .inr ⟨rfl, rfl⟩, rfl, rfl⟩, ⟨a, x, .inl ⟨rfl, rfl⟩, rfl, rfl⟩]
    · rw [moveEnd_isLink_of_ne (by simpa using hed), moveEnd_isLink_of_ne (by simpa using hec),
        addLollipop_isLink_inl, addLollipop_isLink_inl]
      simp [hec, hed]
  all_goals
    rw [moveEnd_isLink_of_ne (by simp), moveEnd_isLink_of_ne (by simp)]
    exact ⟨fun h ↦ ⟨hc, h.2⟩, fun h ↦ ⟨hd.symm, h.2⟩⟩

variable {a₁ a₂ u w : α}

/-- The links of an old edge other than `c` in the lollipop graph. -/
theorem addLollipop_isLink_inl_iff_of_ne {e : β} (hec : e ≠ c) {y z : α ⊕ Bool} :
    (K.addLollipop c a₁ a₂).IsLink (.inl e) y z ↔
      ∃ u w, K.IsLink e u w ∧ y = .inl u ∧ z = .inl w := by
  rw [addLollipop_isLink_inl]
  simp [hec]

open Classical in
/-- Exchanging the names of the two halves of `c` turns the lollipop on `c` from `a₁` to `a₂`
into the lollipop on `c` from `a₂` to `a₁`. -/
theorem mapEdge_addLollipop_swap (hc : K.IsLink c a₁ a₂) :
    (K.addLollipop c a₁ a₂).mapEdge (Equiv.swap (.inl c) (.inr none)).toEmbedding =
      K.addLollipop c a₂ a₁ := by
  refine Graph.ext rfl fun e y z ↦ ?_
  rw [mapEdge_isLink]
  have key : ∀ e : β ⊕ Option Bool, (∃ e₀, (Equiv.swap (.inl c) (.inr none)).toEmbedding e₀ = e ∧
      (K.addLollipop c a₁ a₂).IsLink e₀ y z) ↔
        (K.addLollipop c a₁ a₂).IsLink (Equiv.swap (.inl c) (.inr none) e) y z := fun e ↦
    ⟨fun ⟨e₀, he, h⟩ ↦ by rw [← he]; simpa using h, fun h ↦ ⟨_, by simp, h⟩⟩
  rw [key]
  rcases e with e | _ | b
  · by_cases hec : e = c
    · subst hec
      rw [Equiv.swap_apply_left, addLollipop_isLink_inl]
      refine ⟨fun h ↦ .inr ⟨rfl, hc.symm, h.2.symm⟩, ?_⟩
      rintro (⟨h, -⟩ | ⟨-, -, h⟩)
      · exact absurd rfl h
      · exact ⟨hc, h.symm⟩
    · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hec) (by simp),
        addLollipop_isLink_inl_iff_of_ne hec, addLollipop_isLink_inl_iff_of_ne hec]
  · rw [Equiv.swap_apply_right, addLollipop_isLink_inl]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, -, h⟩)
      · exact absurd rfl h
      · exact ⟨hc.symm, h.symm⟩
    · exact fun h ↦ .inr ⟨rfl, hc, h.2.symm⟩
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    rcases b with _ | _ <;> exact ⟨fun h ↦ ⟨hc.symm, h.2⟩, fun h ↦ ⟨hc, h.2⟩⟩

theorem reachesIso_addLollipop_swap (hc : K.IsLink c a₁ a₂) :
    ReachesIso (K.addLollipop c a₁ a₂) (K.addLollipop c a₂ a₁) := by
  classical
  exact .of_iso (mapEdge_addLollipop_swap hc ▸ Iso.mapEdge _ _)

/-- Moving an end of an old edge `e ≠ c` commutes with the lollipop on `c`. -/
theorem addLollipop_moveEnd_of_ne {e : β} (hec : e ≠ c) (u w : α) :
    (K.addLollipop c a₁ a₂).moveEnd (.inl e) (.inl u) (.inl w) =
      (K.moveEnd e u w).addLollipop c a₁ a₂ := by
  refine Graph.ext rfl fun f y z ↦ ?_
  rcases f with f | _ | _ | _
  · by_cases hfe : f = e
    · subst hfe
      rw [moveEnd_isLink_self, addLollipop_isLink_inl_iff_of_ne hec,
        addLollipop_isLink_inl_iff_of_ne hec, addLollipop_isLink_inl_iff_of_ne hec]
      simp only [moveEnd_isLink_self, vertexSet_addLollipop, Set.mem_union, Set.mem_insert_iff,
        Set.mem_image, Sum.inl.injEq, reduceCtorEq, Set.mem_singleton_iff, false_or,
        exists_eq_right]
      constructor
      · rintro ⟨hw, (⟨rfl, u₁, w₁, h, rfl, rfl⟩ | ⟨rfl, u₁, w₁, h, rfl, rfl⟩)⟩
        · exact ⟨w, w₁, ⟨hw, .inl ⟨rfl, h⟩⟩, rfl, rfl⟩
        · exact ⟨w₁, w, ⟨hw, .inr ⟨rfl, h⟩⟩, rfl, rfl⟩
      · rintro ⟨u₁, w₁, ⟨hw, (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩, rfl, rfl⟩
        · exact ⟨hw, .inl ⟨rfl, u, w₁, h, rfl, rfl⟩⟩
        · exact ⟨hw, .inr ⟨rfl, u, u₁, h, rfl, rfl⟩⟩
    · rw [moveEnd_isLink_of_ne (by simpa using hfe)]
      by_cases hfc : f = c
      · subst hfc
        rw [addLollipop_isLink_inl, addLollipop_isLink_inl, moveEnd_isLink_of_ne hec.symm]
        simp only [ne_eq, not_true_eq_false, false_and, false_or]
      · rw [addLollipop_isLink_inl_iff_of_ne hfc, addLollipop_isLink_inl_iff_of_ne hfc]
        simp only [moveEnd_isLink_of_ne hfe]
  all_goals
    rw [moveEnd_isLink_of_ne (by simp)]
    exact ⟨fun h ↦ ⟨(moveEnd_isLink_of_ne hec.symm).mpr h.1, h.2⟩,
      fun h ↦ ⟨(moveEnd_isLink_of_ne hec.symm).mp h.1, h.2⟩⟩

/-- Moving the end at `u` of the half `inl c` (from `u` to `p`) to `w` gives the lollipop on `c`
moved: `c` now runs from `w` to `a₂`. -/
theorem addLollipop_moveEnd_inl_self (hc : K.IsLink c u a₂) (hw : w ∈ V(K)) :
    (K.addLollipop c u a₂).moveEnd (.inl c) (.inl u) (.inl w) =
      (K.moveEnd c u w).addLollipop c w a₂ := by
  have hK' : (K.moveEnd c u w).IsLink c w a₂ := moveEnd_isLink_self.mpr ⟨hw, .inl ⟨rfl, hc⟩⟩
  have hcL := addLollipop_isLink_inl_self hc
  refine Graph.ext rfl fun f y z ↦ ?_
  rcases f with f | _ | _ | _
  · by_cases hfc : f = c
    · subst hfc
      rw [moveEnd_isLink_self, hcL.isLink_iff_eq, hcL.isLink_iff_eq, addLollipop_isLink_inl]
      simp only [ne_eq, not_true_eq_false, false_and, false_or, true_and, hK',
        vertexSet_addLollipop, Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right, hw,
        or_true]
      tauto
    · rw [moveEnd_isLink_of_ne (by simpa using hfc), addLollipop_isLink_inl_iff_of_ne hfc,
        addLollipop_isLink_inl_iff_of_ne hfc]
      simp only [moveEnd_isLink_of_ne hfc]
  all_goals
    rw [moveEnd_isLink_of_ne (by simp)]
    exact ⟨fun h ↦ ⟨hK', h.2⟩, fun h ↦ ⟨hc, h.2⟩⟩

/-- Moving the end at `u` of the half `inr none` (from `p` to `u`) to `w` gives the lollipop on `c`
moved: `c` now runs from `a₁` to `w`. -/
theorem addLollipop_moveEnd_half (hc : K.IsLink c a₁ u) (hw : w ∈ V(K)) :
    (K.addLollipop c a₁ u).moveEnd (.inr none) (.inl u) (.inl w) =
      (K.moveEnd c u w).addLollipop c a₁ w := by
  have hK' : (K.moveEnd c u w).IsLink c a₁ w :=
    moveEnd_isLink_self.mpr ⟨hw, .inr ⟨rfl, hc.symm⟩⟩
  have hhL := (addLollipop_isLink_half hc).symm
  refine Graph.ext rfl fun f y z ↦ ?_
  rcases f with f | _ | b
  · rw [moveEnd_isLink_of_ne (by simp)]
    by_cases hfc : f = c
    · subst hfc
      rw [addLollipop_isLink_inl, addLollipop_isLink_inl]
      simp only [ne_eq, not_true_eq_false, false_and, false_or, true_and, hc, hK']
    · rw [addLollipop_isLink_inl_iff_of_ne hfc, addLollipop_isLink_inl_iff_of_ne hfc]
      simp only [moveEnd_isLink_of_ne hfc]
  · rw [moveEnd_isLink_self, hhL.isLink_iff_eq, hhL.isLink_iff_eq]
    change _ ↔ (K.moveEnd c u w).IsLink c a₁ w ∧ _
    simp only [hK', true_and, vertexSet_addLollipop, Set.mem_union, Set.mem_image,
      Sum.inl.injEq, exists_eq_right, hw, or_true]
    tauto
  · rw [moveEnd_isLink_of_ne (by simp)]
    rcases b with _ | _ <;> exact ⟨fun h ↦ ⟨hK', h.2⟩, fun h ↦ ⟨hc, h.2⟩⟩

theorem ReachesIso.refl (H : Graph α β) : ReachesIso H H :=
  .of_iso (Iso.refl H)

/-- (c) A move of `K` at an edge `h ≠ c` lifts to one move of the lollipop graph on `c`; if `c` is
one of the moved edges, the lift moves the half of `c` at the moved end. -/
theorem IsWhiteheadMoveAt.exists_addLollipop {K' : Graph α β} {h e₁ e₂ : β} {v : α}
    (hm : IsWhiteheadMoveAt K K' h e₁ e₂ u v) (hc : K.IsLink c a₁ a₂) (hch : c ≠ h) :
    ∃ a₁' a₂', K'.IsLink c a₁' a₂' ∧
      IsWhiteheadMove (K.addLollipop c a₁ a₂) (K'.addLollipop c a₁' a₂') := by
  obtain ⟨hh, huv, h1h, h2h, h12, hi1, hi2, rfl⟩ := hm
  have hhL := (addLollipop_isLink_inl_of_ne (a₁ := a₁) (a₂ := a₂) hch.symm).mpr hh
  have hinl {f : β} : (.inl f : β ⊕ Option Bool) ≠ .inl h ↔ f ≠ h := by simp
  have huv' : (.inl u : α ⊕ Bool) ≠ .inl v := by simpa using huv
  by_cases h1c : e₁ = c
  · subst h1c
    have h2c : e₂ ≠ e₁ := Ne.symm h12
    have hi2L := (addLollipop_inc_inl_inl hc).mpr ⟨hi2, fun h ↦ absurd h h2c⟩
    rcases hi1.eq_or_eq_of_isLink hc with rfl | rfl
    · refine ⟨v, a₂, (moveEnd_isLink_of_ne (Ne.symm h2c)).mpr
        (moveEnd_isLink_self.mpr ⟨hh.right_mem, .inl ⟨rfl, hc⟩⟩), _, _, _, _, _,
        hhL, huv', hinl.mpr h1h, hinl.mpr h2h, by simpa using h12,
        (addLollipop_isLink_inl_self hc).inc_left, hi2L, ?_⟩
      rw [addLollipop_moveEnd_inl_self hc hh.right_mem, addLollipop_moveEnd_of_ne h2c]
    · refine ⟨a₁, v, (moveEnd_isLink_of_ne (Ne.symm h2c)).mpr
        (moveEnd_isLink_self.mpr ⟨hh.right_mem, .inr ⟨rfl, hc.symm⟩⟩), _, _, _, _, _,
        hhL, huv', by simp, hinl.mpr h2h, by simp, (addLollipop_isLink_half hc).inc_right, hi2L,
        ?_⟩
      rw [addLollipop_moveEnd_half hc hh.right_mem, addLollipop_moveEnd_of_ne h2c]
  have hi1L := (addLollipop_inc_inl_inl hc).mpr ⟨hi1, fun h ↦ absurd h h1c⟩
  have hc₁ : (K.moveEnd e₁ u v).IsLink c a₁ a₂ := (moveEnd_isLink_of_ne (Ne.symm h1c)).mpr hc
  by_cases h2c : e₂ = c
  · subst h2c
    rcases hi2.eq_or_eq_of_isLink hc with rfl | rfl
    · refine ⟨u, a₂, moveEnd_isLink_self.mpr ⟨hh.left_mem, .inl ⟨rfl, hc₁⟩⟩, _, _, _, _, _,
        hhL, huv', hinl.mpr h1h, hinl.mpr h2h, by simpa using h12, hi1L,
        (addLollipop_isLink_inl_self hc).inc_left, ?_⟩
      rw [addLollipop_moveEnd_of_ne h1c, addLollipop_moveEnd_inl_self hc₁ hh.left_mem]
    · refine ⟨a₁, u, moveEnd_isLink_self.mpr ⟨hh.left_mem, .inr ⟨rfl, hc₁.symm⟩⟩, _, _, _, _, _,
        hhL, huv', hinl.mpr h1h, by simp, by simp, hi1L, (addLollipop_isLink_half hc).inc_right,
        ?_⟩
      rw [addLollipop_moveEnd_of_ne h1c, addLollipop_moveEnd_half hc₁ hh.left_mem]
  · refine ⟨a₁, a₂, (moveEnd_isLink_of_ne (Ne.symm h2c)).mpr hc₁, _, _, _, _, _,
      hhL, huv', hinl.mpr h1h, hinl.mpr h2h, by simpa using h12, hi1L,
      (addLollipop_inc_inl_inl hc).mpr ⟨hi2, fun h ↦ absurd h h2c⟩, ?_⟩
    rw [addLollipop_moveEnd_of_ne h1c, addLollipop_moveEnd_of_ne h2c]

/-- (c) A move of `K` lifts to the lollipop graph on any edge `c`, up to isomorphism: if the
move is at `c` itself, slide the lollipop to a moved edge first. -/
theorem IsWhiteheadMove.exists_reachesIso_addLollipop {K' : Graph α β}
    (hm : IsWhiteheadMove K K') (hc : K.IsLink c a₁ a₂) :
    ∃ c' a₁' a₂', K'.IsLink c' a₁' a₂' ∧
      ReachesIso (K.addLollipop c a₁ a₂) (K'.addLollipop c' a₁' a₂') := by
  obtain ⟨h, e₁, e₂, u, v, hm⟩ := hm
  by_cases hch : c = h
  · subst hch
    obtain ⟨hh, -, h1h, -, -, ⟨w, hw⟩, -, -⟩ := id hm
    have horient : ReachesIso (K.addLollipop c a₁ a₂) (K.addLollipop c v u) := by
      rcases hc.eq_and_eq_or_eq_and_eq hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [reachesIso_addLollipop_swap hc, .refl _]
    obtain ⟨a₁', a₂', hl, hm'⟩ := IsWhiteheadMoveAt.exists_addLollipop hm hw.symm h1h
    exact ⟨e₁, a₁', a₂', hl, horient.trans ((ReachesIso.of_reflTransGen (.single
      (isWhiteheadMove_addLollipop_slide hh.symm hw (Ne.symm h1h)))).trans
        (.of_reflTransGen (.single hm')))⟩
  · obtain ⟨a₁', a₂', hl, hm'⟩ := IsWhiteheadMoveAt.exists_addLollipop hm hc hch
    exact ⟨c, a₁', a₂', hl, .of_reflTransGen (.single hm')⟩

/-- (c) A sequence of moves of `K` lifts to the lollipop graph, up to isomorphism. -/
theorem exists_reachesIso_addLollipop_of_reflTransGen {K' : Graph α β}
    (hm : Relation.ReflTransGen IsWhiteheadMove K K') (hc : K.IsLink c a₁ a₂) :
    ∃ c' a₁' a₂', K'.IsLink c' a₁' a₂' ∧
      ReachesIso (K.addLollipop c a₁ a₂) (K'.addLollipop c' a₁' a₂') := by
  induction hm with
  | refl => exact ⟨c, a₁, a₂, hc, .refl _⟩
  | tail _ hstep ih =>
    obtain ⟨c', a₁', a₂', hl, hr⟩ := ih
    obtain ⟨c'', a₁'', a₂'', hl', hr'⟩ := IsWhiteheadMove.exists_reachesIso_addLollipop hstep hl
    exact ⟨c'', a₁'', a₂'', hl', hr.trans hr'⟩

/-- (d) In a connected graph the lollipop slides from any edge to any other, up to
isomorphism: along a walk, from edge to edge at their common vertices. -/
theorem reachesIso_addLollipop_of_connected (hK : K.Connected) (hc : K.IsLink c a₁ a₂)
    (hd : K.IsLink d b₁ b₂) : ReachesIso (K.addLollipop c a₁ a₂) (K.addLollipop d b₁ b₂) := by
  -- `P x`: the lollipop reaches every edge at `x`, oriented towards `x`.
  let P : α → Prop := fun x ↦ ∀ e y, K.IsLink e y x →
    ReachesIso (K.addLollipop c a₁ a₂) (K.addLollipop e y x)
  -- From an edge `f` from `x` to `z` the lollipop slides to every edge at `z`.
  have hstep : ∀ {f x z}, K.IsLink f x z → ReachesIso (K.addLollipop c a₁ a₂)
      (K.addLollipop f x z) → P z := by
    intro f x z hf hr e y he
    by_cases hfe : f = e
    · subst hfe
      obtain rfl : y = x := by
        rcases hf.eq_and_eq_or_eq_and_eq he with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact h1.symm
        · exact (h1.trans h2).symm
      exact hr
    · exact hr.trans (.of_reflTransGen (.single
        (isWhiteheadMove_addLollipop_slide hf he.symm hfe)))
  have hP₂ : P a₂ := hstep hc (.refl _)
  have hall : ∀ x z, K.Walk x z → P z → P x := by
    intro x z p
    induction p with
    | nil => exact id
    | cons e he p ih =>
      exact fun hz ↦ hstep he.symm (((ih hz) e _ he).trans (reachesIso_addLollipop_swap he))
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hK.reachable hd.right_mem hc.right_mem)
  exact hall _ _ p hP₂ d b₁ hd

/-- The lollipop is carried along an isomorphism `K ≅ K'`, to the image of `c`. -/
theorem Iso.exists_addLollipop {K' : Graph α' β'} (φ : K.Iso K') (hc : K.IsLink c a₁ a₂) :
    ∃ c' a₁' a₂', K'.IsLink c' a₁' a₂' ∧
      Nonempty ((K.addLollipop c a₁ a₂).Iso (K'.addLollipop c' a₁' a₂')) := by
  classical
  -- `φ`, extended to all labels.
  let f : α → α' := fun x ↦ if hx : x ∈ V(K) then (φ.vertexEquiv ⟨x, hx⟩).val
    else (φ.vertexEquiv ⟨a₁, hc.left_mem⟩).val
  let g : β → β' := fun e ↦ if he : e ∈ E(K) then (φ.edgeEquiv ⟨e, he⟩).val
    else (φ.edgeEquiv ⟨c, hc.edge_mem⟩).val
  have hfv : ∀ x (hx : x ∈ V(K)), f x = (φ.vertexEquiv ⟨x, hx⟩).val := fun x hx ↦ by
    simp [f, hx]
  have hge : ∀ e (he : e ∈ E(K)), g e = (φ.edgeEquiv ⟨e, he⟩).val := fun e he ↦ by simp [g, he]
  have hlink : ∀ {e x y}, K.IsLink e x y → K'.IsLink (g e) (f x) (f y) := fun {e x y} h ↦ by
    rw [hge e h.edge_mem, hfv x h.left_mem, hfv y h.right_mem]
    exact (φ.map_isLink_iff ⟨e, h.edge_mem⟩ ⟨x, h.left_mem⟩ ⟨y, h.right_mem⟩).mpr h
  have hfinj : ∀ x ∈ V(K), ∀ y ∈ V(K), f x = f y → x = y := fun x hx y hy h ↦ by
    rw [hfv x hx, hfv y hy] at h
    exact congrArg Subtype.val (φ.vertexEquiv.injective (Subtype.ext h))
  have hginj : ∀ e ∈ E(K), ∀ e' ∈ E(K), g e = g e' → e = e' := fun e he e' he' h ↦ by
    rw [hge e he, hge e' he'] at h
    exact congrArg Subtype.val (φ.edgeEquiv.injective (Subtype.ext h))
  have hc' := hlink hc
  refine ⟨g c, f a₁, f a₂, hc', ?_⟩
  set L := K.addLollipop c a₁ a₂
  set L' := K'.addLollipop (g c) (f a₁) (f a₂)
  have hL : ∀ e x y, L.IsLink e x y → L'.IsLink (Sum.map g id e) (Sum.map f id x)
      (Sum.map f id y) := by
    rintro (e | _ | _ | _) x y h
    · rcases h with ⟨hne, u, v, h, rfl, rfl⟩ | ⟨rfl, -, h⟩
      · exact .inl ⟨fun h' ↦ hne (hginj _ h.edge_mem _ hc.edge_mem h'), f u, f v, hlink h, rfl,
          rfl⟩
      · exact .inr ⟨rfl, hc', by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    · obtain ⟨-, h⟩ := h
      exact ⟨hc', by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    · obtain ⟨-, h⟩ := h
      exact ⟨hc', by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    · obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨hc', rfl, rfl⟩
  have hV : ∀ x ∈ V(L), Sum.map f id x ∈ V(L') := by
    rintro x ((rfl | rfl) | ⟨u, hu, rfl⟩)
    · exact .inl (.inl rfl)
    · exact .inl (.inr rfl)
    · exact .inr ⟨f u, by rw [hfv u hu]; exact (φ.vertexEquiv ⟨u, hu⟩).prop, rfl⟩
  have hE : ∀ e ∈ E(L), Sum.map g id e ∈ E(L') := fun e he ↦ by
    obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he
    exact (hL _ _ _ h).edge_mem
  let ψ : L.Hom L' :=
    { vertexMap := fun x ↦ ⟨_, hV x x.prop⟩
      edgeMap := fun e ↦ ⟨_, hE e e.prop⟩
      map_isLink := fun e x y h ↦ hL _ _ _ h }
  refine ⟨Iso.ofHom ψ ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩ ⟨fun e e' h ↦ ?_, fun e' ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    have h' : Sum.map f id x = Sum.map f id y := congrArg Subtype.val h
    clear h
    refine Subtype.ext ?_
    rcases hx with ((rfl | rfl) | ⟨u, hu, rfl⟩) <;> rcases hy with ((rfl | rfl) | ⟨v, hv, rfl⟩)
    all_goals first
      | rfl
      | (simp at h'; done)
      | exact congrArg Sum.inl (hfinj _ ‹_› _ ‹_› (by simpa using h'))
  · obtain ⟨y, (rfl | rfl) | ⟨u', hu', rfl⟩⟩ := y
    · exact ⟨⟨.inr false, .inl (.inl rfl)⟩, rfl⟩
    · exact ⟨⟨.inr true, .inl (.inr rfl)⟩, rfl⟩
    · obtain ⟨⟨u, hu⟩, hu'⟩ := φ.vertexEquiv.surjective ⟨u', hu'⟩
      refine ⟨⟨.inl u, .inr ⟨u, hu, rfl⟩⟩, Subtype.ext ?_⟩
      change Sum.inl (f u) = Sum.inl u'
      rw [hfv u hu, hu']
  · obtain ⟨e, he⟩ := e
    obtain ⟨e', he'⟩ := e'
    have h' : Sum.map g id e = Sum.map g id e' := congrArg Subtype.val h
    clear h
    refine Subtype.ext ?_
    rw [edgeSet_addLollipop hc] at he he'
    rcases he with ⟨u, hu, rfl⟩ | ⟨b, rfl⟩ <;> rcases he' with ⟨v, hv, rfl⟩ | ⟨b', rfl⟩
    all_goals first
      | (simp at h'; done)
      | simpa using h'
      | exact congrArg Sum.inl (hginj _ ‹_› _ ‹_› (by simpa using h'))
  · obtain ⟨e', he'⟩ := e'
    have he'' := he'
    rw [edgeSet_addLollipop hc'] at he''
    rcases he'' with ⟨u', hu', rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨⟨u, hu⟩, hu2⟩ := φ.edgeEquiv.surjective ⟨u', hu'⟩
      refine ⟨⟨.inl u, by rw [edgeSet_addLollipop hc]; exact .inl ⟨u, hu, rfl⟩⟩, Subtype.ext ?_⟩
      change Sum.inl (g u) = Sum.inl u'
      rw [hge u hu, hu2]
    · exact ⟨⟨.inr b, by rw [edgeSet_addLollipop hc]; exact .inr ⟨b, rfl⟩⟩, rfl⟩

/-! ## The canonical graphs -/

/-- Vertex labels of the canonical graph of genus `n + 2`. -/
def CatV : ℕ → Type
  | 0 => Fin 2
  | n + 1 => CatV n ⊕ Bool

/-- Edge labels of the canonical graph of genus `n + 2`. -/
def CatE : ℕ → Type
  | 0 => Fin 3
  | n + 1 => CatE n ⊕ Option Bool

/-- The dumbbell: a bridge `0` from `0` to `1`, a loop `1` at `0`, a loop `2` at `1`. -/
abbrev dumbbell : Graph (Fin 2) (Fin 3) := ofEnds ![(0, 1), (0, 0), (1, 1)]

/-- The canonical graph of genus `n + 2`, with its standard edge and the ends of that edge: the
dumbbell with its bridge, then lollipops, each on the bridge of the one before. -/
def cat : (n : ℕ) → Graph (CatV n) (CatE n) × CatE n × CatV n × CatV n
  | 0 => (dumbbell, (0 : Fin 3), (0 : Fin 2), (1 : Fin 2))
  | n + 1 => ((cat n).1.addLollipop (cat n).2.1 (cat n).2.2.1 (cat n).2.2.2, .inr (some false),
      .inr false, .inr true)

theorem dumbbell_connected : dumbbell.Connected := by
  have h01 : dumbbell.Reachable 0 1 := IsLink.reachable (e := (0 : Fin 3))
    (ofEnds_isLink.mpr (.inl ⟨rfl, rfl⟩))
  refine connected_iff_forall_reachable.mpr ⟨⟨0, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
  have h0 : ∀ z : Fin 2, dumbbell.Reachable 0 z :=
    Fin.forall_fin_two.mpr ⟨Reachable.refl (Set.mem_univ _), h01⟩
  exact (h0 x).symm.trans (h0 y)

theorem dumbbell_degree (x : Fin 2) : dumbbell.degree x = 3 := by
  rw [degree_ofEnds]
  revert x
  decide

/-- The canonical graphs are finite, connected, trivalent, of genus `n + 2`, and the standard
edge links its ends. -/
theorem cat_spec (n : ℕ) : Finite V((cat n).1) ∧ Finite E((cat n).1) ∧ (cat n).1.Connected ∧
    (∀ x ∈ V((cat n).1), (cat n).1.degree x = 3) ∧ (cat n).1.genus = n + 2 ∧
    (cat n).1.IsLink (cat n).2.1 (cat n).2.2.1 (cat n).2.2.2 := by
  induction n with
  | zero =>
    refine ⟨inferInstanceAs (Finite (Set.univ : Set (Fin 2))),
      by
        change Finite E(dumbbell)
        rw [edgeSet_ofEnds]
        exact inferInstanceAs (Finite (Set.univ : Set (Fin 3))),
      dumbbell_connected, fun x _ ↦ ?_, ?_, ofEnds_isLink.mpr (.inl ⟨rfl, rfl⟩)⟩
    · exact dumbbell_degree x
    · change dumbbell.genus = 2
      simp [genus_def, Set.ncard_univ]
  | succ n ih =>
    obtain ⟨hV, hE, hC, h3, hg, hl⟩ := ih
    refine ⟨inferInstanceAs (Finite V((cat n).1.addLollipop _ _ _)),
      inferInstanceAs (Finite E((cat n).1.addLollipop _ _ _)), hC.addLollipop hl, ?_, ?_,
      addLollipop_isLink_bridge hl⟩
    · rintro x ((rfl | rfl) | ⟨a, ha, rfl⟩)
      · exact degree_addLollipop_p hl
      · exact degree_addLollipop_q hl
      · exact (degree_addLollipop_inl hl a).trans (h3 a ha)
    · change ((cat n).1.addLollipop _ _ _).genus = _
      rw [genus_addLollipop hl, hg]
      push_cast
      omega

/-! ## Peeling a lollipop -/

/-- A set of vertices closed under links contains, with one vertex, every vertex of a connected
graph. -/
theorem Connected.mem_of_forall_isLink (hH : H.Connected) {S : Set α}
    (hS : ∀ e x z, H.IsLink e x z → x ∈ S → z ∈ S) {x z : α} (hx : x ∈ V(H)) (hxS : x ∈ S)
    (hz : z ∈ V(H)) : z ∈ S := by
  obtain ⟨-, ⟨w⟩⟩ := reachable_def.mp (hH.reachable hz hx)
  have key : ∀ u v, H.Walk u v → v ∈ S → u ∈ S := by
    intro u v w
    induction w with
    | nil => exact id
    | cons e he w ih => exact fun hv ↦ hS e _ _ he.symm (ih hv)
  exact key _ _ w hxS

/-- At a vertex of valency 3 with a loop `f`, the third end is a non-loop edge `b`, and `f`, `b`
are all the edges there. -/
theorem exists_bridge_of_isLoopAt [Finite E(H)] {f : β} {y : α} (h3 : H.degree y = 3)
    (hl : H.IsLoopAt f y) :
    ∃ b p, H.IsLink b y p ∧ p ≠ y ∧ b ≠ f ∧ ∀ e, H.Inc e y → e = f ∨ e = b := by
  classical
  have hf2 := H.incMult_of_isLoopAt hl
  obtain ⟨b, hbS, p, hb⟩ := exists_inc_notMem_of_sum_lt (G := H) (x := y) {f} (by
    rw [Finset.sum_singleton, hf2, h3]; omega)
  rw [Finset.mem_singleton] at hbS
  have hS : ∀ e ∈ ({f, b} : Finset β), e ∈ E(H) := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hl.edge_mem
    · rw [Finset.mem_singleton.mp he]; exact hb.edge_mem
  have hsum := sum_incMult_le_degree hS y
  rw [Finset.sum_pair (Ne.symm hbS), hf2, h3] at hsum
  have hpy : p ≠ y := by
    rintro rfl
    have := H.incMult_of_isLoopAt hb
    omega
  have hb1 := H.incMult_of_not_isLoopAt hb.inc_left fun h ↦ hpy (hb.right_unique h)
  refine ⟨b, p, hb, hpy, hbS, fun e he ↦ ?_⟩
  have := mem_of_inc_of_degree_le_sum hS (by rw [Finset.sum_pair (Ne.symm hbS), hf2, hb1, h3]) he
  simpa using this

/-- At a vertex `p` of valency 3 with a non-loop edge `b`, either a loop `s` and `b` are all the
edges there, or two more non-loop edges `s`, `t` are. -/
theorem degree_three_cases [Finite E(H)] {b : β} {p y : α} (h3 : H.degree p = 3)
    (hb : H.IsLink b p y) (hpy : p ≠ y) :
    (∃ s, H.IsLoopAt s p ∧ s ≠ b ∧ ∀ e, H.Inc e p → e = b ∨ e = s) ∨
    ∃ s t a₁ a₂, H.IsLink s p a₁ ∧ H.IsLink t p a₂ ∧ a₁ ≠ p ∧ a₂ ≠ p ∧ s ≠ b ∧ t ≠ b ∧ s ≠ t ∧
      ∀ e, H.Inc e p → e = b ∨ e = s ∨ e = t := by
  classical
  have hb1 := H.incMult_of_not_isLoopAt hb.inc_left fun h ↦ hpy (hb.right_unique h).symm
  obtain ⟨s, hsS, a₁, hs⟩ := exists_inc_notMem_of_sum_lt (G := H) (x := p) {b} (by
    rw [Finset.sum_singleton, hb1, h3]; omega)
  rw [Finset.mem_singleton] at hsS
  have hS2 : ∀ e ∈ ({b, s} : Finset β), e ∈ E(H) := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hb.edge_mem
    · rw [Finset.mem_singleton.mp he]; exact hs.edge_mem
  by_cases ha₁ : a₁ = p
  · subst ha₁
    have hs2 := H.incMult_of_isLoopAt hs
    refine .inl ⟨s, hs, hsS, fun e he ↦ ?_⟩
    have := mem_of_inc_of_degree_le_sum hS2
      (by rw [Finset.sum_pair (Ne.symm hsS), hb1, hs2, h3]) he
    simpa using this
  have hs1 := H.incMult_of_not_isLoopAt hs.inc_left fun h ↦ ha₁ (hs.right_unique h)
  obtain ⟨t, htS, a₂, ht⟩ := exists_inc_notMem_of_sum_lt (G := H) (x := p) {b, s} (by
    rw [Finset.sum_pair (Ne.symm hsS), hb1, hs1, h3]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htS
  have hS3 : ∀ e ∈ ({b, s, t} : Finset β), e ∈ E(H) := fun e he ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    exacts [hb.edge_mem, hs.edge_mem, ht.edge_mem]
  have hsum := sum_incMult_le_degree hS3 p
  rw [Finset.sum_insert (by simp [Ne.symm hsS, Ne.symm htS.1]),
    Finset.sum_pair (Ne.symm htS.2), hb1, hs1, h3] at hsum
  have ha₂ : a₂ ≠ p := by
    rintro rfl
    have := H.incMult_of_isLoopAt ht
    omega
  have ht1 := H.incMult_of_not_isLoopAt ht.inc_left fun h ↦ ha₂ (ht.right_unique h)
  refine .inr ⟨s, t, a₁, a₂, hs, ht, ha₁, ha₂, hsS, htS.1, Ne.symm htS.2, fun e he ↦ ?_⟩
  have := mem_of_inc_of_degree_le_sum hS3 (by
    rw [Finset.sum_insert (by simp [Ne.symm hsS, Ne.symm htS.1]),
      Finset.sum_pair (Ne.symm htS.2), hb1, hs1, ht1, h3]
    omega) he
  simpa using this

/-- (b) The dumbbell case of the peel: a loop at each end of a bridge, and nothing else. -/
theorem nonempty_iso_dumbbell (hH : H.Connected) {f b s : β} {y p : α} (hl : H.IsLoopAt f y)
    (hb : H.IsLink b y p) (hpy : p ≠ y) (hbf : b ≠ f) (hyE : ∀ e, H.Inc e y → e = f ∨ e = b)
    (hs : H.IsLoopAt s p) (hsb : s ≠ b) (hpE : ∀ e, H.Inc e p → e = b ∨ e = s) :
    Nonempty ((cat 0).1.Iso H) := by
  have hS : ∀ e x z, H.IsLink e x z → x ∈ ({y, p} : Set α) → z ∈ ({y, p} : Set α) := by
    rintro e x z he (rfl | rfl)
    · rcases hyE e he.inc_left with rfl | rfl
      · exact .inl (hl.right_unique he).symm
      · exact .inr (hb.right_unique he).symm
    · rcases hpE e he.inc_left with rfl | rfl
      · exact .inl (hb.symm.right_unique he).symm
      · exact .inr (hs.right_unique he).symm
  have hV : ∀ z ∈ V(H), z = y ∨ z = p := fun z hz ↦
    Connected.mem_of_forall_isLink hH hS hl.left_mem (.inl rfl) hz
  have hfs : f ≠ s := by
    rintro rfl
    exact hpy (hl.eq_of_inc hs.inc).symm
  change Nonempty (dumbbell.Iso H)
  refine nonempty_iso_ofEnds (f := ![y, p]) (g := ![b, f, s]) ?_ ?_ ?_ ?_ ?_
  · simp [Function.Injective, Fin.forall_fin_two, hpy, Ne.symm hpy]
  · simp [Function.Injective, Fin.forall_fin_succ, hbf, Ne.symm hbf, hfs, Ne.symm hfs, hsb,
      Ne.symm hsb]
  · refine Set.Subset.antisymm (Set.range_subset_iff.mpr
      (Fin.forall_fin_two.mpr ⟨hl.left_mem, hb.right_mem⟩)) fun z hz ↦ ?_
    rcases hV z hz with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun i ↦ ?_) fun e he ↦ ?_
    · rcases i with ⟨_ | _ | _ | n, hn⟩
      exacts [hb.edge_mem, hl.edge_mem, hs.edge_mem, by omega]
    · obtain ⟨u, v, h⟩ := exists_isLink_of_mem_edgeSet he
      rcases hV u h.left_mem with rfl | rfl
      · rcases hyE e h.inc_left with rfl | rfl
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
      · rcases hpE e h.inc_left with rfl | rfl
        exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
  · intro i
    rcases i with ⟨_ | _ | _ | n, hn⟩
    exacts [hb, hl, hs, by omega]

/-- (b) The lollipop case of the peel. A loop `f` at `y`, the bridge `r` from `y` to `p`, and at
`p` two more edges `s` to `a₁` and `t` to `a₂`: deleting `y` and `p` and letting `s` run from `a₁`
to `a₂` leaves a connected trivalent graph `K` of genus one less, and `H` is the lollipop graph on
`s` in `K`. -/
theorem exists_addLollipop_iso [Finite V(H)] [Finite E(H)] (hH : H.Connected)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) {f r s t : β} {y p a₁ a₂ : α} (hl : H.IsLoopAt f y)
    (hr : H.IsLink r y p) (hpy : p ≠ y) (hrf : r ≠ f) (hyE : ∀ e, H.Inc e y → e = f ∨ e = r)
    (hs : H.IsLink s p a₁) (ht : H.IsLink t p a₂) (ha₁ : a₁ ≠ p) (ha₂ : a₂ ≠ p) (hsr : s ≠ r)
    (htr : t ≠ r) (hst : s ≠ t) (hpE : ∀ e, H.Inc e p → e = r ∨ e = s ∨ e = t) :
    ∃ (K : Graph α β) (c : β) (b₁ b₂ : α), K.IsLink c b₁ b₂ ∧ Finite V(K) ∧ Finite E(K) ∧
      K.Connected ∧ (∀ x ∈ V(K), K.degree x = 3) ∧ K.genus + 1 = H.genus ∧
      Nonempty ((K.addLollipop c b₁ b₂).Iso H) := by
  classical
  have hsf : s ≠ f := by
    rintro rfl
    exact hpy (hl.eq_of_inc hs.inc_left).symm
  have htf : t ≠ f := by
    rintro rfl
    exact hpy (hl.eq_of_inc ht.inc_left).symm
  have hay : ∀ {e a}, H.IsLink e p a → e ≠ r → a ≠ y := by
    rintro e a he her rfl
    rcases hyE e he.inc_right with rfl | rfl
    · exact hpy (hl.eq_of_inc he.inc_left).symm
    · exact her rfl
  have ha₁y := hay hs hsr
  have ha₂y := hay ht htr
  -- The ends of an edge other than `f`, `r`, `s`, `t` avoid `y` and `p`.
  have hother : ∀ {e u v}, H.IsLink e u v → e ≠ f → e ≠ r → e ≠ s → e ≠ t → u ≠ y ∧ u ≠ p := by
    rintro e u v he h1 h2 h3 h4
    refine ⟨?_, ?_⟩ <;> rintro rfl
    · rcases hyE e he.inc_left with rfl | rfl <;> contradiction
    · rcases hpE e he.inc_left with rfl | rfl | rfl <;> contradiction
  set K := (H.moveEnd s p a₂).deleteVerts {y, p} with hK
  have hnot : ∀ {u}, u ≠ y → u ≠ p → u ∉ ({y, p} : Set α) := by
    intro u h1 h2 h
    rcases h with h | h
    exacts [h1 h, h2 h]
  have hKl : ∀ {e u v}, e ≠ s → (K.IsLink e u v ↔ H.IsLink e u v ∧ u ∉ ({y, p} : Set α) ∧
      v ∉ ({y, p} : Set α)) := by
    intro e u v hes
    rw [hK, deleteVerts_isLink, moveEnd_isLink_of_ne hes]
  have hc : K.IsLink s a₁ a₂ := (deleteVerts_isLink _ _).mpr
    ⟨moveEnd_isLink_self.mpr ⟨ht.right_mem, .inr ⟨rfl, hs⟩⟩, hnot ha₁y ha₁, hnot ha₂y ha₂⟩
  have hVK : V(K) = V(H) \ {y, p} := by rw [hK, vertexSet_deleteVerts]; rfl
  have hEK : E(K) ⊆ E(H) := by
    refine (IsSubgraph.edgeSet_mono deleteVerts_le).trans ?_
    rw [edgeSet_moveEnd ⟨a₁, hs⟩ ht.right_mem]
  have hFV : Finite V(K) := ((Set.toFinite V(H)).subset (hVK ▸ Set.sdiff_subset)).to_subtype
  have hFE : Finite E(K) := ((Set.toFinite E(H)).subset hEK).to_subtype
  -- An edge of `K` is none of `f`, `r`, `t`.
  have hEK' : ∀ e ∈ E(K), e ≠ f ∧ e ≠ r ∧ e ≠ t := by
    intro e he
    obtain ⟨u, v, h⟩ := exists_isLink_of_mem_edgeSet he
    by_cases hes : e = s
    · subst hes
      exact ⟨hsf, hsr, hst⟩
    obtain ⟨h, hu, hv⟩ := (hKl hes).mp h
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact hu (.inl (hl.eq_of_inc h.inc_left).symm)
    · rcases hr.eq_and_eq_or_eq_and_eq h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [hu (.inl rfl), hv (.inl rfl)]
    · rcases ht.eq_and_eq_or_eq_and_eq h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [hu (.inr rfl), hv (.inr rfl)]
  -- The isomorphism `K.addLollipop s a₁ a₂ ≅ H`.
  let vm : α ⊕ Bool → α := Sum.elim id fun b ↦ cond b y p
  let em : β ⊕ Option Bool → β := Sum.elim id fun o ↦ o.elim t fun b ↦ cond b f r
  set L := K.addLollipop s a₁ a₂ with hL
  have hlink : ∀ e x z, L.IsLink e x z → H.IsLink (em e) (vm x) (vm z) := by
    rintro (e | _ | _ | _) x z h
    · rcases h with ⟨hne, u, v, h, rfl, rfl⟩ | ⟨rfl, -, h⟩
      · exact ((hKl hne).mp h).1
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hs.symm, hs]
    · obtain ⟨-, h⟩ := h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [ht, ht.symm]
    · obtain ⟨-, h⟩ := h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hr.symm, hr]
    · obtain ⟨-, rfl, rfl⟩ := h
      exact hl
  have hV : ∀ x ∈ V(L), vm x ∈ V(H) := by
    rintro x ((rfl | rfl) | ⟨u, hu, rfl⟩)
    · exact hr.right_mem
    · exact hr.left_mem
    · exact (hVK ▸ hu).1
  have hE : ∀ e ∈ E(L), em e ∈ E(H) := fun e he ↦ by
    obtain ⟨x, z, h⟩ := exists_isLink_of_mem_edgeSet he
    exact (hlink _ _ _ h).edge_mem
  let ψ : L.Hom H :=
    { vertexMap := fun x ↦ ⟨_, hV x x.prop⟩
      edgeMap := fun e ↦ ⟨_, hE e e.prop⟩
      map_isLink := fun e x z h ↦ hlink _ _ _ h }
  have hVK' : ∀ u ∈ V(K), u ≠ y ∧ u ≠ p := fun u hu ↦ by
    rw [hVK] at hu
    exact ⟨fun h ↦ hu.2 (.inl h), fun h ↦ hu.2 (.inr h)⟩
  have hbv : Function.Bijective ψ.vertexMap := by
    refine ⟨fun x x' h ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x, hx⟩ := x
      obtain ⟨x', hx'⟩ := x'
      have h' : vm x = vm x' := congrArg Subtype.val h
      clear h
      refine Subtype.ext ?_
      rcases hx with ((rfl | rfl) | ⟨u, hu, rfl⟩) <;>
        rcases hx' with ((rfl | rfl) | ⟨v, hv, rfl⟩)
      all_goals first
        | rfl
        | exact absurd h' hpy
        | exact absurd h' (Ne.symm hpy)
        | exact absurd h' (hVK' _ hv).2.symm
        | exact absurd h' (hVK' _ hv).1.symm
        | exact absurd h' (hVK' _ hu).2
        | exact absurd h' (hVK' _ hu).1
        | exact congrArg Sum.inl h'
    · obtain ⟨z, hz⟩ := z
      by_cases hzy : z = y
      · exact ⟨⟨.inr true, .inl (.inr rfl)⟩, Subtype.ext hzy.symm⟩
      by_cases hzp : z = p
      · exact ⟨⟨.inr false, .inl (.inl rfl)⟩, Subtype.ext hzp.symm⟩
      exact ⟨⟨.inl z, .inr ⟨z, hVK ▸ ⟨hz, hnot hzy hzp⟩, rfl⟩⟩, rfl⟩
  have hEL : E(L) = Sum.inl '' E(K) ∪ Set.range Sum.inr := edgeSet_addLollipop hc
  have hbe : Function.Bijective ψ.edgeMap := by
    refine ⟨fun e e' h ↦ ?_, fun e ↦ ?_⟩
    · obtain ⟨e, he⟩ := e
      obtain ⟨e', he'⟩ := e'
      have h' : em e = em e' := congrArg Subtype.val h
      clear h
      refine Subtype.ext ?_
      rw [hEL] at he he'
      rcases he with ⟨u, hu, rfl⟩ | ⟨o, rfl⟩ <;> rcases he' with ⟨v, hv, rfl⟩ | ⟨o', rfl⟩
      · exact congrArg Sum.inl h'
      · rcases o' with _ | _ | _
        exacts [absurd h' (hEK' _ hu).2.2, absurd h' (hEK' _ hu).2.1, absurd h' (hEK' _ hu).1]
      · rcases o with _ | _ | _
        exacts [absurd h'.symm (hEK' _ hv).2.2, absurd h'.symm (hEK' _ hv).2.1,
          absurd h'.symm (hEK' _ hv).1]
      · rcases o with _ | _ | _ <;> rcases o' with _ | _ | _
        all_goals first
          | rfl
          | exact absurd h' htr | exact absurd h' (Ne.symm htr)
          | exact absurd h' htf | exact absurd h' (Ne.symm htf)
          | exact absurd h' hrf | exact absurd h' (Ne.symm hrf)
    · obtain ⟨e, he⟩ := e
      have hr' : ∀ o : Option Bool, Sum.inr o ∈ E(L) := fun o ↦ by rw [hEL]; exact .inr ⟨o, rfl⟩
      by_cases hef : e = f
      · exact ⟨⟨.inr (some true), hr' _⟩, Subtype.ext hef.symm⟩
      by_cases her : e = r
      · exact ⟨⟨.inr (some false), hr' _⟩, Subtype.ext her.symm⟩
      by_cases het : e = t
      · exact ⟨⟨.inr none, hr' _⟩, Subtype.ext het.symm⟩
      by_cases hes : e = s
      · subst hes
        exact ⟨⟨.inl e, (addLollipop_isLink_inl_self hc).edge_mem⟩, rfl⟩
      obtain ⟨u, v, h⟩ := exists_isLink_of_mem_edgeSet he
      have hu := hother h hef her hes het
      have hv := hother h.symm hef her hes het
      have hKe : K.IsLink e u v := (hKl hes).mpr ⟨h, hnot hu.1 hu.2, hnot hv.1 hv.2⟩
      exact ⟨⟨.inl e, ((addLollipop_isLink_inl_of_ne hes).mpr hKe).edge_mem⟩, rfl⟩
  let φ : L.Iso H := Iso.ofHom ψ hbv hbe
  refine ⟨K, s, a₁, a₂, hc, hFV, hFE, ?_, fun x hx ↦ ?_, ?_, ⟨φ⟩⟩
  · -- `K` is connected: collapse `y` and `p` to `a₁`.
    let g : α → α := fun v ↦ if v = y ∨ v = p then a₁ else v
    have hgy : g y = a₁ := by simp [g]
    have hgp : g p = a₁ := by simp [g]
    have hgo : ∀ {v}, v ≠ y → v ≠ p → g v = v := fun h1 h2 ↦ by simp [g, h1, h2]
    have ha₁K : a₁ ∈ V(K) := hc.left_mem
    have hga : g a₁ = a₁ := hgo ha₁y ha₁
    have hf : ∀ e u v, H.IsLink e u v → K.Reachable (g u) (g v) := by
      intro e u v h
      by_cases hef : e = f
      · subst hef
        obtain rfl := (hl.eq_of_inc h.inc_left).symm
        obtain rfl := (hl.eq_of_inc h.inc_right).symm
        exact Reachable.refl (hgy ▸ ha₁K)
      by_cases her : e = r
      · subst her
        rcases hr.eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hgy, hgp]; exact Reachable.refl ha₁K
        · rw [hgy, hgp]; exact Reachable.refl ha₁K
      by_cases hes : e = s
      · subst hes
        rcases hs.eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hgp, hga]; exact Reachable.refl ha₁K
        · rw [hgp, hga]; exact Reachable.refl ha₁K
      by_cases het : e = t
      · subst het
        rcases ht.eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hgp, hgo ha₂y ha₂]; exact hc.reachable
        · rw [hgp, hgo ha₂y ha₂]; exact hc.reachable.symm
      have hu := hother h hef her hes het
      have hv := hother h.symm hef her hes het
      rw [hgo hu.1 hu.2, hgo hv.1 hv.2]
      exact ((hKl hes).mpr ⟨h, hnot hu.1 hu.2, hnot hv.1 hv.2⟩).reachable
    refine connected_iff_forall_reachable.mpr ⟨⟨a₁, ha₁K⟩, fun x z hx hz ↦ ?_⟩
    have hx' := hVK' x hx
    have hz' := hVK' z hz
    have := Reachable.of_forall_isLink g (hH.reachable (hVK ▸ hx).1 (hVK ▸ hz).1) hf
      (by rw [hgo hx'.1 hx'.2]; exact hx)
    rwa [hgo hx'.1 hx'.2, hgo hz'.1 hz'.2] at this
  · have hxL : (.inl x : α ⊕ Bool) ∈ V(L) := .inr ⟨x, hx, rfl⟩
    have hd := φ.degree_vertexEquiv ⟨.inl x, hxL⟩
    change H.degree x = L.degree (.inl x) at hd
    rw [← degree_addLollipop_inl hc x, ← hd, h3 x (hVK ▸ hx).1]
  · rw [φ.genus_eq, hL, genus_addLollipop hc]

/-- (b) The peel: a connected trivalent graph with a loop is the dumbbell or a lollipop graph on a
connected trivalent graph of genus one less. -/
theorem exists_peel [Finite V(H)] [Finite E(H)] (hH : H.Connected)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) {f : β} {y : α} (hl : H.IsLoopAt f y) :
    Nonempty ((cat 0).1.Iso H) ∨
    ∃ (K : Graph α β) (c : β) (b₁ b₂ : α), K.IsLink c b₁ b₂ ∧ Finite V(K) ∧ Finite E(K) ∧
      K.Connected ∧ (∀ x ∈ V(K), K.degree x = 3) ∧ K.genus + 1 = H.genus ∧
      Nonempty ((K.addLollipop c b₁ b₂).Iso H) := by
  obtain ⟨r, p, hr, hpy, hrf, hyE⟩ := exists_bridge_of_isLoopAt (h3 y hl.left_mem) hl
  rcases degree_three_cases (h3 p hr.right_mem) hr.symm hpy with
    ⟨s, hs, hsr, hpE⟩ | ⟨s, t, a₁, a₂, hs, ht, ha₁, ha₂, hsr, htr, hst, hpE⟩
  · exact .inl (nonempty_iso_dumbbell hH hl hr hpy hrf hyE hs hsr hpE)
  · exact .inr (exists_addLollipop_iso hH h3 hl hr hpy hrf hyE hs ht ha₁ ha₂ hsr htr hst hpE)

/-- The induction: a finite connected trivalent graph of genus `n + 2` reaches the canonical
graph `cat n` by moves, up to isomorphism. -/
theorem reachesIso_cat (n : ℕ) : ∀ (H : Graph α β) [Finite V(H)] [Finite E(H)], H.Connected →
    (∀ x ∈ V(H), H.degree x = 3) → H.genus = n + 2 → ReachesIso H (cat n).1 := by
  intro H _ _ hH h3 hg
  -- (a) Make a loop.
  obtain ⟨H₁, hm, f, y, hl⟩ := exists_reflTransGen_isLoopAt h3 hH.nonempty
  obtain ⟨hV₁, hE₁⟩ := reflTransGen_isWhiteheadMove_sets hm
  have : Finite V(H₁) := hV₁ ▸ ‹Finite V(H)›
  have : Finite E(H₁) := hE₁ ▸ ‹Finite E(H)›
  have hH₁ := reflTransGen_isWhiteheadMove_connected hm hH
  have h3₁ : ∀ x ∈ V(H₁), H₁.degree x = 3 := fun x hx ↦ by
    rw [reflTransGen_isWhiteheadMove_degree hm]
    exact h3 x (hV₁ ▸ hx)
  have hg₁ : H₁.genus = n + 2 := (reflTransGen_isWhiteheadMove_genus hm).trans hg
  have hR := ReachesIso.of_reflTransGen hm
  -- (b) Peel it.
  rcases exists_peel hH₁ h3₁ hl with hφ | ⟨K, c, b₁, b₂, hc, hFV, hFE, hK, h3K, hgK, ⟨φ⟩⟩
  · obtain ⟨φ⟩ := hφ
    obtain ⟨-, -, -, -, hg0, -⟩ := cat_spec 0
    rcases n with _ | n
    · exact hR.trans (.of_iso φ.symm)
    · have := φ.genus_eq
      omega
  have hK2 := two_le_genus_of_forall_degree_eq_three h3K ⟨b₁, hc.left_mem⟩
  rcases n with _ | n
  · omega
  -- Use the theorem in genus `n + 2` for `K`.
  obtain ⟨K', hKK', ⟨χ⟩⟩ := reachesIso_cat n K hK h3K (by omega)
  -- (c) Lift the moves of `K`, carry the lollipop to `cat n`, (d) slide it to the standard edge.
  obtain ⟨c', a₁', a₂', hc', hlift⟩ := exists_reachesIso_addLollipop_of_reflTransGen hKK' hc
  obtain ⟨c'', a₁'', a₂'', hc'', ⟨ι⟩⟩ := Iso.exists_addLollipop χ hc'
  obtain ⟨-, -, hcatC, -, -, hcatL⟩ := cat_spec n
  have hslide := reachesIso_addLollipop_of_connected hcatC hc'' hcatL
  exact hR.trans ((ReachesIso.of_iso φ.symm).trans (hlift.trans ((ReachesIso.of_iso ι).trans
    hslide)))

end WhiteheadInternal

open WhiteheadInternal in
/-- Var26, step 4 of Theorem 1 (Caporaso's linkage, cubic case): two finite connected graphs
whose vertices all have valency 3 (loops counted twice), of the same genus, are linked by
Whitehead moves up to isomorphism. Loops and parallel edges are allowed; the genus is at least 2
automatically (`Graph.two_le_genus_of_forall_degree_eq_three`). -/
theorem exists_reflTransGen_isWhiteheadMove_iso {α' β' : Type*} {H' : Graph α' β'}
    [Finite V(H)] [Finite E(H)] [Finite V(H')] [Finite E(H')] (hH : H.Connected)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hH' : H'.Connected) (h3' : ∀ x ∈ V(H'), H'.degree x = 3)
    (hg : H.genus = H'.genus) :
    ∃ K : Graph α β, Relation.ReflTransGen IsWhiteheadMove H K ∧ Nonempty (K.Iso H') := by
  have h2 := two_le_genus_of_forall_degree_eq_three h3 hH.nonempty
  obtain ⟨n, hn⟩ : ∃ n : ℕ, H.genus = n + 2 := ⟨(H.genus - 2).toNat, by omega⟩
  exact (reachesIso_cat n H hH h3 hn).trans (reachesIso_cat n H' hH' h3' (hg ▸ hn)).symm

section Examples

open WhiteheadInternal

/-- The theta graph: two vertices, three edges between them. -/
private abbrev theta : Graph (Fin 2) (Fin 3) := ofEnds fun _ ↦ (0, 1)

/-- Two parallel edges of the theta graph form a cycle with two edges. -/
example : IsCycleData theta 1 (fun i ↦ if i = 0 then 0 else 1) (fun i ↦ if i = 0 then 0 else 1) :=
  ⟨by decide, by decide, fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    exact ofEnds_isLink.mpr (.inl ⟨rfl, rfl⟩), ofEnds_isLink.mpr (.inr ⟨rfl, rfl⟩)⟩

/-- Going back along the same edge is not a cycle. -/
example : ¬ IsCycleData theta 1 (fun i ↦ if i = 0 then 0 else 1) fun _ ↦ 0 :=
  fun C ↦ absurd (C.edge_inj 0 (by omega) 1 le_rfl rfl) (by omega)

/-- The theta graph has paths with one edge but none with two (they would need three vertices). -/
example : IsPathData theta 1 (fun i ↦ if i = 0 then 0 else 1) fun _ ↦ 0 :=
  ⟨by decide, fun _ _ ↦ Set.mem_univ _, fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    exact ofEnds_isLink.mpr (.inl ⟨rfl, rfl⟩)⟩

example (v : ℕ → Fin 2) (e : ℕ → Fin 3) : ¬ IsPathData theta 2 v e := fun P ↦ by
  have := P.le_card
  simp at this

/-- One move makes a loop in the theta graph. -/
example : ∃ K, Relation.ReflTransGen IsWhiteheadMove theta K ∧ ∃ f y, K.IsLoopAt f y := by
  have h3 (x : Fin 2) : theta.degree x = 3 := by
    rw [degree_ofEnds]
    revert x
    decide
  exact exists_reflTransGen_isLoopAt (fun x _ ↦ h3 x) ⟨0, Set.mem_univ _⟩

/-- The theta graph and the dumbbell are one move apart, up to isomorphism. -/
example : ∃ K, Relation.ReflTransGen IsWhiteheadMove theta K ∧ Nonempty (K.Iso dumbbell) := by
  have h3 (x : Fin 2) : theta.degree x = 3 := by
    rw [degree_ofEnds]
    revert x
    decide
  have h01 : theta.Reachable 0 1 := IsLink.reachable (e := (0 : Fin 3))
    (ofEnds_isLink.mpr (.inl ⟨rfl, rfl⟩))
  have hC : theta.Connected := by
    refine connected_iff_forall_reachable.mpr ⟨⟨0, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
    have h0 : ∀ z : Fin 2, theta.Reachable 0 z :=
      Fin.forall_fin_two.mpr ⟨Reachable.refl (Set.mem_univ _), h01⟩
    exact (h0 x).symm.trans (h0 y)
  have hg : theta.genus = dumbbell.genus := by simp [genus_def, Set.ncard_univ]
  exact exists_reflTransGen_isWhiteheadMove_iso hC (fun x _ ↦ h3 x) dumbbell_connected
    (fun x _ ↦ dumbbell_degree x) hg

end Examples

end Graph
