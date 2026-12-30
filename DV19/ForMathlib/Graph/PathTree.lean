/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.DeleteVertex
public import DV19.ForMathlib.Graph.Leaf

/-!
# A tree with valencies at most 2 is a path

A finite tree whose vertices have valency at most 2 can be listed as a path
`B 0 –e 0– B 1 – ⋯ –e (n-1)– B n`, with every vertex and every edge listed once. The proof
deletes a leaf: what is left is such a tree, listed by induction, and the neighbour of the leaf
has valency at most 1 there, so it is an end of the list (an inner vertex has two edges).

## Main statements

* `Graph.IsTree.exists_path_enum`.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- A finite tree whose vertices have valency at most 2 is a path: its vertices and edges can be
listed, without repetition, as `B 0, …, B n` and `e 0, …, e (n-1)`, with `e i` joining `B i` and
`B (i + 1)`. -/
theorem IsTree.exists_path_enum [Finite V(G)] [Finite E(G)] (hG : G.IsTree)
    (hdeg : ∀ x ∈ V(G), G.degree x ≤ 2) :
    ∃ (n : ℕ) (B : Fin (n + 1) → α) (e : Fin n → β), Function.Injective B ∧
      Function.Injective e ∧ Set.range B = V(G) ∧ Set.range e = E(G) ∧
      ∀ i, G.IsLink (e i) (B i.castSucc) (B i.succ) := by
  classical
  have hVne : V(G).Nonempty := hG.connected.nonempty
  obtain ⟨k, hk⟩ : ∃ k, V(G).ncard = k + 1 :=
    ⟨V(G).ncard - 1, by have := (Set.ncard_pos (Set.toFinite _)).mpr hVne; omega⟩
  clear hVne
  induction k generalizing G with
  | zero =>
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hk
    have hg := ((isTree_iff_connected_and_genus_eq_zero (G := G)).mp hG).2
    rw [genus_def] at hg
    have hE : E(G) = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    refine ⟨0, fun _ ↦ x, Fin.elim0, fun i j _ ↦ Fin.ext (by omega),
      fun i ↦ i.elim0, ?_, ?_, fun i ↦ i.elim0⟩
    · rw [hx, Set.range_const]
    · rw [hE, Set.range_eq_empty]
  | succ k ih =>
    have hg := ((isTree_iff_connected_and_genus_eq_zero (G := G)).mp hG).2
    rw [genus_def] at hg
    have hEne : E(G).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have : G.Loopless := hG.isForest.loopless
    obtain ⟨f, u, z, hf, huz, hu⟩ := hG.isForest.exists_leaf hEne
    have hinc : G.incidenceSet u = {f} := by
      ext g
      exact ⟨fun hg ↦ hu g hg, fun hg ↦ (Set.mem_singleton_iff.mp hg) ▸ hf.inc_left⟩
    set G' := G.deleteVerts {u} with hG'def
    have hle : G' ≤ G := deleteVerts_le
    have : Finite V(G') := ((Set.toFinite V(G)).subset hle.vertexSet_mono).to_subtype
    have : Finite E(G') := ((Set.toFinite E(G)).subset hle.edgeSet_mono).to_subtype
    have hzu : z ≠ u := huz.symm
    have hG' : G'.IsTree := (isTree_iff_connected_and_genus_eq_zero (G := G')).mpr
      ⟨hG.connected.deleteVerts_leaf hinc hf hzu, by
        rw [genus_deleteVerts_leaf hf.left_mem hinc, genus_def]; exact hg⟩
    have hV' : V(G') = V(G) \ {u} := vertexSet_deleteVerts _ _
    have hE' : E(G') = E(G) \ {f} := by rw [edgeSet_deleteVerts_singleton, hinc]
    have hk' : V(G').ncard = k + 1 := by
      rw [hV', Set.ncard_sdiff_singleton_of_mem hf.left_mem]
      omega
    have hdegG' : ∀ x, x ≠ u → G'.degree x + (if x = z then 1 else 0) = G.degree x :=
      fun x hx ↦ degree_deleteVerts_leaf_add hinc hf hx
    have hdeg' : ∀ x ∈ V(G'), G'.degree x ≤ 2 := fun x hx ↦ by
      rw [hV'] at hx
      have := hdegG' x hx.2
      have := hdeg x hx.1
      omega
    have hz1 : G'.degree z ≤ 1 := by
      have h1 := hdegG' z hzu
      have := hdeg z hf.right_mem
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h1
      omega
    obtain ⟨n, B, e, hB, he, hBr, her, hl⟩ := ih hG' hdeg' hk'
    have : G'.Loopless := Loopless.anti hle
    -- the neighbour `z` of the leaf is an end of the list
    have hzV : z ∈ V(G') := by rw [hV']; exact ⟨hf.right_mem, hzu⟩
    obtain ⟨j, hj⟩ : z ∈ Set.range B := hBr ▸ hzV
    have hend : j.val = 0 ∨ j.val = n := by
      by_contra hno
      push Not at hno
      have h1 : G'.Inc (e ⟨j.val - 1, by omega⟩) (B j) := by
        have := (hl ⟨j.val - 1, by omega⟩).inc_right
        rwa [show (⟨j.val - 1, by omega⟩ : Fin n).succ = j from Fin.ext (by simp; omega)]
          at this
      have h2 : G'.Inc (e ⟨j.val, by omega⟩) (B j) := by
        have := (hl ⟨j.val, by omega⟩).inc_left
        rwa [show (⟨j.val, by omega⟩ : Fin n).castSucc = j from Fin.ext rfl] at this
      have hne : e ⟨j.val - 1, by omega⟩ ≠ e ⟨j.val, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val (he h); simp at this; omega
      have hsub : ({e ⟨j.val - 1, by omega⟩, e ⟨j.val, by omega⟩} : Set β) ⊆
          G'.incidenceSet (B j) := by
        rintro g (rfl | rfl)
        exacts [h1, h2]
      have hle := Set.ncard_le_ncard hsub
        ((Set.toFinite E(G')).subset (G'.incidenceSet_subset_edgeSet _))
      rw [Set.ncard_pair hne, ← incidenceCount_def, ← degree_eq_incidenceCount, hj] at hle
      omega
    -- reading the list backwards if need be, `z` comes first
    obtain ⟨B, e, hB, he, hBr, her, hl, hz0⟩ : ∃ (B : Fin (n + 1) → α) (e : Fin n → β),
        Function.Injective B ∧ Function.Injective e ∧ Set.range B = V(G') ∧
          Set.range e = E(G') ∧ (∀ i, G'.IsLink (e i) (B i.castSucc) (B i.succ)) ∧ B 0 = z := by
      rcases hend with h0 | hn
      · exact ⟨B, e, hB, he, hBr, her, hl, by rw [← hj]; congr 1; exact Fin.ext h0.symm⟩
      · refine ⟨B ∘ Fin.rev, e ∘ Fin.rev, hB.comp Fin.rev_injective, he.comp Fin.rev_injective,
          by rw [Fin.rev_surjective.range_comp]; exact hBr,
          by rw [Fin.rev_surjective.range_comp]; exact her, fun i ↦ ?_, ?_⟩
        · have := (hl i.rev).symm
          simpa only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ] using this
        · rw [Function.comp_apply, ← hj]
          congr 1
          exact Fin.ext (by simp; omega)
    -- put the leaf in front
    have huB : u ∉ Set.range B := by rw [hBr, hV']; exact fun h ↦ h.2 rfl
    have hfe : f ∉ Set.range e := by rw [her, hE']; exact fun h ↦ h.2 rfl
    refine ⟨n + 1, Fin.cons u B, Fin.cons f e, Fin.cons_injective_iff.mpr ⟨huB, hB⟩,
      Fin.cons_injective_iff.mpr ⟨hfe, he⟩, ?_, ?_, fun i ↦ ?_⟩
    · rw [Fin.range_cons, hBr, hV', Set.insert_sdiff_singleton,
        Set.insert_eq_of_mem hf.left_mem]
    · rw [Fin.range_cons, her, hE', Set.insert_sdiff_singleton,
        Set.insert_eq_of_mem hf.edge_mem]
    · induction i using Fin.cases with
      | zero => simpa [hz0] using hf
      | succ i =>
        have := ((deleteVerts_isLink _ _).mp (hl i)).1
        simpa [← Fin.succ_castSucc] using this

end Graph
