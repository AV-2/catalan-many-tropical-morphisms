/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.TwoWeightsRegrow

/-!
# At most two weights (Var26, Prop. 2.25, second item), by the proof of the paper

`DV19.GluingDatum.IsFD.edgeIndex_two_values`: the indices along an edge `h` of `H(M)` take
at most two values, `k` and `k + 1`, monotonically, for a full-dimensional `M`.

Proof (Var26, §2.6, Case 2). Neighbouring indices differ by at most `1`
(`DV19.DTMorphism.step_cases`). If the index changes twice along `h`, take two consecutive changes,
with a constant stretch between them. If the stretch has more than one edge, contract the target
edge below its last edge and regrow it (`DV19.GluingDatum.IsFD.exists_regrow_edgeIndex`): there is
another full-dimensional datum for which the two changes are one step closer. By induction on the
length of the stretch they become adjacent, against
`DV19.GluingDatum.IsFD.edgeIndex_eq_of_adjacent`. So the index changes at most once.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {g : ℤ}
  {M : GluingDatum T d}

/-- The index of the `j`-th edge of a path `e` of edges of `G`, and `0` past its end. -/
private noncomputable def pathIndex (M : GluingDatum T d) {ν : ℕ}
    (e : Fin ν → E(M.graph)) (j : ℕ) : ℕ :=
  if h : j < ν then M.toDTMorphism.edgeIndex (e ⟨j, h⟩) else 0

omit [Fintype E(T)] in
private theorem pathIndex_of_lt (M : GluingDatum T d) {ν : ℕ} (e : Fin ν → E(M.graph)) {j : ℕ}
    (h : j < ν) : pathIndex M e j = M.toDTMorphism.edgeIndex (e ⟨j, h⟩) := by
  simp only [pathIndex, h, ↓reduceDIte]

/-- Two consecutive changes of index along an edge of `H(M)`, at `p` and at `p + m + 1` with a
constant stretch of `m + 1` edges between them, do not occur in a full-dimensional datum. By
induction on `m`, over all data at once: for `m = 0` the changes are adjacent
(`IsFD.edgeIndex_eq_of_adjacent`); otherwise contracting and regrowing the last target edge of the
stretch gives another datum with a stretch one edge shorter (`IsFD.exists_regrow_edgeIndex`). -/
private theorem no_two_changes (m : ℕ) : ∀ {α β : Type} {T : Graph α β} [T.Loopless]
    [Fintype E(T)] (M : GluingDatum T d), M.IsFD g → ∀ (h : E(combinatorialType M.graph)) {ν : ℕ}
    (B : Fin (ν + 1) → V(M.graph)) (e : Fin ν → E(M.graph)), Function.Injective e →
    (∀ i, M.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val) →
    (∀ x, x ∈ h.val ↔ ∃ i, (e i).val = x) → ∀ p, p + m + 2 < ν →
    pathIndex M e p ≠ pathIndex M e (p + 1) →
    pathIndex M e (p + m + 1) ≠ pathIndex M e (p + m + 2) →
    (∀ j, p < j → j ≤ p + m + 1 → pathIndex M e j = pathIndex M e (p + 1)) → False := by
  induction m with
  | zero =>
    intro α β T _ _ M hM h ν B e he hlink hh p hp h1 h2 _
    simp only [Nat.add_zero] at hp h2
    rcases IsFD.edgeIndex_eq_of_adjacent hM h B e he hlink hh hp with h3 | h3
    · rw [pathIndex_of_lt M e (by omega), pathIndex_of_lt M e (by omega)] at h1
      exact h1 h3
    · rw [pathIndex_of_lt M e (by omega), pathIndex_of_lt M e hp] at h2
      exact h2 h3
  | succ m ih =>
    intro α β T _ _ M hM h ν B e he hlink hh p hp h1 h2 hcon
    classical
    have hi : p + m + 1 + 2 < ν := by omega
    have : Finite V(T) := M.finite_vertexSet.to_subtype
    have heq : pathIndex M e (p + m + 1) = pathIndex M e (p + m + 1 + 1) := by
      rw [hcon (p + m + 1) (by omega) (by omega), hcon (p + m + 1 + 1) (by omega) (by omega)]
    have hne : pathIndex M e (p + m + 1 + 1) ≠ pathIndex M e (p + m + 1 + 2) := h2
    have hcard : Fintype.card E(T) = Nat.card E(combinatorialType M.graph) := hM.card_edgeSet_eq
    let L : M.Labelling (Nat.card E(combinatorialType M.graph))
        (Nat.card E(combinatorialType M.graph)) :=
      ⟨Fintype.equivFinOfCardEq hcard, Finite.equivFin _⟩
    set t := M.toDTMorphism.edgeMap (e ⟨p + m + 1 + 1, by omega⟩) with ht
    have : (T.contract {t.val}).Loopless := (M.isTree.contract _).loopless
    obtain ⟨M₀, N, -, hN, ⟨h', B', e', -, he', hlink', hh', -, hidx⟩, -⟩ :=
      IsFD.exists_regrow_edgeIndex hM L h B e he hlink hh hi
        (by rw [← pathIndex_of_lt M e, ← pathIndex_of_lt M e]; exact heq)
        (by rw [← pathIndex_of_lt M e, ← pathIndex_of_lt M e]; exact hne) ht
    have hnew : ∀ j, j < ν → pathIndex N.datum e' j =
        if j = p + m + 1 + 1 then pathIndex M e (p + m + 1 + 2) else pathIndex M e j := by
      intro j hj
      rw [pathIndex_of_lt N.datum e' hj, hidx ⟨j, hj⟩, pathIndex_of_lt M e hi,
        pathIndex_of_lt M e hj]
    have hsame : ∀ j, j ≤ p + m + 1 → pathIndex N.datum e' j = pathIndex M e j := fun j hj ↦ by
      rw [hnew j (by omega), ite_eq_right (by omega)]
    refine ih N.datum hN h' B' e' he' hlink' hh' p (by omega) ?_ ?_ fun j hj hj' ↦ ?_
    · rwa [hsame p (by omega), hsame (p + 1) (by omega)]
    · rw [show p + m + 2 = p + m + 1 + 1 by omega, hsame (p + m + 1) le_rfl,
        hnew (p + m + 1 + 1) (by omega), ite_eq_left rfl, heq]
      exact hne
    · rw [hsame j hj', hsame (p + 1) (by omega), hcon j hj (by omega)]

/-- Var26, Prop. 2.25, second item. Let `M` be full-dimensional and let the edge `h` of `H(M)` be
the path `B 0 –e 0– B 1 – ⋯ –e (ν-1)– B ν` of edges of `G`. The indices of the `e i` take at most
two values, `k` and `k + 1`, and vary monotonically along `h`. The proof is the one of
the paper, by contracting and regrowing. -/
theorem IsFD.edgeIndex_two_values (hM : M.IsFD g) (h : E(combinatorialType M.graph))
    {ν : ℕ} (B : Fin (ν + 1) → V(M.graph)) (e : Fin ν → E(M.graph)) (he : Function.Injective e)
    (hlink : ∀ i, M.graph.IsLink (e i).val (B i.castSucc).val (B i.succ).val)
    (hh : ∀ x, x ∈ h.val ↔ ∃ i, (e i).val = x) :
    ∃ k : ℕ, (∀ i, M.toDTMorphism.edgeIndex (e i) = k ∨ M.toDTMorphism.edgeIndex (e i) = k + 1) ∧
      (Monotone (fun i ↦ M.toDTMorphism.edgeIndex (e i)) ∨
        Antitone (fun i ↦ M.toDTMorphism.edgeIndex (e i))) := by
  classical
  have hmin := hM.isRigidMinimal
  have hG := M.connected_graph
  have hT := M.isTree
  have hcm := hmin.isChangeMinimal
  have hfr := hmin.hasFullRank
  have hdng := DTMorphism.IsChangeMinimal.danglingNoGlue M.toDTMorphism hG hcm hfr
  have : Finite E(T) := Finite.of_fintype _
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  -- with an edge above an edge at a leaf, every index is 1 (the first item)
  by_cases hleaf : ∃ j, ∃ w : V(T), T.Inc (M.toDTMorphism.edgeMap (e j)).val w.val ∧
      T.degree w.val = 1
  · have h1 := (IsFD.edgeIndex_eq_one_of_leaf hM h B e he hlink hh hleaf).1
    exact ⟨1, fun i ↦ .inl (h1 i), .inl fun i j _ ↦ by simp only [h1, le_refl]⟩
  push Not at hleaf
  have hmemh : ∀ j, (e j).val ∈ h.val := fun j ↦ (hh _).mpr ⟨j, rfl⟩
  have hloop : ∀ x, ¬ (combinatorialType M.graph).IsLoopAt h.val x := by
    intro x hx
    obtain ⟨s, ⟨w, hw, hw1⟩, hall⟩ :=
      M.toDTMorphism.exists_leafEdge_of_isLoopAt hG hT hcm hfr hx
    obtain ⟨e₀, he₀, hch⟩ := exists_eq_chain_of_mem_edgeSet h.prop
    obtain ⟨j, -⟩ := (hh e₀).mp (hch ▸ mem_chain_self he₀)
    exact hleaf j w ((hall _ (hmemh j)).symm ▸ hw) hw1
  -- neighbouring indices differ by at most 1
  have hstep : ∀ i, i + 1 < ν → pathIndex M e i = pathIndex M e (i + 1) ∨
      pathIndex M e i + 1 = pathIndex M e (i + 1) ∨
      pathIndex M e (i + 1) + 1 = pathIndex M e i := by
    intro i hi
    rw [pathIndex_of_lt M e hi, pathIndex_of_lt M e (by omega : i < ν)]
    have hab : e ⟨i, by omega⟩ ≠ e ⟨i + 1, hi⟩ := fun h1 ↦ by
      have := Fin.val_eq_of_eq (he h1)
      simp at this
    obtain ⟨hA, hA2⟩ := DTMorphism.ndEdges_eq_pair_of_not_isLoopAt hloop hab (hmemh _) (hmemh _)
      (hlink ⟨i, by omega⟩).inc_right (hlink ⟨i + 1, hi⟩).inc_left
    have hnd : M.graph.ndDegree (B ⟨i + 1, by omega⟩).val = 2 := by
      rw [ndDegree, ← degree_eq_incidenceCount]
      exact hA2
    rcases DTMorphism.step_cases hcm hdng hab hA hnd with ⟨-, -, h1⟩ | ⟨-, -, -, h1⟩ | ⟨h1, -⟩
    · exact .inl h1
    · rcases h1 with h1 | h1
      · exact .inr (.inr h1.symm)
      · exact .inr (.inl h1.symm)
    · exact absurd h1 (hleaf _ _ (M.toDTMorphism.map_inc (hlink ⟨i, by omega⟩).inc_right))
  -- the index changes at most once
  have key : ∀ p q, p < q → q + 1 < ν → pathIndex M e p ≠ pathIndex M e (p + 1) →
      pathIndex M e q ≠ pathIndex M e (q + 1) → False := by
    intro p q hpq hq hp hqne
    have hex : ∃ r, p < r ∧ r + 1 < ν ∧ pathIndex M e r ≠ pathIndex M e (r + 1) :=
      ⟨q, hpq, hq, hqne⟩
    obtain ⟨hpr, hr, hrne⟩ := Nat.find_spec hex
    have hmin' : ∀ r, p < r → r < Nat.find hex → pathIndex M e r = pathIndex M e (r + 1) := by
      intro r h1 h2
      by_contra h3
      exact Nat.find_min hex h2 ⟨h1, by omega, h3⟩
    have hcon : ∀ j, p < j → j ≤ Nat.find hex → pathIndex M e j = pathIndex M e (p + 1) := by
      intro j hj
      induction j, (show p + 1 ≤ j by omega) using Nat.le_induction with
      | base => exact fun _ ↦ rfl
      | succ j hj' ih =>
        intro hj2
        rw [← hmin' j (by omega) (by omega)]
        exact ih (by omega) (by omega)
    have hm : p + (Nat.find hex - p - 1) + 1 = Nat.find hex := by omega
    have hm' : p + (Nat.find hex - p - 1) + 2 = Nat.find hex + 1 := by omega
    exact no_two_changes (Nat.find hex - p - 1) M hM h B e he hlink hh p (hm' ▸ hr) hp
      (by rw [hm, hm']; exact hrne) (fun j hj hj' ↦ hcon j hj (hm ▸ hj'))
  have huniq : ∀ i j, i + 1 < ν → j + 1 < ν → pathIndex M e i ≠ pathIndex M e (i + 1) →
      pathIndex M e j ≠ pathIndex M e (j + 1) → i = j := by
    intro i j hi hj h1 h2
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact (key i j hlt hj h1 h2).elim
    · rfl
    · exact (key j i hlt hi h2 h1).elim
  obtain ⟨k, hk, hmono⟩ := exists_two_values_of_unique_change _ hstep huniq
  have hpi : ∀ i : Fin ν, pathIndex M e i.val = M.toDTMorphism.edgeIndex (e i) :=
    fun i ↦ pathIndex_of_lt M e i.isLt
  refine ⟨k, fun i ↦ hpi i ▸ hk i.val i.isLt, ?_⟩
  rcases hmono with h1 | h1
  · exact .inl fun i j hij ↦ by
      have := h1 i.val j.val hij j.isLt
      rwa [hpi, hpi] at this
  · exact .inr fun i j hij ↦ by
      have := h1 i.val j.val hij j.isLt
      rwa [hpi, hpi] at this

end GluingDatum

end DV19
