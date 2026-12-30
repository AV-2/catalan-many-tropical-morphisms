/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.WhiteheadConnect
public import DV19.ForMathlib.Graph.OfEnds
public import DV19.ForMathlib.Graph.Degree

/-!
# Small graphs of genus two

Var26, Ex. 3.4 (`ex-genus2`) works with the two trees with three edges and the two trivalent
graphs of genus 2. We classify both, as isomorphisms from graphs given by their edge ends
(`Graph.ofEnds`):
* a tree with three edges is the star, ends `(0, t + 1)`, or the path, ends `(t, t + 1)`
  (`Graph.IsTree.nonempty_iso_star_or_path`);
* a connected graph of genus 2 whose vertices all have valency 3 is the theta graph (three edges
  between two vertices) or the dumbbell (a loop at each end of a bridge)
  (`Graph.nonempty_iso_theta_or_dumbbell`).

## Main statements

* `Graph.IsTree.nonempty_iso_star_or_path`.
* `Graph.nonempty_iso_theta_or_dumbbell`.
-/

@[expose] public section

open Finset

namespace Graph

variable {α β : Type*} {T H : Graph α β}

/-- A tree with three edges is the star with three leaves or the path with three edges. -/
theorem IsTree.nonempty_iso_star_or_path [Finite V(T)] (hT : T.IsTree) (hE : E(T).ncard = 3) :
    Nonempty ((ofEnds fun t : Fin 3 ↦ ((0 : Fin 4), t.succ)).Iso T) ∨
      Nonempty ((ofEnds fun t : Fin 3 ↦ (t.castSucc, t.succ)).Iso T) := by
  classical
  have : Finite E(T) := (Set.finite_of_ncard_pos (by omega)).to_subtype
  have := hT.loopless
  have hg := ((isTree_iff_connected_and_genus_eq_zero T).mp hT).2
  rw [genus_def, hE] at hg
  have hV : V(T).ncard = 4 := by omega
  have hdeg : ∀ x, T.degree x = (T.incidenceSet x).ncard := fun x ↦ by
    rw [degree_eq_incidenceCount, incidenceCount_def]
  have hpar : ∀ {e f : β} {x y : α}, T.IsLink e x y → T.IsLink f x y → e = f :=
    fun he hf ↦ (hT.isForest.eq_of_isLink he hf).symm
  have hnl : ∀ {e : β} {x y : α}, T.IsLink e x y → y ≠ x := fun he h ↦
    T.not_isLoopAt _ _ (h ▸ he)
  -- a set of at most three vertices closed under links misses a vertex
  have hsmall : ∀ S : Set α, S.Finite → S.ncard < 4 →
      (∀ e x z, T.IsLink e x z → x ∈ S → z ∈ S) → ∀ x ∈ S, x ∉ V(T) := by
    intro S hS hS4 hcl x hxS hx
    have hsub : V(T) ⊆ S := fun z hz ↦
      WhiteheadInternal.Connected.mem_of_forall_isLink hT.connected hcl hx hxS hz
    have := Set.ncard_le_ncard hsub hS
    omega
  -- `n` distinct vertices (or edges) among `n` fill the set
  have hrange : ∀ {n : ℕ} {S : Set α} (f : Fin n → α), f.Injective →
      (∀ i, f i ∈ S) → S.Finite → S.ncard = n → Set.range f = S := by
    intro n S f hf hfS hS hSn
    refine Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hfS) ?_ hS
    rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin, hSn]
  have hrangeE : ∀ {n : ℕ} {S : Set β} (f : Fin n → β), f.Injective →
      (∀ i, f i ∈ S) → S.Finite → S.ncard = n → Set.range f = S := by
    intro n S f hf hfS hS hSn
    refine Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hfS) ?_ hS
    rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin, hSn]
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, hE3⟩ := Set.ncard_eq_three.mp hE
  have hsE : ∀ e ∈ E(T), e = t₁ ∨ e = t₂ ∨ e = t₃ := fun e he ↦ by
    rw [hE3] at he
    simpa using he
  have ht₁ : t₁ ∈ E(T) := hE3 ▸ by simp
  have ht₂ : t₂ ∈ E(T) := hE3 ▸ by simp
  have ht₃ : t₃ ∈ E(T) := hE3 ▸ by simp
  by_cases h3 : ∃ c ∈ V(T), 3 ≤ (T.incidenceSet c).ncard
  · -- the star: all three edges meet `c`
    left
    obtain ⟨c, hc, hc3⟩ := h3
    have hIc : T.incidenceSet c = E(T) := Set.eq_of_subset_of_ncard_le
      (T.incidenceSet_subset_edgeSet c) (by omega) (Set.toFinite _)
    have hl : ∀ t ∈ E(T), ∃ l, T.IsLink t c l := fun t ht ↦ by
      rw [← hIc] at ht
      exact ht
    obtain ⟨l₁, hl₁⟩ := hl t₁ ht₁
    obtain ⟨l₂, hl₂⟩ := hl t₂ ht₂
    obtain ⟨l₃, hl₃⟩ := hl t₃ ht₃
    have d12 : l₁ ≠ l₂ := fun h ↦ h12 (hpar hl₁ (h ▸ hl₂))
    have d13 : l₁ ≠ l₃ := fun h ↦ h13 (hpar hl₁ (h ▸ hl₃))
    have d23 : l₂ ≠ l₃ := fun h ↦ h23 (hpar hl₂ (h ▸ hl₃))
    have c1 := hnl hl₁
    have c2 := hnl hl₂
    have c3 := hnl hl₃
    refine ⟨Classical.choice (nonempty_iso_ofEnds (f := ![c, l₁, l₂, l₃]) (g := ![t₁, t₂, t₃])
      ?_ ?_ ?_ ?_ ?_)⟩
    · simp [Function.Injective, Fin.forall_fin_succ, c1, c2, c3, Ne.symm c1, Ne.symm c2,
        Ne.symm c3, d12, d13, d23, Ne.symm d12, Ne.symm d13, Ne.symm d23]
    · simp [Function.Injective, Fin.forall_fin_succ, h12, h13, h23, Ne.symm h12, Ne.symm h13,
        Ne.symm h23]
    · refine hrange _ ?_ ?_ (Set.toFinite _) hV
      · simp [Function.Injective, Fin.forall_fin_succ, c1, c2, c3, Ne.symm c1, Ne.symm c2,
          Ne.symm c3, d12, d13, d23, Ne.symm d12, Ne.symm d13, Ne.symm d23]
      · simp [Fin.forall_fin_succ, hc, hl₁.right_mem, hl₂.right_mem, hl₃.right_mem]
    · refine hrangeE _ ?_ ?_ (Set.toFinite _) hE
      · simp [Function.Injective, Fin.forall_fin_succ, h12, h13, h23, Ne.symm h12, Ne.symm h13,
          Ne.symm h23]
      · simp [Fin.forall_fin_succ, ht₁, ht₂, ht₃]
    · simp [Fin.forall_fin_succ, hl₁, hl₂, hl₃]
  · -- the path: walk from a leaf
    right
    push Not at h3
    have hle : ∀ x ∈ V(T), (T.incidenceSet x).ncard ≤ 2 := fun x hx ↦ by
      have := h3 x hx
      omega
    have hinc : ∀ x ∈ V(T), ∃ e, T.Inc e x := by
      intro x hx
      by_contra! hno
      refine hsmall {x} (Set.toFinite _) (by simp) (fun e u z he hu ↦ ?_) x rfl hx
      rw [Set.mem_singleton_iff] at hu
      subst hu
      exact absurd he.inc_left (hno e)
    -- a leaf
    obtain ⟨v₀, hv₀, hv₀1⟩ : ∃ x ∈ V(T), (T.incidenceSet x).ncard = 1 := by
      by_contra! hno
      have h2 : ∀ x ∈ (Set.toFinite V(T)).toFinset, 2 ≤ T.degree x := fun x hx ↦ by
        rw [Set.Finite.mem_toFinset] at hx
        obtain ⟨e, he⟩ := hinc x hx
        have hpos : 0 < (T.incidenceSet x).ncard :=
          (Set.ncard_pos (T.finite_incidenceSet x)).mpr ⟨e, he⟩
        have := hno x hx
        rw [hdeg]
        omega
      have hs := T.sum_toFinset_degree
      have := Finset.card_nsmul_le_sum _ _ _ h2
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite V(T)), hV, hs, hE] at this
      simp only [smul_eq_mul] at this
      omega
    obtain ⟨a, hIa⟩ := Set.ncard_eq_one.mp hv₀1
    have hI₀ : ∀ e, T.Inc e v₀ → e = a := fun e he ↦ by
      have : e ∈ T.incidenceSet v₀ := he
      rw [hIa] at this
      exact this
    obtain ⟨v₁, ha⟩ : T.Inc a v₀ := by
      have : a ∈ T.incidenceSet v₀ := hIa ▸ rfl
      exact this
    have d01 := hnl ha
    -- the second edge at `v₁`
    obtain ⟨b, hb₁, hba⟩ : ∃ b, T.Inc b v₁ ∧ b ≠ a := by
      by_contra! hno
      refine hsmall {v₀, v₁} (Set.toFinite _)
        ((Set.ncard_insert_le _ _).trans_lt (by rw [Set.ncard_singleton]; omega))
        (fun e x z he hx ↦ ?_) v₀ (by simp) hv₀
      rcases hx with rfl | rfl
      · obtain rfl := hI₀ e he.inc_left
        simp [ha.right_unique he]
      · obtain rfl := hno e he.inc_left
        simp [ha.symm.right_unique he]
    obtain ⟨v₂, hb⟩ := hb₁
    have d12 := hnl hb
    have hI₁ : ∀ e, T.Inc e v₁ → e = a ∨ e = b := by
      have hsub : ({a, b} : Set β) ⊆ T.incidenceSet v₁ := by
        rintro e (rfl | rfl)
        exacts [ha.inc_right, hb.inc_left]
      have heq := Set.eq_of_subset_of_ncard_le hsub
        (by rw [Set.ncard_pair (Ne.symm hba)]; exact hle v₁ ha.right_mem)
        (T.finite_incidenceSet v₁)
      intro e he
      have : e ∈ T.incidenceSet v₁ := he
      rw [← heq] at this
      simpa using this
    have d02 : v₂ ≠ v₀ := fun h ↦ hba (hI₀ b (h ▸ hb.inc_right))
    -- the second edge at `v₂`
    obtain ⟨c, hc₂, hcb⟩ : ∃ c, T.Inc c v₂ ∧ c ≠ b := by
      by_contra! hno
      refine hsmall {v₀, v₁, v₂} (Set.toFinite _)
        ((Set.ncard_insert_le _ _).trans_lt (by
          have := Set.ncard_insert_le v₁ {v₂}; rw [Set.ncard_singleton] at this; omega))
        (fun e x z he hx ↦ ?_) v₀ (by simp) hv₀
      rcases hx with rfl | rfl | rfl
      · obtain rfl := hI₀ e he.inc_left
        simp [ha.right_unique he]
      · rcases hI₁ e he.inc_left with rfl | rfl
        · simp [ha.symm.right_unique he]
        · simp [hb.right_unique he]
      · obtain rfl := hno e he.inc_left
        simp [hb.symm.right_unique he]
    obtain ⟨v₃, hc⟩ := hc₂
    have hca : c ≠ a := by
      rintro rfl
      rcases hc.inc_left.eq_or_eq_of_isLink ha with h | h
      exacts [d02 h, d12.symm (h ▸ rfl)]
    have d23 := hnl hc
    have d13 : v₃ ≠ v₁ := fun h ↦ by
      rcases hI₁ c (h ▸ hc.inc_right) with h' | h'
      exacts [hca h', hcb h']
    have d03 : v₃ ≠ v₀ := fun h ↦ hca (hI₀ c (h ▸ hc.inc_right))
    have hv₁ := ha.right_mem
    have hv₂ := hb.right_mem
    have hv₃ := hc.right_mem
    have hEabc : E(T) = {a, b, c} := by
      symm
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro e (rfl | rfl | rfl)
        exacts [ha.edge_mem, hb.edge_mem, hc.edge_mem]
      · rw [hE, Set.ncard_insert_of_notMem (by simp [Ne.symm hba, Ne.symm hca]),
          Set.ncard_pair (Ne.symm hcb)]
    have ha' := ha.edge_mem
    have hb' := hb.edge_mem
    have hc' := hc.edge_mem
    refine ⟨Classical.choice (nonempty_iso_ofEnds (f := ![v₀, v₁, v₂, v₃]) (g := ![a, b, c])
      ?_ ?_ ?_ ?_ ?_)⟩
    · simp [Function.Injective, Fin.forall_fin_succ, d01, d02, d03, d12, d13, d23, Ne.symm d01,
        Ne.symm d02, Ne.symm d03, Ne.symm d12, Ne.symm d13, Ne.symm d23]
    · simp [Function.Injective, Fin.forall_fin_succ, hba, hca, hcb, Ne.symm hba, Ne.symm hca,
        Ne.symm hcb]
    · refine hrange _ ?_ ?_ (Set.toFinite _) hV
      · simp [Function.Injective, Fin.forall_fin_succ, d01, d02, d03, d12, d13, d23,
          Ne.symm d01, Ne.symm d02, Ne.symm d03, Ne.symm d12, Ne.symm d13, Ne.symm d23]
      · simp [Fin.forall_fin_succ, hv₀, hv₁, hv₂, hv₃]
    · refine hrangeE _ ?_ ?_ (Set.toFinite _) hE
      · simp [Function.Injective, Fin.forall_fin_succ, hba, hca, hcb, Ne.symm hba, Ne.symm hca,
          Ne.symm hcb]
      · simp [Fin.forall_fin_succ, ha', hb', hc']
    · simp [Fin.forall_fin_succ, ha, hb, hc]

/-- A connected graph of genus 2 whose vertices all have valency 3 is the theta graph (three edges
between two vertices) or the dumbbell (a loop at each end of a bridge). -/
theorem nonempty_iso_theta_or_dumbbell [Finite V(H)] [Finite E(H)] (hH : H.Connected)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hg : H.genus = 2) :
    Nonempty ((ofEnds fun _ : Fin 3 ↦ ((0 : Fin 2), (1 : Fin 2))).Iso H) ∨
      Nonempty ((ofEnds ![((0 : Fin 2), (1 : Fin 2)), (0, 0), (1, 1)]).Iso H) := by
  classical
  by_cases hl : ∃ f y, H.IsLoopAt f y
  · obtain ⟨f, y, hl⟩ := hl
    rcases WhiteheadInternal.exists_peel hH h3 hl with h | ⟨K, c, b₁, b₂, -, hVK, hEK, hK, h3K,
      hgK, -⟩
    · exact .inr h
    · have := two_le_genus_of_forall_degree_eq_three h3K hK.nonempty
      omega
  push Not at hl
  have hs := H.sum_toFinset_degree
  rw [Finset.sum_congr rfl fun x hx ↦ h3 x ((Set.toFinite _).mem_toFinset.mp hx),
    Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ (Set.toFinite V(H))] at hs
  rw [genus_def] at hg
  have hV : V(H).ncard = 2 := by omega
  have hE : E(H).ncard = 3 := by omega
  obtain ⟨u, w, huw, hVuw⟩ := Set.ncard_eq_two.mp hV
  obtain ⟨a, b, c, hab, hac, hbc, hEabc⟩ := Set.ncard_eq_three.mp hE
  have hlink : ∀ e ∈ E(H), H.IsLink e u w := by
    intro e he
    obtain ⟨x, z, hxz⟩ := exists_isLink_of_mem_edgeSet he
    have hx := hxz.left_mem
    have hz := hxz.right_mem
    rw [hVuw] at hx hz
    have hxz' : x ≠ z := fun h ↦ hl e x (h ▸ hxz)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
    exacts [absurd rfl hxz', hxz, hxz.symm, absurd rfl hxz']
  have ha : a ∈ E(H) := hEabc ▸ by simp
  have hb : b ∈ E(H) := hEabc ▸ by simp
  have hc : c ∈ E(H) := hEabc ▸ by simp
  refine .inl (nonempty_iso_ofEnds (f := ![u, w]) (g := ![a, b, c]) ?_ ?_ ?_ ?_ ?_)
  · simp [Function.Injective, Fin.forall_fin_two, huw, Ne.symm huw]
  · simp [Function.Injective, Fin.forall_fin_succ, hab, hac, hbc, Ne.symm hab, Ne.symm hac,
      Ne.symm hbc]
  · rw [hVuw]
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · rw [hEabc]
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Set.mem_insert_iff, Set.mem_singleton_iff, IsEmpty.exists_iff, or_false]
    tauto
  · simp [Fin.forall_fin_succ, hlink a ha, hlink b hb, hlink c hc]

end Graph
