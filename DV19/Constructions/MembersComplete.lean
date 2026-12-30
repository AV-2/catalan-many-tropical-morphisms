/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.Lemma83
public import DV19.Constructions.MembersUnique
public import DV19.Constructions.W2Unique

/-!
# Lemma 83 as in the paper: the listed members are all of `P*(M₀)`

DV19, Lemma 83: "every member of `P*(M₀)` is isomorphic to some `M^(q)`". `balancing_self`
(Constructions/Lemma83) lists members for the slots of §6.7 with `M` in its own slot; here each
case adds completeness, and `DV19.GluingDatum.balancing` is Lemma 83 as in the paper. A member
`M'` of `P*(M₀)` is a `CompatibleMember` (its limit is `M₀`, and Remark 72 gives a compatible
labelling: `DV19.GluingDatum.exists_compatibleMember_of_inPStar`); by the C rows it lies in one
of the listed slots, and by the U rows (`members_unique`) it is isomorphic to the member listed
there.

## Main statements

* `DV19.GluingDatum.exists_compatibleMember_of_inPStar`.
* `DV19.GluingDatum.W4.exists_members_complete` (Case {w4}),
  `DV19.GluingDatum.W3.exists_members_complete` (Case {w3}),
  `DV19.GluingDatum.W2.exists_members_complete` (Case {w2}).
* `DV19.GluingDatum.balancing`: Lemma 83 (at `α β : Type`, like `CompatibleMember`).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

omit [(T.contract {t.val}).Loopless] in
/-- DV19, §6.1 with Remark 72: every member `M'` of `P*(M₀)` is a `CompatibleMember`: its limit
is isomorphic to `M₀`, and the labelling `L` of `M` induces a labelling of `M'` compatible with
`L` through that isomorphism. -/
theorem exists_compatibleMember_of_inPStar (L : M.Labelling m m) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m) {α' β' : Type} {T' : Graph α' β'}
    [T'.Loopless] [Fintype E(T')] {M' : GluingDatum T' d} (hM' : M'.InPStar g M₀) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit), N.datum.InPStar g M₀ ∧
      CompatibleVia L N.labelling f ∧ Nonempty (N.datum.Iso M') := by
  obtain ⟨hPF, t', M'₀, hlim, ⟨e⟩⟩ := id hM'
  have : (T'.contract {t'.val}).Loopless := M'₀.isTree.loopless
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hg₂ : M'₀.graph.genus = M'.graph.genus := by
    rw [← e.toGraphIso.genus_eq, hg, hPM.2.1, hPF.2.1]
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hm₂ : Nat.card E(combinatorialType M'.graph) = m := by
    have h1 := hPF.2.2.2.2.2.2
    have h2 := hPM.2.2.2.2.2.2
    rw [hHm] at h2
    omega
  obtain ⟨L₂, hL, hV⟩ := Labelling.exists_compatibleAt_via L h hlim e.symm hg hg₂ (by omega) hm₂
  let N : CompatibleMember L M₀ :=
    { V := α'
      E := β'
      tree := T'
      datum := M'
      labelling := L₂
      edge := t'
      limit := M'₀
      compatibleAt := hL }
  exact ⟨N, e.symm, hM', hV, ⟨Iso.refl M'⟩⟩

namespace W4

variable {u v : V(T)}

/-- DV19, Lemma 83, Case {w4} as in the paper: the three members of `W4.exists_members_self`
(the splits `{a, b}`, `{a, c₁}`, `{a, c₂}` of the four edges at `w₀`) are, up to isomorphism, all of
`P*(M₀)`: a member splits the edges at `w₀` into two pairs (`members_complete`), the end of its
contracted edge that gets `a` gets one of these pairs, and the U row (`members_unique`) identifies
it with the member of that split. -/
theorem exists_members_complete (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (huv : T.IsLink t.val u.val v.val) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 4) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (K : Fin r → ℕ),
      (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧
      (∀ (α' β' : Type) (T' : Graph α' β') [T'.Loopless] [Fintype E(T')]
        (M' : GluingDatum T' d), M'.InPStar g M₀ → ∃ q, Nonempty ((N q).datum.Iso M')) ∧
      ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 := by
  classical
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1 := by omega
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  set N₀ := CompatibleMember.self L h hm
  have hN₀ : N₀.datum.InPStar g M₀ := InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩
  -- `M`'s split at `u`: two of the four edges at `w₀`
  obtain ⟨a, b, hab, hS⟩ := Set.ncard_eq_two.mp
    (members_complete hw N₀ hN₀ (Iso.refl M₀) u huv.inc_left)
  have hE4 : (edgesAt t u).ncard = 4 := W3.ncard_edgesAt.trans hw
  have haE : a ∈ edgesAt t u := by
    have : a ∈ N₀.side (Iso.refl M₀) u ∩ edgesAt t u := by rw [hS]; exact Set.mem_insert _ _
    exact this.2
  have hbE : b ∈ edgesAt t u := by
    have : b ∈ N₀.side (Iso.refl M₀) u ∩ edgesAt t u := by
      rw [hS]; exact Set.mem_insert_of_mem _ rfl
    exact this.2
  have hpair : ({a, b} : Set E(T.contract {t.val})) ⊆ edgesAt t u := by
    rintro _ (rfl | rfl)
    exacts [haE, hbE]
  obtain ⟨c₁, c₂, hc12, hC⟩ := Set.ncard_eq_two.mp (show (edgesAt t u \ {a, b}).ncard = 2 by
    rw [Set.ncard_sdiff hpair (Set.toFinite _), Set.ncard_pair hab, hE4])
  have hc₁ : c₁ ∈ edgesAt t u \ {a, b} := hC ▸ Set.mem_insert _ _
  have hc₂ : c₂ ∈ edgesAt t u \ {a, b} := hC ▸ Set.mem_insert_of_mem _ rfl
  have hsplit : ∀ c ∈ edgesAt t u \ {a, b}, ({a, c} : Set _) ⊆ edgesAt t u ∧
      ({a, c} : Set E(T.contract {t.val})).ncard = 2 := fun c hc ↦
    ⟨by rintro _ (rfl | rfl); exacts [haE, hc.1],
      Set.ncard_pair fun h' ↦ hc.2 (.inl h'.symm)⟩
  -- the members for the splits `{a, c₁}` and `{a, c₂}`
  obtain ⟨N₁, f₁, x₁, hN₁, hf₁, hx₁, hS₁⟩ :=
    members_exist h huv hM hg hH hw L {a, c₁} (hsplit c₁ hc₁).1 (hsplit c₁ hc₁).2
  obtain ⟨N₂, f₂, x₂, hN₂, hf₂, hx₂, hS₂⟩ :=
    members_exist h huv hM hg hH hw L {a, c₂} (hsplit c₂ hc₂).1 (hsplit c₂ hc₂).2
  let F : Fin 3 → Σ N : CompatibleMember L M₀, M₀.Iso N.limit :=
    ![⟨N₀, Iso.refl M₀⟩, ⟨N₁, f₁⟩, ⟨N₂, f₂⟩]
  let s : Fin 3 → E(T.contract {t.val}) := ![b, c₁, c₂]
  have hb1 : b ≠ c₁ := fun h' ↦ hc₁.2 (.inr h'.symm)
  have hb2 : b ≠ c₂ := fun h' ↦ hc₂.2 (.inr h'.symm)
  have hs : Function.Injective s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [edgeSet_contract, Fin.isValue, Fin.mk_one, Fin.reduceEq, Fin.reduceFinMk,
        Fin.zero_eta, Matrix.cons_val, one_ne_zero, zero_ne_one, s] at hij ⊢
    all_goals first
      | exact hb1 hij | exact hb2 hij | exact hc12 hij
      | exact hb1 hij.symm | exact hb2 hij.symm | exact hc12 hij.symm
  have hs' : ∀ q, s q ∈ edgesAt t u ∧ s q ≠ a := by
    intro q
    fin_cases q
    · exact ⟨hbE, Ne.symm hab⟩
    · exact ⟨hc₁.1, fun h' ↦ hc₁.2 (.inl h')⟩
    · exact ⟨hc₂.1, fun h' ↦ hc₂.2 (.inl h')⟩
  have hbal := balance h huv hM hg hH hw a haE s hs hs' (fun q ↦ (F q).1)
    (fun q ↦ by fin_cases q; exacts [hN₀, hN₁, hN₂]) (fun q ↦ (F q).2)
    (fun q ↦ by fin_cases q; exacts [CompatibleVia.refl L, hf₁, hf₂])
    (fun q ↦ by
      fin_cases q
      · exact ⟨u, huv.inc_left, hS⟩
      · exact ⟨x₁, hx₁, hS₁⟩
      · exact ⟨x₂, hx₂, hS₂⟩)
  refine ⟨3, fun q ↦ (F q).1, fun _ ↦ 1, fun _ ↦ one_pos,
    fun q ↦ by fin_cases q; exacts [hN₀, hN₁, hN₂], ?_, by simpa using hbal⟩
  -- completeness: every member of `P*(M₀)` has one of the three splits
  intro α' β' T' _ _ M' hM'
  obtain ⟨N', f', hN', hf', ⟨ι⟩⟩ := exists_compatibleMember_of_inPStar L hM h hg hH hM'
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet N'.edge.prop
  let x' : V(N'.tree) := ⟨x, hxy.left_mem⟩
  let y' : V(N'.tree) := ⟨y, hxy.right_mem⟩
  -- the end `z` of the contracted edge whose side contains `a`
  obtain ⟨z, hz, haz⟩ : ∃ z : V(N'.tree), N'.tree.Inc N'.edge.val z.val ∧
      a ∈ N'.side f' z ∩ edgesAt t u := by
    by_cases hax : a ∈ N'.side f' x'
    · exact ⟨x', hxy.inc_left, hax, haE⟩
    · exact ⟨y', hxy.inc_right, (N'.mem_side_iff_not_mem_side h huv hg hPM.2.2.1 hN'.1.2.2.1 f'
        (x := x') (y := y') hxy haE).mpr hax, haE⟩
  obtain ⟨p, p', hpp', hP⟩ := Set.ncard_eq_two.mp (members_complete hw N' hN' f' z hz)
  -- the split is `{a, c}` for the other edge `c`
  obtain ⟨c, hca, hSc⟩ : ∃ c, c ≠ a ∧ N'.side f' z ∩ edgesAt t u = {a, c} := by
    rw [hP] at haz
    rcases haz with rfl | rfl
    · exact ⟨p', hpp'.symm, hP⟩
    · exact ⟨p, hpp', by rw [hP, Set.pair_comm]⟩
  have hcE : c ∈ edgesAt t u := by
    have : c ∈ N'.side f' z ∩ edgesAt t u := by rw [hSc]; exact Set.mem_insert_of_mem _ rfl
    exact this.2
  have huniq := fun (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
      (hf : CompatibleVia L N.labelling f) (x₀ : V(N.tree)) (hx₀ : N.tree.Inc N.edge.val x₀.val)
      (hS₀ : N.side f x₀ ∩ edgesAt t u = {a, c}) ↦
    (members_unique h huv hM hg hH' hw N N' hN hN' f hf f' hf' x₀ hx₀ z hz
      (hS₀.trans hSc.symm)).map fun φ ↦ φ.trans ι
  by_cases hcb : c = b
  · subst hcb
    exact ⟨0, huniq N₀ hN₀ (Iso.refl M₀) (CompatibleVia.refl L) u huv.inc_left hS⟩
  · have hcab : c ∈ edgesAt t u \ {a, b} := ⟨hcE, by
      rintro (h' | h')
      · exact hca h'
      · exact hcb h'⟩
    rw [hC] at hcab
    rcases hcab with rfl | h'
    · exact ⟨1, huniq N₁ hN₁ f₁ hf₁ x₁ hx₁ hS₁⟩
    · rw [Set.mem_singleton_iff] at h'
      subst h'
      exact ⟨2, huniq N₂ hN₂ f₂ hf₂ x₂ hx₂ hS₂⟩

end W4

namespace W3

variable {u v : V(T)}

/-- DV19, Lemma 83, Case {w3} as in the paper: the members listed by `W3.exists_members_slots`
are, up to isomorphism, all of `P*(M₀)`. A member has an end of its contracted edge with one edge
at `w₀` (`members_side`, `ncard_side_add`) and a picture above `A₀`; by the C rows it lies in a
listed slot, and by the U row (`members_unique`) it is isomorphic to the member listed there. -/
theorem exists_members_complete (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3) (L : M.Labelling m m) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (K : Fin r → ℕ),
      (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧
      (∀ (α' β' : Type) (T' : Graph α' β') [T'.Loopless] [Fintype E(T')]
        (M' : GluingDatum T' d), M'.InPStar g M₀ → ∃ q, Nonempty ((N q).datum.Iso M')) ∧
      ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 := by
  classical
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  obtain ⟨A₀, r, N, f, K, s, D, hA₀, hr, hnd, hnd₃, hK, hN, hf, hpic, -, hsum, hcov⟩ :=
    exists_members_slots h huv hM hg hH hw L
  refine ⟨r, N, K, hK, hN, ?_, hsum⟩
  intro α' β' T' _ _ M' hM'
  obtain ⟨N', f', hN', hf', ⟨ι⟩⟩ := exists_compatibleMember_of_inPStar L hM h hg hH hM'
  -- an end `x'` of the contracted edge with one edge at `w₀`
  obtain ⟨x', hx', hx1'⟩ : ∃ x' : V(N'.tree), N'.tree.Inc N'.edge.val x'.val ∧
      (N'.side f' x' ∩ W4.edgesAt t u).ncard = 1 := by
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet N'.edge.prop
    have hu := members_side h huv hM hg hw N' hN' f' ⟨x, hxy.left_mem⟩ hxy.inc_left
    have hadd := ncard_side_add h huv hcmM hg hw N' hN'.1.2.2.1 f' (x := ⟨x, hxy.left_mem⟩)
      (y := ⟨y, hxy.right_mem⟩) hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with h1 | h2
    · exact ⟨_, hxy.inc_left, h1⟩
    · exact ⟨⟨y, hxy.right_mem⟩, hxy.inc_right, by omega⟩
  -- its picture above `A₀`, its slot, and the member listed there
  obtain ⟨P', hP'⟩ := exists_hasPictureVia_of_r_le_one h huv hM hg A₀ hA₀ hr.le hnd hnd₃ N' hN' f'
  obtain ⟨q, hsq, hDq⟩ := hcov N' f' x' P' hN' hf' hx' hx1' hP'
  obtain ⟨x, P, hx, hsx, hP, hD⟩ := hpic q
  have hx1 : ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = 1 := by
    rw [hsx, Set.ncard_singleton]
  exact ⟨q, (members_unique h huv hM hg hH' hw A₀ hA₀ hr (N q) N' (hN q) hN' (f q) (hf q) f'
    hf' x hx x' hx' hx1 (hsx.trans hsq.symm) hP hP' (hD.trans hDq.symm)).map
      fun φ ↦ φ.trans ι⟩

end W3

namespace W2

variable {u v : V(T)}

/-- DV19, Lemma 83, Case {w2} as in the paper: the members listed by `W2.exists_members_slots`
are, up to isomorphism, all of `P*(M₀)`. A member has, at an end of its contracted edge, the side
at `w₀` and the pictures above the vertices with `r₀ ≥ 1` of a listed member (the slots), and by
the U row (`members_unique`) it is isomorphic to that member. -/
theorem exists_members_complete (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (L : M.Labelling m m) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (K : Fin r → ℕ),
      (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧
      (∀ (α' β' : Type) (T' : Graph α' β') [T'.Loopless] [Fintype E(T')]
        (M' : GluingDatum T' d), M'.InPStar g M₀ → ∃ q, Nonempty ((N q).datum.Iso M')) ∧
      ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 := by
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  obtain ⟨r, N, f, K, hK, hN, hf, -, hsum, hcov⟩ := exists_members_slots h huv hM hg hH hw L
  refine ⟨r, N, K, hK, hN, ?_, hsum⟩
  intro α' β' T' _ _ M' hM'
  obtain ⟨N', f', hN', hf', ⟨ι⟩⟩ := exists_compatibleMember_of_inPStar L hM h hg hH hM'
  obtain ⟨q, x, x', hx, hx', hS, hD⟩ := hcov N' f' hN' hf'
  exact ⟨q, (members_unique h huv hM hg hH' hw (N q) N' (hN q) hN' (f q) (hf q) f' hf' x hx x'
    hx' hS hD).map fun φ ↦ φ.trans ι⟩

end W2

/-- DV19, Lemma 83 (balancing condition). Let `M ∈ C*(M₀)`, `M₀` its limit at `t`, with
`H(M₀) ≅ H(M)`, and `L` a labelling of `M`. There are finitely many members `M^(q)` of `P*(M₀)`,
with labellings compatible with `L` at `t`, and positive integers `K_q`, such that every member of
`P*(M₀)` is isomorphic to some `M^(q)` and `∑_q K_q det A^(q) = 0`. -/
theorem balancing (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (K : Fin r → ℕ),
      (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧
      (∀ (α' β' : Type) (T' : Graph α' β') [T'.Loopless] [Fintype E(T')]
        (M' : GluingDatum T' d), M'.InPStar g M₀ → ∃ q, Nonempty ((N q).datum.Iso M')) ∧
      ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 := by
  -- by the valency of `w₀` (§6.3: `val w₀ ∈ {2, 3, 4}`), Cases {w2}, {w3}, {w4}
  obtain ⟨u, v, huv⟩ : ∃ u v : V(T), T.IsLink t.val u.val v.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet t.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hdeg := IsLimit.degree_mem h huv hM hg (hH.trans hHm.symm)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdeg
  rcases hdeg with h2 | h3 | h4
  · exact W2.exists_members_complete h huv hM hg hH h2 L
  · exact W3.exists_members_complete h huv hM hg hH h3 L
  · exact W4.exists_members_complete L hM h huv hg hH h4

end GluingDatum

end DV19
