/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.V2
public import DV19.PartII.PictureR
public import DV19.PartII.MultEq
public import DV19.PartII.FibrePath
public import DV19.Constructions.W3

/-!
# Part II, Case {v2-nd4}: the C rows (Var26, §5.4)

The C rows of `PartII/V2`: every member has a listed shape. Moved verbatim from `PartII/V2`
(statements). The E rows, which need the regrowing machinery, are
`DV19.GluingDatum.V2.T3.exists_member_of_listed` and
`DV19.GluingDatum.V2.T2.exists_member_of_shape` in `PartII/V2Slot`.

## Main statements

* `DV19.GluingDatum.V2.T3.exists_listed_of_hasPictureVia`, with `merge_of_sizes`,
  `pair_of_sizes`, `split_of_sizes`: the member side of the C row of Configuration A.
* `DV19.GluingDatum.V2.T2.exists_shape_of_hasPictureVia`, with `merge_of_sizes`: the same for
  Configuration B.
* `DV19.GluingDatum.V2.T3.members_complete`, `DV19.GluingDatum.V2.T2.members_complete` (C).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace V2

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A : V(M₀.graph)}

namespace T3

section Statements

variable {u v : V(T)}

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Var26, §5.4 (L1664, L1737, L1803), `merge`: a picture with one edge, `e₃, e₄` at one end and
`e₂, e₅` at the other, all sizes `|A|`, is that of `merge`, read in one direction. -/
theorem merge_of_sizes (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ : Fin 4 → Fin m) (ℓ₁ : Fin m)
    {vs : Fin 2 → ℕ} {es : Fin 1 → ℕ} {el : Fin 1 → Fin m} {att : M₀.graph.ndEdges A.val → Fin 2}
    {b b' : Fin 2} (hbb : b ≠ b') (h₁ : att (e 1) = b) (h₂ : att (e 2) = b)
    (h₀ : att (e 0) = b') (h₃ : att (e 3) = b') (hv : vs b = M₀.vertexIndex A)
    (hv' : vs b' = M₀.vertexIndex A) (hc : es 0 = M₀.vertexIndex A) (hl : el 0 = ℓ₁) :
    (⟨1, vs, es, el, att⟩ : LocalPicture M₀ A m) = picture e ℓ ℓ₁ .merge ∨
      (⟨1, vs, es, el, att⟩ : LocalPicture M₀ A m).reverse = picture e ℓ ℓ₁ .merge := by
  have hatt : ∀ x, att x = if e.symm x = 1 ∨ e.symm x = 2 then b else b' := fun x ↦ by
    obtain ⟨i, rfl⟩ := e.surjective x
    rw [Equiv.symm_apply_apply]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases this with rfl | rfl | rfl | rfl
    · rw [ite_eq_right (by decide)]; exact h₀
    · rw [ite_eq_left (by decide)]; exact h₁
    · rw [ite_eq_left (by decide)]; exact h₂
    · rw [ite_eq_right (by decide)]; exact h₃
  have hb : (b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 0) := by
    revert hbb; fin_cases b <;> fin_cases b' <;> simp
  unfold picture
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    congr 1
    · funext i; fin_cases i
      · exact hv
      · exact hv'
    · funext i; fin_cases i; exact hc
    · funext i; fin_cases i; exact hl
    · funext x
      rw [hatt x]
      obtain ⟨i, rfl⟩ := e.surjective x
      rw [Equiv.symm_apply_apply]
      fin_cases i <;> rfl
  · right
    simp only [LocalPicture.reverse]
    congr 1
    · funext i; fin_cases i
      · exact hv
      · exact hv'
    · funext i; fin_cases i; exact hc
    · funext i; fin_cases i; exact hl
    · funext x
      rw [hatt x]
      obtain ⟨i, rfl⟩ := e.surjective x
      rw [Equiv.symm_apply_apply]
      fin_cases i <;> rfl

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A picture with three vertices whose sizes, labels and attachments are given pointwise. -/
theorem mk_two_eq {vs vs' : Fin 3 → ℕ} {es es' : Fin 2 → ℕ} {el el' : Fin 2 → Fin m}
    {att att' : M₀.graph.ndEdges A.val → Fin 3} (hv : ∀ i, vs i = vs' i) (hc : ∀ i, es i = es' i)
    (hl : ∀ i, el i = el' i) (ha : ∀ x, att x = att' x) :
    (⟨2, vs, es, el, att⟩ : LocalPicture M₀ A m) = ⟨2, vs', es', el', att'⟩ := by
  rw [funext hv, funext hc, funext hl, funext ha]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A picture with four vertices whose sizes, labels and attachments are given pointwise. -/
theorem mk_three_eq {vs vs' : Fin 4 → ℕ} {es es' : Fin 3 → ℕ} {el el' : Fin 3 → Fin m}
    {att att' : M₀.graph.ndEdges A.val → Fin 4} (hv : ∀ i, vs i = vs' i) (hc : ∀ i, es i = es' i)
    (hl : ∀ i, el i = el' i) (ha : ∀ x, att x = att' x) :
    (⟨3, vs, es, el, att⟩ : LocalPicture M₀ A m) = ⟨3, vs', es', el', att'⟩ := by
  rw [funext hv, funext hc, funext hl, funext ha]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Var26, §5.4 (L1664, L1737; Base I): a picture `A₁ – C – A₂` with `|C| = 2`, both edges of
size `1` and label `λ(h₁)`, `e₂` and `e_j` (`j ∈ {3, 4}`) at one end of size `k₂ = k_j`, and the
other two at the other end of size `k₅ = k_{j'}`, is that of `pair23` (`j = 3`) or `pair24`. -/
theorem pair_of_sizes (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ : Fin 4 → Fin m) (ℓ₁ : Fin m)
    {vs : Fin 3 → ℕ} {es : Fin 2 → ℕ} {el : Fin 2 → Fin m} {att : M₀.graph.ndEdges A.val → Fin 3}
    {b b' : Fin 3} (hb : (b = 0 ∧ b' = 2) ∨ (b = 2 ∧ b' = 0)) {j j' : Fin 4}
    (hj : (j = 1 ∧ j' = 2) ∨ (j = 2 ∧ j' = 1)) (h₀ : att (e 0) = b) (hjb : att (e j) = b)
    (hj'b : att (e j') = b') (h₃ : att (e 3) = b')
    (hvb : vs b = M₀.edgeIndex (e 0).val) (hkj : M₀.edgeIndex (e j).val = M₀.edgeIndex (e 0).val)
    (hvb' : vs b' = M₀.edgeIndex (e 3).val)
    (hkj' : M₀.edgeIndex (e j').val = M₀.edgeIndex (e 3).val) (hv₁ : vs 1 = 2) (hc₀ : es 0 = 1)
    (hc₁ : es 1 = 1) (hl₀ : el 0 = ℓ₁) (hl₁ : el 1 = ℓ₁) :
    ∃ σ, (σ = .pair23 ∨ σ = .pair24) ∧ σ ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) ∧
      ((⟨2, vs, es, el, att⟩ : LocalPicture M₀ A m) = picture e ℓ ℓ₁ σ ∨
        (⟨2, vs, es, el, att⟩ : LocalPicture M₀ A m).reverse = picture e ℓ ℓ₁ σ) := by
  have hval : ∀ i, att (e i) = if i = 0 ∨ i = j then b else b' := fun i ↦ by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases this with rfl | rfl | rfl | rfl <;>
      first
      | rwa [ite_eq_left (by decide)]
      | rwa [ite_eq_right (by decide)]
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨.pair23, .inl rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj.symm, hkj'⟩, ?_⟩
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inl (mk_two_eq (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun x ↦ ?_)
      · fin_cases i
        exacts [hvb, hv₁, hvb']
      · fin_cases i
        exacts [hc₀, hc₁]
      · fin_cases i
        exacts [hl₀, hl₁]
      · obtain ⟨i, rfl⟩ := e.surjective x
        change att (e i) = ![0, 0, 2, 2] (e.symm (e i))
        rw [hval, Equiv.symm_apply_apply]
        fin_cases i <;> rfl
    · refine .inr (mk_two_eq (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun x ↦ ?_)
      · fin_cases i
        exacts [hvb, hv₁, hvb']
      · fin_cases i
        exacts [hc₁, hc₀]
      · fin_cases i
        exacts [hl₁, hl₀]
      · obtain ⟨i, rfl⟩ := e.surjective x
        change (att (e i)).rev = ![0, 0, 2, 2] (e.symm (e i))
        rw [hval, Equiv.symm_apply_apply]
        fin_cases i <;> rfl
  · refine ⟨.pair24, .inr rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj.symm, hkj'⟩, ?_⟩
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inl (mk_two_eq (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun x ↦ ?_)
      · fin_cases i
        exacts [hvb, hv₁, hvb']
      · fin_cases i
        exacts [hc₀, hc₁]
      · fin_cases i
        exacts [hl₀, hl₁]
      · obtain ⟨i, rfl⟩ := e.surjective x
        change att (e i) = ![0, 2, 0, 2] (e.symm (e i))
        rw [hval, Equiv.symm_apply_apply]
        fin_cases i <;> rfl
    · refine .inr (mk_two_eq (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun x ↦ ?_)
      · fin_cases i
        exacts [hvb, hv₁, hvb']
      · fin_cases i
        exacts [hc₁, hc₀]
      · fin_cases i
        exacts [hl₁, hl₀]
      · obtain ⟨i, rfl⟩ := e.surjective x
        change (att (e i)).rev = ![0, 2, 0, 2] (e.symm (e i))
        rw [hval, Equiv.symm_apply_apply]
        fin_cases i <;> rfl

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Var26, §5.4 (L1737, L1803; Base II, two splits): a path `B₀ – B₁ – B₂ – B₃` with the edges
`e_a, e_b, e_c, e_d` at `B₀, …, B₃`, where `{a, c}` and `{b, d}` are the pairs above `t₂` and
`t₃`, and with `|B₀| = |e′| = k_a`, `|B₁| = k_b = |e′| + |e₁|`, `|B₂| = k_c = |e₁| + |e″|`,
`|B₃| = |e″| = k_d`, `|e₁| ≥ 1`, is that of `split3` or `split4`, read in one direction: the
sizes force `e₂` (the smallest) to an end, and `e₅` (the largest) next to it. -/
theorem split_of_sizes (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ : Fin 4 → Fin m) (ℓ₁ : Fin m)
    (hk : Monotone fun i ↦ M₀.edgeIndex (e i).val)
    (hsz : M₀.edgeIndex (e 1).val + M₀.edgeIndex (e 2).val = M₀.vertexIndex A ∧
      M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 3).val = M₀.vertexIndex A)
    {vs : Fin 4 → ℕ} {es : Fin 3 → ℕ} {el : Fin 3 → Fin m} {att : M₀.graph.ndEdges A.val → Fin 4}
    {a b c d : Fin 4}
    (hac : (a = 0 ∧ c = 3) ∨ (a = 3 ∧ c = 0) ∨ (a = 1 ∧ c = 2) ∨ (a = 2 ∧ c = 1))
    (hbd : (b = 0 ∧ d = 3) ∨ (b = 3 ∧ d = 0) ∨ (b = 1 ∧ d = 2) ∨ (b = 2 ∧ d = 1))
    (hab : (a = 0 ∨ a = 3) ↔ (b = 1 ∨ b = 2))
    (ha : att (e a) = 0) (hb : att (e b) = 1) (hc : att (e c) = 2) (hd : att (e d) = 3)
    (hv₀ : vs 0 = M₀.edgeIndex (e a).val) (hc₀ : es 0 = vs 0)
    (hv₁ : vs 1 = M₀.edgeIndex (e b).val) (hv₁' : vs 1 = es 0 + es 1)
    (hv₂ : vs 2 = M₀.edgeIndex (e c).val) (hv₂' : vs 2 = es 1 + es 2)
    (hv₃ : vs 3 = M₀.edgeIndex (e d).val) (hc₂ : es 2 = vs 3) (hc₁ : 1 ≤ es 1)
    (hl₀ : el 0 = ℓ a) (hl₁ : el 1 = ℓ₁) (hl₂ : el 2 = ℓ d) :
    ∃ σ, (σ = .split3 ∨ σ = .split4) ∧ σ ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) ∧
      ((⟨3, vs, es, el, att⟩ : LocalPicture M₀ A m) = picture e ℓ ℓ₁ σ ∨
        (⟨3, vs, es, el, att⟩ : LocalPicture M₀ A m).reverse = picture e ℓ ℓ₁ σ) := by
  have m01 := hk (show (0 : Fin 4) ≤ 1 by decide)
  have m12 := hk (show (1 : Fin 4) ≤ 2 by decide)
  have m23 := hk (show (2 : Fin 4) ≤ 3 by decide)
  simp only at m01 m12 m23
  have hval : ∀ x, att x = if e.symm x = a then 0 else if e.symm x = b then 1 else
      if e.symm x = c then 2 else 3 := fun x ↦ by
    obtain ⟨i, rfl⟩ := e.surjective x
    rw [Equiv.symm_apply_apply]
    have : i = a ∨ i = b ∨ i = c ∨ i = d := by
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp at hab <;> fin_cases i <;> simp
    rcases this with rfl | rfl | rfl | rfl
    · rw [ite_eq_left rfl]; exact ha
    · rw [ite_eq_right fun h' ↦ by rw [h'] at hb; rw [ha] at hb; exact absurd hb (by decide),
        ite_eq_left rfl]
      exact hb
    · rw [ite_eq_right fun h' ↦ by rw [h'] at hc; rw [ha] at hc; exact absurd hc (by decide),
        ite_eq_right fun h' ↦ by rw [h'] at hc; rw [hb] at hc; exact absurd hc (by decide),
        ite_eq_left rfl]
      exact hc
    · rw [ite_eq_right fun h' ↦ by rw [h'] at hd; rw [ha] at hd; exact absurd hd (by decide),
        ite_eq_right fun h' ↦ by rw [h'] at hd; rw [hb] at hd; exact absurd hd (by decide),
        ite_eq_right fun h' ↦ by rw [h'] at hd; rw [hc] at hd; exact absurd hd (by decide)]
      exact hd
  rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Fin.isValue, Fin.reduceEq, or_self, or_false, iff_false, iff_true,
      not_true_eq_false, or_true] at hab
  -- `e₂` at `B₀`, `e₅` at `B₂`
  · exact ⟨.split3, .inl rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change M₀.edgeIndex (e 0).val < M₀.edgeIndex (e 1).val; omega⟩, .inl
      (mk_three_eq (fun i ↦ by fin_cases i <;> simp <;> omega)
        (fun i ↦ by fin_cases i <;> simp <;> omega)
        (fun i ↦ by fin_cases i <;> simp [hl₀, hl₁, hl₂]) fun x ↦ by
          rw [hval]; obtain ⟨i, rfl⟩ := e.surjective x
          rw [Equiv.symm_apply_apply]; fin_cases i <;> rfl)⟩
  · exact ⟨.split4, .inr rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change M₀.edgeIndex (e 0).val < M₀.edgeIndex (e 2).val; omega⟩, .inl
      (mk_three_eq (fun i ↦ by fin_cases i <;> simp <;> omega)
        (fun i ↦ by fin_cases i <;> simp <;> omega)
        (fun i ↦ by fin_cases i <;> simp [hl₀, hl₁, hl₂]) fun x ↦ by
          rw [hval]; obtain ⟨i, rfl⟩ := e.surjective x
          rw [Equiv.symm_apply_apply]; fin_cases i <;> rfl)⟩
  -- `e₅` at `B₀`: `k_b > k₅`
  · omega
  · omega
  -- `e₂` at `B₁`: `k₂ > k_a`; `e₂` at `B₃`, `e₅` at `B₁`: read backwards
  · omega
  · exact ⟨.split4, .inr rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change M₀.edgeIndex (e 0).val < M₀.edgeIndex (e 2).val; omega⟩, .inr
      (mk_three_eq (fun i ↦ by fin_cases i <;> simp <;> omega)
        (fun i ↦ by fin_cases i <;> simp <;> omega)
        (fun i ↦ by fin_cases i <;> simp [hl₀, hl₁, hl₂]) fun x ↦ by
          change (att x).rev = _
          rw [hval]; obtain ⟨i, rfl⟩ := e.surjective x
          rw [Equiv.symm_apply_apply]; fin_cases i <;> rfl)⟩
  · omega
  · exact ⟨.split3, .inl rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change M₀.edgeIndex (e 0).val < M₀.edgeIndex (e 1).val; omega⟩, .inr
      (mk_three_eq (fun i ↦ by fin_cases i <;> simp <;> omega)
        (fun i ↦ by fin_cases i <;> simp <;> omega)
        (fun i ↦ by fin_cases i <;> simp [hl₀, hl₁, hl₂]) fun x ↦ by
          change (att x).rev = _
          rw [hval]; obtain ⟨i, rfl⟩ := e.surjective x
          rw [Equiv.symm_apply_apply]; fin_cases i <;> rfl)⟩

set_option maxHeartbeats 1000000 in
-- The case analysis (three lengths of path, each with its sizes, labels and sides) is one long
-- proof over a large context (the picture, its witnesses and the edges over the `e i`).
/-- Var26, §5.4, Configuration A (L1663–1864), the member side of the C row: a picture of a member
of `P*(M₀)` at the 4-valent vertex `A`, read in one of its two directions, is that of a listed
shape. Its vertices share `r₀(A) = 2` (Prop. 64, dangling vertices having `r = 0`), and an inner
vertex has `r ≥ 1`, so the path has one, two or three edges. One edge: both ends have `r = 1`,
each with two edges above one edge of `T₀` (`merge`). Two edges: the middle vertex has `r = 2` and
lies above the leaf `u` (Base I: `pair23`, `pair24`); `r = 1` there would put three of the `e i`
above one edge. Three edges: the two inner vertices have `r = 1` (`split3`, `split4`). -/
theorem exists_listed_of_hasPictureVia (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (he : Monotone fun i ↦ M₀.edgeIndex (e i).val) {t₂ t₃ : E(T.contract {t.val})}
    (he₂ : (e 1).val.val.1 = t₂ ∧ (e 2).val.val.1 = t₂)
    (he₃ : (e 0).val.val.1 = t₃ ∧ (e 3).val.val.1 = t₃) (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (ℓ : Fin 4 → Fin m)
    (hℓ : ∀ i, ∃ hh : E(combinatorialType M.graph), h.edgeOver (e i).val.val ∈ hh.val ∧
      L.source hh = ℓ i)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {P : LocalPicture M₀ A m}
    (hP : N.HasPictureVia f A P) :
    ∃ σ ∈ listed (fun i ↦ M₀.edgeIndex (e i).val), ∃ x : V(N.tree),
      N.tree.Inc N.edge.val x.val ∧ N.side f x ∩ W4.edgesAt t u = σ.sideAtU t₂ ∧
        (P = picture e ℓ (L.source h₁) σ ∨ P.reverse = picture e ℓ (L.source h₁) σ) := by
  classical
  -- `A` is the vertex of Lemma 5.1: above `w₀`, with `r₀(A) = 4 - val w₀ = 2`
  obtain ⟨A₁, hAW, -, hA₁r, hA₁B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A₁ := by
    by_contra hne
    have := (hA₁B A hne).1
    omega
  have hrA : M₀.toDTMorphism.r A = 2 := by rw [hw] at hA₁r; push_cast at hA₁r; omega
  have hsum := sum_edgeIndex_eq huv hM h hg hH hw hA e
  have hsz := sizes huv hM h hg hH hw hA e he₂ he₃
  -- the four edges lie above the two edges `t₂ ≠ t₃` of `T₀` at `w₀`
  have hpos := M₀.vertexIndex_pos A
  have ht23 : t₂ ≠ t₃ := fun h' ↦ by
    have hle := M₀.toDTMorphism.sum_edgeIndex_le_vertexIndex
      (M₀.toDTMorphism.map_inc (e 0).prop.1)
      (Finset.univ.map ⟨fun i ↦ (e i).val, fun a b hab ↦ e.injective (Subtype.ext hab)⟩)
      fun z hz ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        refine ⟨(e i).prop.1, ?_⟩
        change (e i).val.val.1 = (e 0).val.val.1
        fin_cases i
        · rfl
        · exact he₂.1.trans (h'.trans he₃.1.symm)
        · exact he₂.2.trans (h'.trans he₃.1.symm)
        · exact he₃.2.trans he₃.1.symm
    rw [Finset.sum_map] at hle
    change ∑ i, M₀.edgeIndex (e i).val ≤ M₀.vertexIndex A at hle
    omega
  have hrng : Set.range (fun i ↦ (e i).val.val.1) = W4.edgesAt t u := by
    have hsub : Set.range (fun i ↦ (e i).val.val.1) ⊆ W4.edgesAt t u := by
      rintro _ ⟨i, rfl⟩
      have := M₀.toDTMorphism.map_inc (x := A) (e i).prop.1
      rw [hAW] at this
      exact this
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
    rw [W3.ncard_edgesAt, hw, ← Set.ncard_pair ht23]
    exact Set.ncard_le_ncard (by
      rintro _ (rfl | rfl)
      · exact ⟨1, he₂.1⟩
      · exact ⟨0, he₃.1⟩) (Set.toFinite _)
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  obtain ⟨-, hcmN, hdngN, -, h3N⟩ := CompatibleMember.localFacts hM h hg hH N hN
  have hgN := N.genus_limit hM hg hN f
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  obtain ⟨x, y, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  set A' := f.toGraphIso.vertexEquiv A with hA'def
  have hA' : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hAW, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r A' = 2 := by rw [f.r_toGraphIso]; exact hrA
  obtain ⟨n, vs, es, el, att⟩ := P
  obtain ⟨B, ep, hBi, hepi, hBr, her, hlink, hvs, hes, hlab, hatt⟩ := id hP
  change Fin (n + 1) → V(N.datum.graph) at B
  change Fin n → E(N.datum.graph) at ep
  dsimp only at hBr her hlink hvs hes hlab hatt
  have hBfib : ∀ k, (B k).val ∈ V(ndFibre N.limit N.datum A') := fun k ↦ by
    obtain ⟨hc, hd⟩ := (hBr (B k)).mp ⟨k, rfl⟩
    exact ⟨hd, (B k).prop, hc⟩
  have hr0 : ∀ k, 0 ≤ N.datum.toDTMorphism.r (B k) := fun k ↦ N.datum.toDTMorphism.r_nonneg _
  have hsumr : ∑ k, N.datum.toDTMorphism.r (B k) = 2 := by
    rw [CompatibleMember.HasPictureVia.sum_r_eq (P := ⟨n, vs, es, el, att⟩) hgN hcmN
      (hN.isFD_of_card_add_one hM h hg hH).hasFullRank hxy hA' hBi hBr, hrA']
  have hpair : ∀ k k', k ≠ k' →
      N.datum.toDTMorphism.r (B k) + N.datum.toDTMorphism.r (B k') ≤ 2 := fun k k' hkk ↦ by
    have := N.isLimit.r_add_r_le_of_contractsTo hxy hgN _ hA' (hBfib k).2.2 (hBfib k').2.2
      fun h' ↦ hkk (hBi h')
    rwa [hrA'] at this
  have hdeg : ∀ k, N.datum.graph.ndDegree (B k).val =
      Multiset.card ((⟨n, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt k) +
        Nat.card {x // att x = k} := fun k ↦
    CompatibleMember.HasPictureVia.ndDegree_eq (P := ⟨n, vs, es, el, att⟩) hgN hBi hepi hBr her
      hlink hatt k
  have hreq := fun k ↦ CompatibleMember.HasPictureVia.r_eq_sum (P := ⟨n, vs, es, el, att⟩) hgN
    hdngN e hBi hepi hBr her hlink hatt hvs hes k
  have hep1 : ∀ j, (ep j).val.1 = N.edge := fun j ↦ ((her (ep j)).mp ⟨j, rfl⟩).1.1
  have hepnd : ∀ j, ¬ N.datum.graph.IsDanglingEdge (ep j).val := fun j ↦
    ((her (ep j)).mp ⟨j, rfl⟩).2
  have hcf : ∀ a, Nat.card {x // att x = a} =
      (Finset.univ.filter fun i ↦ att (e i) = a).card := fun a ↦ by
    rw [← LocalPicture.natCard_attach_eq e (fun i ↦ att (e i)) a]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [Equiv.apply_symm_apply])
  have hfib : ∑ a, (Finset.univ.filter fun i ↦ att (e i) = a).card = 4 := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun i _ ↦ Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  -- not one vertex: it would carry the four edges at `A`
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h0 := hdeg 0
    have hc0 : Multiset.card ((⟨0, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt 0) = 0 := by
      simp [LocalPicture.edgesAt]
    have hc4 : Nat.card {x // att x = 0} = 4 := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ Fin.ext (by omega)), Nat.card_coe_set_eq,
        ← ndDegree_eq_ncard_ndEdges, hA]
    have := h3N (B 0).val
    omega
  -- an inner vertex has `r = 1` and `nd = 3`: two of its edges lie above the contracted edge
  have hinner : ∀ j₀ j₁ : Fin n, j₀.succ = j₁.castSucc → j₀ ≠ j₁ →
      (N.datum.toDTMorphism.r (B j₁.castSucc) = 1 ∧
        N.datum.graph.ndDegree (B j₁.castSucc).val = 3) ∨
      (N.datum.toDTMorphism.r (B j₁.castSucc) = 2 ∧
        N.datum.graph.ndDegree (B j₁.castSucc).val = 2) := by
    intro j₀ j₁ hj hne'
    have hne : ep j₀ ≠ ep j₁ := fun h' ↦ hne' (hepi h')
    have hm0 : ep j₀ ∈ {ε ∈ N.datum.graph.ndEdges (B j₁.castSucc).val |
        N.datum.toDTMorphism.edgeMap ε = N.edge} :=
      ⟨⟨by rw [← hj]; exact (hlink j₀).inc_right, hepnd j₀⟩, hep1 j₀⟩
    have hm1 : ep j₁ ∈ {ε ∈ N.datum.graph.ndEdges (B j₁.castSucc).val |
        N.datum.toDTMorphism.edgeMap ε = N.edge} :=
      ⟨⟨(hlink j₁).inc_left, hepnd j₁⟩, hep1 j₁⟩
    have hd := h3N (B j₁.castSucc).val
    have h2 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph
      (B j₁.castSucc).prop (hBfib _).1
    have hl := DTMorphism.ncard_ndEdges_edgeMap_le hcmN hdngN (A := B j₁.castSucc) (by omega)
      N.edge
    have h2le : 2 ≤ {ε ∈ N.datum.graph.ndEdges (B j₁.castSucc).val |
        N.datum.toDTMorphism.edgeMap ε = N.edge}.ncard := by
      rw [← Set.ncard_pair hne]
      exact Set.ncard_le_ncard (by rintro z (rfl | rfl) <;> assumption) (Set.toFinite _)
    exact hl.2 h2le
  have hn4 : n < 4 := by
    by_contra hn
    have a1 := hinner ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ext rfl) (by simp [Fin.ext_iff])
    have a2 := hinner ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.ext rfl) (by simp [Fin.ext_iff])
    have a3 := hinner ⟨2, by omega⟩ ⟨3, by omega⟩ (Fin.ext rfl) (by simp [Fin.ext_iff])
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ N.datum.toDTMorphism.r (B k))
      (Finset.subset_univ {Fin.castSucc ⟨1, by omega⟩, Fin.castSucc ⟨2, by omega⟩,
        Fin.castSucc ⟨3, by omega⟩}) (fun k _ _ ↦ hr0 k)
    rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_pair (by simp [Fin.ext_iff]),
      hsumr] at hsub
    omega
  -- the edges of the member over the `e i`
  set NE : M₀.graph.ndEdges A.val → E(N.datum.graph) := fun x ↦
    ⟨N.isLimit.edgeOver (f.toGraphIso.edgeEquiv x.val).val, N.datum.mem_edgeSet_graph' _⟩
    with hNEdef
  have hNEinc : ∀ x, N.datum.graph.Inc (NE x).val (B (att x)).val := by
    rintro ⟨⟨⟨s, c⟩, hsc⟩, hx⟩
    induction c using Quotient.inductionOn with | h j => ?_
    exact hatt ⟨⟨⟨s, Quotient.mk _ j⟩, hsc⟩, hx⟩ (f.tree.edgeEquiv s) (f.edgePerm s j) rfl
  have hNEnd : ∀ x, ¬ N.datum.graph.IsDanglingEdge (NE x).val := fun x hd ↦
    x.prop.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph x.val).mp
      ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
  have hNEt : ∀ x, (NE x).val.1 ≠ N.edge := fun x hE ↦
    (f.tree.edgeEquiv x.val.val.1).prop.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val hE))
  have hNEinj : Function.Injective NE := fun x x' h' ↦
    Subtype.ext (f.toGraphIso.edgeEquiv.injective
      (Subtype.ext (N.isLimit.edgeOver_injective (congrArg Subtype.val h'))))
  have hNEidx : ∀ x, N.datum.edgeIndex (NE x) = M₀.edgeIndex x.val := fun x ↦ by
    rw [N.isLimit.edgeIndex_edgeOver, f.edgeIndex_toGraphIso]
  have hNEmap : ∀ i j, N.datum.toDTMorphism.edgeMap (NE (e i)) =
      N.datum.toDTMorphism.edgeMap (NE (e j)) ↔ (e i).val.val.1 = (e j).val.val.1 := by
    intro i j
    constructor
    · intro h'
      change ofContractEdge (f.tree.edgeEquiv (e i).val.val.1) =
        ofContractEdge (f.tree.edgeEquiv (e j).val.val.1) at h'
      have h2 := congrArg Subtype.val h'
      exact f.tree.edgeEquiv.injective (Subtype.ext h2)
    · intro h'
      change ofContractEdge (f.tree.edgeEquiv (e i).val.val.1) =
        ofContractEdge (f.tree.edgeEquiv (e j).val.val.1)
      rw [h']
  have hkle : ∀ i, M₀.edgeIndex (e i).val ≤ vs (att (e i)) := fun i ↦ by
    rw [← hNEidx, ← hvs]
    exact N.datum.toDTMorphism.edgeIndex_le_vertexIndex (hNEinc (e i))
  -- the sides: an edge of `T₀` at `w₀` is on the side of the vertex its `e i` is attached to
  have hlinkB : ∀ k, ∃ y' : V(N.tree), N.tree.IsLink N.edge.val (B k).val.1.val y'.val :=
    fun k ↦ by
      rcases IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' (hBfib k).2.2 with h' | h'
      · exact ⟨y, h' ▸ hxy⟩
      · exact ⟨x, h' ▸ hxy.symm⟩
  have hfst : ∀ k i, (B (att (e i))).val.1 = (B k).val.1 ↔
      (e i).val.val.1 ∈ N.side f (B k).val.1 := fun k i ↦ by
    obtain ⟨y', hya⟩ := hlinkB k
    exact W4.fst_eq_iff_mem_side h huv hg hcmM N hcmN f hya hAW ((hBr _).mp ⟨_, rfl⟩).1
      (e i).prop.1 (hatt (e i))
  have hside : ∀ k, N.side f (B k).val.1 ∩ W4.edgesAt t u =
      (fun i ↦ (e i).val.val.1) '' {i | (B (att (e i))).val.1 = (B k).val.1} := by
    intro k
    ext s
    constructor
    · rintro ⟨hs, hsW⟩
      rw [← hrng] at hsW
      obtain ⟨i, rfl⟩ := hsW
      exact ⟨i, (hfst k i).mpr hs, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(hfst k i).mp hi, ?_⟩
      rw [← hrng]
      exact ⟨i, rfl⟩
  have hsame : ∀ i j, (e i).val.val.1 = (e j).val.val.1 →
      (B (att (e i))).val.1 = (B (att (e j))).val.1 := fun i j hij ↦ by
    have h1 := (hfst (att (e i)) i).mp rfl
    rw [hij] at h1
    exact ((hfst (att (e i)) j).mpr h1).symm
  have hinc : ∀ k, N.tree.Inc N.edge.val (B k).val.1.val := fun k ↦ by
    obtain ⟨y', hya⟩ := hlinkB k
    exact hya.inc_left
  have hlab₁ : ∀ j, N.datum.graph.ndDegree (B j.castSucc).val = 3 →
      N.datum.graph.ndDegree (B j.succ).val = 3 → el j = L.source h₁ := by
    intro j hd0 hd1
    obtain ⟨hNh, hmem, hsrc⟩ := hlab j
    have hstep : ∀ a b, ChainStep N.datum.graph a b → a ∈ ({(ep j).val} : Set _) →
        b ∈ ({(ep j).val} : Set _) := by
      rintro a b ⟨w, hw2, hwa, -⟩ ha
      exfalso
      rw [Set.mem_singleton_iff.mp ha] at hwa
      rw [degree_eq_incidenceCount] at hw2
      rcases (deleteDangling_inc_iff.mp hwa).1.eq_or_eq_of_isLink (hlink j) with h' | h' <;>
        rw [h'] at hw2
      · exact absurd hd0 (by rw [show N.datum.graph.ndDegree _ = 2 from hw2]; omega)
      · exact absurd hd1 (by rw [show N.datum.graph.ndDegree _ = 2 from hw2]; omega)
    have hchain : ∀ ε ∈ hNh.val, ε.1 = N.edge := by
      intro ε hε
      rw [val_eq_chain_of_mem hmem] at hε
      rw [Set.mem_singleton_iff.mp (chain_subset_of_forall_chainStep hstep rfl hε)]
      exact hep1 j
    have heq := N.free_subsingleton hgN hNh (N.labelling.source.symm (L.source h₁)) hchain
      (fun ε hε ↦ CompatibleMember.fst_eq_edge_of_mem_source_symm hg hgN f hf hh₁ hε)
    rw [← hsrc, heq, Equiv.apply_symm_apply]
  -- the label of a path edge at a divalent vertex is that of the edge `e i` attached there
  have hlabℓ : ∀ (j : Fin n) (k : Fin (n + 1)) (i : Fin 4), (k = j.castSucc ∨ k = j.succ) →
      N.datum.graph.ndDegree (B k).val = 2 → att (e i) = k → el j = ℓ i := by
    intro j k i hk hd2 hik
    obtain ⟨hNh, hmem, hsrc⟩ := hlab j
    have hdeg2 : N.datum.graph.deleteDangling.degree (B k).val = 2 := by
      rw [degree_eq_incidenceCount]
      exact hd2
    have hjk : N.datum.graph.deleteDangling.Inc (ep j).val (B k).val := by
      refine deleteDangling_inc_iff.mpr ⟨?_, hepnd j⟩
      rcases hk with rfl | rfl
      · exact (hlink j).inc_left
      · exact (hlink j).inc_right
    have hik' : N.datum.graph.deleteDangling.Inc (NE (e i)).val (B k).val :=
      deleteDangling_inc_iff.mpr ⟨hik ▸ hNEinc (e i), hNEnd _⟩
    have hmemNE : (NE (e i)).val ∈ hNh.val := by
      rw [val_eq_chain_of_mem hmem]
      exact mem_chain_of_inc_of_mem hdeg2 (mem_chain_self (by
        rw [edgeSet_deleteDangling]; exact ⟨(ep j).prop, hepnd j⟩)) hjk hik'
    obtain ⟨hh, hhm, hhl⟩ := hℓ i
    rw [← hsrc, ← hhl]
    revert hhm hmemNE
    generalize e i = z
    obtain ⟨⟨⟨s, c⟩, hsc⟩, hx⟩ := z
    induction c using Quotient.inductionOn with | h q => ?_
    intro hmemNE hhm
    exact (hf.2 hh hNh s q hhm hmemNE).symm
  -- the side at the end carrying `e₃, e₄` is `{t₂}`
  have h12 := hsame 1 2 (he₂.1.trans he₂.2.symm)
  have h03 := hsame 0 3 (he₃.1.trans he₃.2.symm)
  have hsideU : (B (att (e 0))).val.1 ≠ (B (att (e 1))).val.1 →
      N.side f (B (att (e 1))).val.1 ∩ W4.edgesAt t u = {t₂} := fun hne ↦ by
    rw [hside]
    have hset : {i | (B (att (e i))).val.1 = (B (att (e 1))).val.1} = {1, 2} := by
      ext i
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      change (B (att (e i))).val.1 = (B (att (e 1))).val.1 ↔ _
      fin_cases i
      · exact iff_of_false hne (by decide)
      · exact iff_of_true rfl (by decide)
      · exact iff_of_true h12.symm (by decide)
      · exact iff_of_false (h03 ▸ hne) (by decide)
    rw [hset, Set.image_pair, he₂.1, he₂.2, Set.pair_eq_singleton]
  -- if `e₂` and `e₃` are above one vertex, so are all four
  have hall : (B (att (e 0))).val.1 = (B (att (e 1))).val.1 →
      ∀ i, (B (att (e i))).val.1 = (B (att (e 0))).val.1 := fun h01 i ↦ by
    fin_cases i
    · rfl
    · exact h01.symm
    · exact h12.symm.trans h01.symm
    · exact h03.symm
  have hfilt : ∀ c, ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = c),
      (M₀.edgeIndex (e i).val : ℤ) = ∑ i, if att (e i) = c then (M₀.edgeIndex (e i).val : ℤ)
        else 0 := fun c ↦ Finset.sum_filter _ _
  rw [Fin.sum_univ_four] at hsum
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
  · -- `merge`: one edge, `r = 1` at both ends
    have hk01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
    have hE1 : ∀ a : Fin 2,
        Multiset.card ((⟨1, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt a) = 1 := fun a ↦ by
      have h' := LocalPicture.edgesAt_of_length_eq_one
        (⟨1, vs, es, el, att⟩ : LocalPicture M₀ A m) rfl a
      exact (congrArg Multiset.card h').trans (Multiset.card_singleton _)
    have hc2 := hfib
    rw [Fin.sum_univ_two] at hc2
    have hcard2 : ∀ a : Fin 2, (Finset.univ.filter fun i ↦ att (e i) = a).card = 2 := by
      have b0 := hdeg 0
      have b1 := hdeg 1
      rw [hE1, hcf] at b0 b1
      have := h3N (B 0).val
      have := h3N (B 1).val
      intro a
      rcases hk01 a with rfl | rfl <;> omega
    have hnd3 : ∀ a, N.datum.graph.ndDegree (B a).val = 3 := fun a ↦ by
      rw [hdeg, hE1, hcf, hcard2]
    have hpe : ∀ a : Fin 2, (∑ j ∈ Finset.univ.filter
        (fun j : Fin 1 ↦ j.castSucc = a ∨ j.succ = a), (es j : ℤ)) = es 0 := fun a ↦ by
      rw [Finset.filter_true_of_mem fun j _ ↦ by fin_cases j; rcases hk01 a with rfl | rfl <;> simp]
      simp
    have hl0 : N.datum.graph.IsLink (ep 0).val (B 0).val (B 1).val := hlink 0
    have hT : N.tree.IsLink N.edge.val (B 0).val.1.val (B 1).val.1.val := by
      have := (N.datum.graph_isLink.mp hl0).1
      rwa [hep1] at this
    have hover : ∀ a a' : Fin 2, (B a).val.1 = (B a').val.1 → a = a' := fun a a' h' ↦ by
      rcases hk01 a with rfl | rfl <;> rcases hk01 a' with rfl | rfl
      · rfl
      · exact absurd (congrArg Subtype.val h') hT.ne
      · exact absurd (congrArg Subtype.val h').symm hT.ne
      · rfl
    have hr1 : ∀ a : Fin 2, N.datum.toDTMorphism.r (B a) ≤ 1 := fun a ↦ by
      rcases DTMorphism.local_cases hcmN hdngN (A := B a) (.inr (hnd3 a)) with
        h' | h' | h' | h' | h' <;> have := hnd3 a <;> omega
    have hs2 := hsumr
    rw [Fin.sum_univ_two] at hs2
    have hrb : ∀ a : Fin 2, N.datum.toDTMorphism.r (B a) = 1 := fun a ↦ by
      have := hr1 0; have := hr1 1
      rcases hk01 a with rfl | rfl <;> omega
    -- `e₃, e₄` at one end `b`, `e₂, e₅` at the other `b'`
    have h12' : att (e 1) = att (e 2) := hover _ _ h12
    have h03' : att (e 0) = att (e 3) := hover _ _ h03
    have h01 : att (e 0) ≠ att (e 1) := fun h' ↦ by
      have hc := hcard2 (att (e 0))
      rw [show (Finset.univ.filter fun i ↦ att (e i) = att (e 0)) = Finset.univ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        fin_cases i
        · rfl
        · exact h'.symm
        · exact h12'.symm.trans h'.symm
        · exact h03'.symm] at hc
      simp at hc
    set b := att (e 1) with hbdef
    set b' := att (e 0) with hb'def
    have hS : ∀ c : Fin 2, (∑ i, if att (e i) = c then (M₀.edgeIndex (e i).val : ℤ) else 0) =
        (if b' = c then (M₀.edgeIndex (e 0).val : ℤ) + M₀.edgeIndex (e 3).val else 0) +
          (if b = c then (M₀.edgeIndex (e 1).val : ℤ) + M₀.edgeIndex (e 2).val else 0) := by
      intro c
      rw [Fin.sum_univ_four, ← h12', ← h03']
      split_ifs <;> ring
    have hr := fun a ↦ hreq a
    have hcle : ∀ a, es 0 ≤ vs a := fun a ↦ by
      rw [← hes, ← hvs]
      exact N.datum.toDTMorphism.edgeIndex_le_vertexIndex (by
        rcases hk01 a with rfl | rfl
        · exact hl0.inc_left
        · exact hl0.inc_right)
    have h12le : M₀.edgeIndex (e 1).val + M₀.edgeIndex (e 2).val ≤ vs b := by
      rw [← hNEidx, ← hNEidx, ← hvs]
      exact N.datum.toDTMorphism.edgeIndex_add_le_vertexIndex (hNEinc (e 1))
        (h12' ▸ hNEinc (e 2)) (fun h' ↦ absurd (e.injective (hNEinj h')) (by decide))
        ((hNEmap 1 2).mpr (he₂.1.trans he₂.2.symm))
    have e1 := hr b
    have e2 := hr b'
    rw [hrb, hnd3, hpe, hfilt, hS] at e1 e2
    simp only [ite_true, Ne.symm h01, h01, ite_false] at e1 e2
    have := hcle b
    have := hsz.1
    have := hsz.2
    have hvb : vs b = M₀.vertexIndex A := by push_cast at e1; omega
    have hc : es 0 = M₀.vertexIndex A := by push_cast at e1; omega
    have hvb' : vs b' = M₀.vertexIndex A := by push_cast at e2; omega
    refine ⟨.merge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩, (B b).val.1, hinc b,
      hsideU fun h' ↦ h01 (hover _ _ h'), ?_⟩
    exact merge_of_sizes e ℓ (L.source h₁) (Ne.symm h01) rfl h12'.symm rfl h03'.symm hvb hvb' hc
      (hlab₁ 0 (hnd3 _) (hnd3 _))
  · -- two edges: `r = 2` at the middle vertex (Base I); `r = 1` there is impossible
    have hinn : (N.datum.toDTMorphism.r (B 1) = 1 ∧ N.datum.graph.ndDegree (B 1).val = 3) ∨
        (N.datum.toDTMorphism.r (B 1) = 2 ∧ N.datum.graph.ndDegree (B 1).val = 2) :=
      hinner 0 1 (Fin.ext rfl) (by decide)
    have hT0 : N.tree.IsLink N.edge.val (B 0).val.1.val (B 1).val.1.val := by
      have := (N.datum.graph_isLink.mp (hlink 0)).1
      rwa [hep1] at this
    have hT1 : N.tree.IsLink N.edge.val (B 1).val.1.val (B 2).val.1.val := by
      have := (N.datum.graph_isLink.mp (hlink 1)).1
      rwa [hep1] at this
    have hover : ∀ k : Fin 3, (B k).val.1 = (B 1).val.1 ↔ k = 1 := by
      have h01 : (B 0).val.1 ≠ (B 1).val.1 := fun h' ↦ hT0.ne (congrArg Subtype.val h')
      have h21 : (B 2).val.1 ≠ (B 1).val.1 := fun h' ↦ hT1.ne (congrArg Subtype.val h').symm
      intro k
      fin_cases k
      · exact iff_of_false h01 (by decide)
      · exact iff_of_true rfl rfl
      · exact iff_of_false h21 (by decide)
    have hE : ∀ k : Fin 3, Multiset.card ((⟨2, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt k) =
        (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = k ∨ j.succ = k).card := fun k ↦ by
      unfold LocalPicture.edgesAt
      rw [Multiset.card_map]
      rfl
    have d0 := hdeg 0
    have d1 := hdeg 1
    have d2 := hdeg 2
    rw [hE, hcf] at d0 d1 d2
    simp only [show (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (0 : Fin 3) ∨
      j.succ = (0 : Fin 3)).card = 1 by decide,
      show (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (1 : Fin 3) ∨
      j.succ = (1 : Fin 3)).card = 2 by decide,
      show (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (2 : Fin 3) ∨
      j.succ = (2 : Fin 3)).card = 1 by decide] at d0 d1 d2
    have hc3 := hfib
    rw [Fin.sum_univ_three] at hc3
    have u0 := h3N (B 0).val
    have u2 := h3N (B 2).val
    have hs3 := hsumr
    rw [Fin.sum_univ_three] at hs3
    have := hr0 0
    have := hr0 2
    have hpart : ∀ i, ∃ j, j ≠ i ∧ (e i).val.val.1 = (e j).val.val.1 := fun i ↦ by
      fin_cases i
      · exact ⟨3, by decide, he₃.1.trans he₃.2.symm⟩
      · exact ⟨2, by decide, he₂.1.trans he₂.2.symm⟩
      · exact ⟨1, by decide, he₂.2.trans he₂.1.symm⟩
      · exact ⟨0, by decide, he₃.2.trans he₃.1.symm⟩
    rcases hinn with ⟨hr1, hnd1⟩ | ⟨hr1, hnd1⟩
    · -- `r = 1`: the edge at `B 1` and its partner above one edge would both be at `B 1`
      exfalso
      obtain ⟨α', hα'⟩ := Finset.card_eq_one.mp (show (Finset.univ.filter
        fun i ↦ att (e i) = 1).card = 1 by omega)
      have hatt1 : ∀ i, att (e i) = 1 ↔ i = α' := fun i ↦ by
        have := Finset.ext_iff.mp hα' i
        simpa using this
      obtain ⟨j, hj, hij⟩ := hpart α'
      have h1 : att (e j) = 1 := (hover _).mp ((hsame j α' hij.symm).trans (by
        rw [(hatt1 α').mpr rfl]))
      exact hj ((hatt1 j).mp h1)
    -- Base I: `|B 1| = 2`, both path edges of size `1`, `r = 0` at the ends
    have hr02 : N.datum.toDTMorphism.r (B 0) = 0 ∧ N.datum.toDTMorphism.r (B 2) = 0 := by
      omega
    have hnd0 : N.datum.graph.ndDegree (B 0).val = 3 := by omega
    have hnd2 : N.datum.graph.ndDegree (B 2).val = 3 := by omega
    have hno1 : ∀ i, att (e i) ≠ 1 := fun i h' ↦ by
      have : 0 < (Finset.univ.filter fun i ↦ att (e i) = 1).card :=
        Finset.card_pos.mpr ⟨i, by simpa using h'⟩
      omega
    obtain ⟨-, -, hv1, ε₁, ε₂, hE12, -, -, hi1, hi2⟩ :=
      DTMorphism.local_r2 hcmN hdngN (.inl hnd1) hr1
    have hep1B : ∀ j : Fin 2, ep j ∈ N.datum.graph.ndEdges (B 1).val := fun j ↦ by
      fin_cases j
      · exact ⟨(hlink 0).inc_right, hepnd 0⟩
      · exact ⟨(hlink 1).inc_left, hepnd 1⟩
    have hes1 : ∀ j : Fin 2, es j = 1 := fun j ↦ by
      have := hep1B j
      rw [hE12] at this
      rw [← hes]
      rcases this with h' | h'
      · rw [h']; exact hi1
      · rw [Set.mem_singleton_iff.mp h']; exact hi2
    have hE01 : N.datum.graph.ndEdges (B 1).val = {ep 0, ep 1} := by
      refine (Set.eq_of_subset_of_ncard_le (s := {ep 0, ep 1}) (by
        rintro z (rfl | rfl)
        · exact hep1B 0
        · exact hep1B 1) ?_ (Set.toFinite _)).symm
      rw [← ndDegree_eq_ncard_ndEdges, hnd1, Set.ncard_pair fun h' ↦ zero_ne_one (hepi h')]
    -- the labels: the edge of `H` through `B 1` lies above the contracted edge
    have hstep2 : ∀ a b, ChainStep N.datum.graph a b →
        a ∈ ({(ep 0).val, (ep 1).val} : Set _) → b ∈ ({(ep 0).val, (ep 1).val} : Set _) := by
      rintro a b ⟨w, hw2, hwa, hwb⟩ ha
      rw [degree_eq_incidenceCount] at hw2
      have hwB : w = (B 1).val := by
        rcases ha with rfl | ha
        · rcases (deleteDangling_inc_iff.mp hwa).1.eq_or_eq_of_isLink (hlink 0) with h' | h'
          · rw [h'] at hw2
            change N.datum.graph.ndDegree (B 0).val = 2 at hw2
            omega
          · exact h'
        · rw [Set.mem_singleton_iff.mp ha] at hwa
          rcases (deleteDangling_inc_iff.mp hwa).1.eq_or_eq_of_isLink (hlink 1) with h' | h'
          · exact h'
          · rw [h'] at hw2
            change N.datum.graph.ndDegree (B 2).val = 2 at hw2
            omega
      obtain ⟨hb1, hbnd⟩ := deleteDangling_inc_iff.mp hwb
      have hm : (⟨b, hb1.edge_mem⟩ : E(N.datum.graph)) ∈ N.datum.graph.ndEdges (B 1).val :=
        ⟨hwB ▸ hb1, hbnd⟩
      rw [hE01] at hm
      rcases hm with h' | h'
      · exact .inl (congrArg Subtype.val h')
      · exact .inr (congrArg Subtype.val (Set.mem_singleton_iff.mp h'))
    have hlabAll : ∀ j : Fin 2, el j = L.source h₁ := by
      intro j
      obtain ⟨hNh, hmem, hsrc⟩ := hlab j
      have hchain : ∀ ε ∈ hNh.val, ε.1 = N.edge := by
        intro ε hε
        rw [val_eq_chain_of_mem hmem] at hε
        have hsub := chain_subset_of_forall_chainStep hstep2 (show (ep j).val ∈
          ({(ep 0).val, (ep 1).val} : Set _) by
            fin_cases j
            · exact .inl rfl
            · exact .inr rfl) hε
        rcases hsub with h' | h'
        · rw [h']; exact hep1 0
        · rw [Set.mem_singleton_iff.mp h']; exact hep1 1
      rw [← hsrc, N.free_subsingleton hgN hNh _ hchain (fun ε hε ↦
        CompatibleMember.fst_eq_edge_of_mem_source_symm hg hgN f hf hh₁ hε),
        Equiv.apply_symm_apply]
    -- at the ends (`r = 0`, `nd = 3`) the two edges lie above distinct edges of `T₀`
    have hinjk : ∀ i j, att (e i) = att (e j) → (e i).val.val.1 = (e j).val.val.1 → i = j := by
      intro i j hij himg
      have hk : att (e i) = 0 ∨ att (e i) = 2 := by
        have := hno1 i
        generalize att (e i) = z at this
        fin_cases z
        · exact .inl rfl
        · exact absurd rfl this
        · exact .inr rfl
      have hr' : N.datum.toDTMorphism.r (B (att (e i))) = 0 ∧
          N.datum.graph.ndDegree (B (att (e i))).val = 3 := by
        rcases hk with h' | h' <;> rw [h'] <;> omega
      have hinj := (DTMorphism.local_r0_nd3 hcmN hdngN hr'.1 hr'.2).1
      exact e.injective (hNEinj (hinj ⟨hNEinc (e i), hNEnd _⟩ ⟨hij ▸ hNEinc (e j), hNEnd _⟩
        ((hNEmap i j).mpr himg)))
    -- the end `b` with `e₂`, its other edge `e_j` (`j ∈ {3, 4}`), and the other end `b'`
    obtain ⟨j, hjS, hj0⟩ := (Finset.one_lt_card_iff_nontrivial.mp (show 1 <
      (Finset.univ.filter fun i ↦ att (e i) = att (e 0)).card by
        have : att (e 0) = 0 ∨ att (e 0) = 2 := by
          have := hno1 0
          generalize att (e 0) = z at this
          fin_cases z
          · exact .inl rfl
          · exact absurd rfl this
          · exact .inr rfl
        rcases this with h' | h' <;> rw [h'] <;> omega)).exists_ne 0
    have hj : att (e j) = att (e 0) := by simpa using hjS
    have hj3 : j ≠ 3 := fun h' ↦ by
      subst h'
      exact absurd (hinjk 3 0 hj (he₃.2.trans he₃.1.symm)) (by decide)
    have hj12 : (j = 1 ∧ (3 : Fin 4) - j = 2) ∨ (j = 2 ∧ (3 : Fin 4) - j = 1) := by
      fin_cases j
      · exact absurd rfl hj0
      · exact .inl ⟨rfl, by decide⟩
      · exact .inr ⟨rfl, by decide⟩
      · exact absurd rfl hj3
    have hb02 : (att (e 0) = 0 ∧ (2 : Fin 3) - att (e 0) = 2) ∨
        (att (e 0) = 2 ∧ (2 : Fin 3) - att (e 0) = 0) := by
      have := hno1 0
      generalize att (e 0) = z at this
      fin_cases z
      · exact .inl ⟨rfl, by decide⟩
      · exact absurd rfl this
      · exact .inr ⟨rfl, by decide⟩
    have hother : ∀ i, att (e i) ≠ att (e 0) → att (e i) = 2 - att (e 0) := fun i hi ↦ by
      have := hno1 i
      rcases hb02 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] at hi ⊢ <;>
        generalize att (e i) = z at this hi <;> fin_cases z <;>
        first | decide | exact absurd rfl this | exact absurd rfl hi
    have h3b : att (e 3) = 2 - att (e 0) := hother 3 fun h' ↦
      absurd (hinjk 3 0 h' (he₃.2.trans he₃.1.symm)) (by decide)
    have hj'b : att (e (3 - j)) = 2 - att (e 0) := hother _ fun h' ↦ by
      have himg : (e (3 - j)).val.val.1 = (e j).val.val.1 := by
        rcases hj12 with ⟨rfl, h''⟩ | ⟨rfl, h''⟩ <;> rw [h'']
        · exact he₂.2.trans he₂.1.symm
        · exact he₂.1.trans he₂.2.symm
      have := hinjk _ _ (h'.trans hj.symm) himg
      rcases hj12 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd this (by decide)
    -- the sizes at the ends: `|B| = k₂ = k_j` and `|B'| = k₅ = k_{j'}`
    have hpe0 : (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.castSucc = (0 : Fin 3) ∨
        j.succ = (0 : Fin 3)), (es j : ℤ)) = 1 := by
      rw [Finset.sum_filter, Fin.sum_univ_two, hes1, hes1]
      simp (config := {decide := true})
    have hpe2 : (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.castSucc = (2 : Fin 3) ∨
        j.succ = (2 : Fin 3)), (es j : ℤ)) = 1 := by
      rw [Finset.sum_filter, Fin.sum_univ_two, hes1, hes1]
      simp (config := {decide := true})
    have hk0 := hkle 0
    have hkj := hkle j
    have hk3 := hkle 3
    have hkj' := hkle (3 - j)
    rw [hj] at hkj
    rw [h3b] at hk3
    rw [hj'b] at hkj'
    have eb := hreq (att (e 0))
    have eb' := hreq (2 - att (e 0))
    rw [hfilt] at eb eb'
    rcases hj12 with ⟨rfl, hj'⟩ | ⟨rfl, hj'⟩ <;> rw [hj'] at hj'b hkj' <;>
      rcases hb02 with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> rw [hb'] at h3b hj'b hk3 hkj' eb' <;>
      rw [hb] at hj eb hk0 hkj <;>
      simp only [Fin.sum_univ_four, hb, hj, h3b, hj'b, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hpe0, hpe2, hr02.1, hr02.2, hnd0, hnd2, add_zero, zero_add] at eb eb' <;>
      push_cast at eb eb' <;>
    · have := hk0; have := hkj; have := hk3; have := hkj'
      have hk1 := hkle 1
      have hk2 := hkle 2
      obtain ⟨σ, hσ, hσl, hpic⟩ := pair_of_sizes e ℓ (L.source h₁) (by decide) (by decide)
        hb hj hj'b h3b
        (by first
          | exact (by omega : vs 0 = M₀.edgeIndex (e 0).val)
          | exact (by omega : vs 2 = M₀.edgeIndex (e 0).val))
        (by first
          | exact (by omega : M₀.edgeIndex (e 1).val = M₀.edgeIndex (e 0).val)
          | exact (by omega : M₀.edgeIndex (e 2).val = M₀.edgeIndex (e 0).val))
        (by first
          | exact (by omega : vs 2 = M₀.edgeIndex (e 3).val)
          | exact (by omega : vs 0 = M₀.edgeIndex (e 3).val))
        (by first
          | exact (by omega : M₀.edgeIndex (e 2).val = M₀.edgeIndex (e 3).val)
          | exact (by omega : M₀.edgeIndex (e 1).val = M₀.edgeIndex (e 3).val))
        ((hvs 1).symm.trans hv1) (hes1 0) (hes1 1) (hlabAll 0) (hlabAll 1)
      refine ⟨σ, hσl, (B 1).val.1, hinc 1, ?_, hpic⟩
      rw [hside 1]
      have hset : {i | (B (att (e i))).val.1 = (B 1).val.1} = ∅ :=
        Set.eq_empty_of_forall_notMem fun i hi ↦ hno1 i ((hover _).mp hi)
      rw [hset, Set.image_empty]
      rcases hσ with rfl | rfl <;> rfl
  · -- three edges: `r = 1` at both inner vertices (`split3`, `split4`)
    have i1 : (N.datum.toDTMorphism.r (B 1) = 1 ∧ N.datum.graph.ndDegree (B 1).val = 3) ∨
        (N.datum.toDTMorphism.r (B 1) = 2 ∧ N.datum.graph.ndDegree (B 1).val = 2) :=
      hinner 0 1 (Fin.ext rfl) (by decide)
    have i2 : (N.datum.toDTMorphism.r (B 2) = 1 ∧ N.datum.graph.ndDegree (B 2).val = 3) ∨
        (N.datum.toDTMorphism.r (B 2) = 2 ∧ N.datum.graph.ndDegree (B 2).val = 2) :=
      hinner 1 2 (Fin.ext rfl) (by decide)
    have hs4 := hsumr
    rw [Fin.sum_univ_four] at hs4
    have := hr0 0
    have := hr0 3
    have hr1 : N.datum.toDTMorphism.r (B 1) = 1 := by
      rcases i1 with h' | h' <;> rcases i2 with h'' | h'' <;> omega
    have hr2 : N.datum.toDTMorphism.r (B 2) = 1 := by
      rcases i1 with h' | h' <;> rcases i2 with h'' | h'' <;> omega
    have hnd1 : N.datum.graph.ndDegree (B 1).val = 3 := by rcases i1 with h' | h' <;> omega
    have hnd2 : N.datum.graph.ndDegree (B 2).val = 3 := by rcases i2 with h' | h' <;> omega
    have hr03 : N.datum.toDTMorphism.r (B 0) = 0 ∧ N.datum.toDTMorphism.r (B 3) = 0 := by omega
    have hE : ∀ k : Fin 4, Multiset.card ((⟨3, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt k) =
        (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = k ∨ j.succ = k).card := fun k ↦ by
      unfold LocalPicture.edgesAt
      rw [Multiset.card_map]
      rfl
    have d0 := hdeg 0
    have d1 := hdeg 1
    have d2 := hdeg 2
    have d3 := hdeg 3
    rw [hE, hcf] at d0 d1 d2 d3
    simp only [show (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = (0 : Fin 4) ∨
      j.succ = (0 : Fin 4)).card = 1 by decide,
      show (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = (1 : Fin 4) ∨
      j.succ = (1 : Fin 4)).card = 2 by decide,
      show (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = (2 : Fin 4) ∨
      j.succ = (2 : Fin 4)).card = 2 by decide,
      show (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = (3 : Fin 4) ∨
      j.succ = (3 : Fin 4)).card = 1 by decide] at d0 d1 d2 d3
    have hc4 := hfib
    rw [Fin.sum_univ_four] at hc4
    have g0 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B 0).prop
      (hBfib 0).1
    have g3 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B 3).prop
      (hBfib 3).1
    have hnd0 : N.datum.graph.ndDegree (B 0).val = 2 := by omega
    have hnd3 : N.datum.graph.ndDegree (B 3).val = 2 := by omega
    -- one edge `e_a, e_b, e_c, e_d` at each of `B 0, …, B 3`
    have hone : ∀ k, (Finset.univ.filter fun i ↦ att (e i) = k).card = 1 →
        ∃ i, ∀ i', att (e i') = k ↔ i' = i := fun k hk ↦ by
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hk
      exact ⟨i, fun i' ↦ by simpa using Finset.ext_iff.mp hi i'⟩
    obtain ⟨a, ha⟩ := hone 0 (by omega)
    obtain ⟨b, hb⟩ := hone 1 (by omega)
    obtain ⟨c, hc⟩ := hone 2 (by omega)
    obtain ⟨d, hd⟩ := hone 3 (by omega)
    -- `B 0, B 2` above one end of the contracted edge, `B 1, B 3` above the other
    have hend : ∀ k, (B k).val.1 = x ∨ (B k).val.1 = y := fun k ↦
      IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' (hBfib k).2.2
    have hxy' : x ≠ y := fun h' ↦ hxy.ne (congrArg Subtype.val h')
    have hlk : ∀ j : Fin 3, (B j.castSucc).val.1 ≠ (B j.succ).val.1 := fun j h' ↦ by
      have := (N.datum.graph_isLink.mp (hlink j)).1
      rw [hep1] at this
      exact this.ne (congrArg Subtype.val h')
    have hov : ∀ k k' : Fin 4, (B k).val.1 = (B k').val.1 ↔ k.val % 2 = k'.val % 2 := by
      have l0 := hlk 0
      have l1 := hlk 1
      have l2 := hlk 2
      change (B 0).val.1 ≠ (B 1).val.1 at l0
      change (B 1).val.1 ≠ (B 2).val.1 at l1
      change (B 2).val.1 ≠ (B 3).val.1 at l2
      have h02 : (B 0).val.1 = (B 2).val.1 := by
        rcases hend 0 with h0 | h0 <;> rcases hend 1 with h1 | h1 <;>
          rcases hend 2 with h2 | h2 <;>
          first
          | exact h0.trans h2.symm
          | exact absurd (h0.trans h1.symm) l0
          | exact absurd (h1.trans h2.symm) l1
      have h13 : (B 1).val.1 = (B 3).val.1 := by
        rcases hend 1 with h1 | h1 <;> rcases hend 2 with h2 | h2 <;>
          rcases hend 3 with h3 | h3 <;>
          first
          | exact h1.trans h3.symm
          | exact absurd (h1.trans h2.symm) l1
          | exact absurd (h2.trans h3.symm) l2
      intro k k'
      fin_cases k <;> fin_cases k' <;>
        first
        | exact iff_of_true rfl rfl
        | exact iff_of_true h02 rfl
        | exact iff_of_true h02.symm rfl
        | exact iff_of_true h13 rfl
        | exact iff_of_true h13.symm rfl
        | exact iff_of_false l0 (by decide)
        | exact iff_of_false (Ne.symm l0) (by decide)
        | exact iff_of_false l1 (by decide)
        | exact iff_of_false (Ne.symm l1) (by decide)
        | exact iff_of_false l2 (by decide)
        | exact iff_of_false (Ne.symm l2) (by decide)
        | exact iff_of_false (fun h' ↦ l2 (h02.symm.trans h')) (by decide)
        | exact iff_of_false (fun h' ↦ l0 (h13.trans h').symm) (by decide)
    have haa : att (e a) = 0 := (ha a).mpr rfl
    have hbb : att (e b) = 1 := (hb b).mpr rfl
    have hcc : att (e c) = 2 := (hc c).mpr rfl
    have hdd : att (e d) = 3 := (hd d).mpr rfl
    -- the partners `e₂ ~ e₅`, `e₃ ~ e₄` above one edge are above one vertex
    have hπ : ∀ i : Fin 4, ![3, 2, 1, 0] i ≠ i ∧
        (e i).val.val.1 = (e (![3, 2, 1, 0] i)).val.val.1 := fun i ↦ by
        fin_cases i
        · exact ⟨by decide, he₃.1.trans he₃.2.symm⟩
        · exact ⟨by decide, he₂.1.trans he₂.2.symm⟩
        · exact ⟨by decide, he₂.2.trans he₂.1.symm⟩
        · exact ⟨by decide, he₃.2.trans he₃.1.symm⟩
    have hmate : ∀ (i : Fin 4) (k k' : Fin 4), att (e i) = k →
        (∀ q, att (e q) = k → q = i) → (k.val % 2 = k'.val % 2) → k ≠ k' →
        (∀ q, att (e q) = k' → att (e q) = k') → att (e (![3, 2, 1, 0] i)) = k' := by
      intro i k k' hik huk hkk hne _
      have h1 := (hov _ _).mp (hsame i _ (hπ i).2)
      rw [hik] at h1
      have hlt := (att (e (![3, 2, 1, 0] i))).isLt
      have hne' : att (e (![3, 2, 1, 0] i)) ≠ k := fun h' ↦ (hπ i).1 (huk _ h')
      have := k.isLt; have := k'.isLt
      rw [Ne, Fin.ext_iff] at hne hne'
      exact Fin.ext (by omega)
    have hca : c = ![3, 2, 1, 0] a := Eq.symm ((hc _).mp (hmate a 0 2 haa (fun q hq ↦ (ha q).mp hq)
      rfl (by decide) fun q hq ↦ hq))
    have hdb : d = ![3, 2, 1, 0] b := Eq.symm ((hd _).mp (hmate b 1 3 hbb (fun q hq ↦ (hb q).mp hq)
      rfl (by decide) fun q hq ↦ hq))
    have hab' : a ≠ b := fun h' ↦ by rw [h', hbb] at haa; exact absurd haa (by decide)
    have had' : a ≠ d := fun h' ↦ by rw [h', hdd] at haa; exact absurd haa (by decide)
    have hac : (a = 0 ∧ c = 3) ∨ (a = 3 ∧ c = 0) ∨ (a = 1 ∧ c = 2) ∨ (a = 2 ∧ c = 1) := by
      rw [hca]; fin_cases a <;> decide
    have hbd : (b = 0 ∧ d = 3) ∨ (b = 3 ∧ d = 0) ∨ (b = 1 ∧ d = 2) ∨ (b = 2 ∧ d = 1) := by
      rw [hdb]; fin_cases b <;> decide
    have hab : (a = 0 ∨ a = 3) ↔ (b = 1 ∨ b = 2) := by
      rw [hdb] at had'
      revert hab' had'
      fin_cases a <;> fin_cases b <;> decide
    -- the sizes along the path
    have hfil : ∀ (k : Fin 4) (i : Fin 4), (∀ q, att (e q) = k ↔ q = i) →
        ∑ q ∈ Finset.univ.filter (fun q ↦ att (e q) = k), (M₀.edgeIndex (e q).val : ℤ) =
          M₀.edgeIndex (e i).val := fun k i hki ↦ by
      rw [show (Finset.univ.filter fun q ↦ att (e q) = k) = {i} by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hki],
        Finset.sum_singleton]
    have hpe : ∀ k : Fin 4, (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.castSucc = k ∨
        j.succ = k), (es j : ℤ)) = if k = 0 then (es 0 : ℤ) else if k = 1 then
          (es 0 : ℤ) + es 1 else if k = 2 then (es 1 : ℤ) + es 2 else es 2 := fun k ↦ by
      rw [Finset.sum_filter, Fin.sum_univ_three]
      fin_cases k <;> simp (config := {decide := true})
    have e1 := hreq 1
    have e2 := hreq 2
    rw [hr1, hnd1, hpe, hfil 1 b hb] at e1
    rw [hr2, hnd2, hpe, hfil 2 c hc] at e2
    simp only [Fin.isValue, ↓reduceIte] at e1 e2
    have hloc0 := (DTMorphism.local_r0_nd2 hcmN hdngN hr03.1 hnd0).2.2
    have hloc3 := (DTMorphism.local_r0_nd2 hcmN hdngN hr03.2 hnd3).2.2
    have s0 : N.datum.edgeIndex (ep 0) = N.datum.vertexIndex (B 0) :=
      hloc0 _ ⟨(hlink 0).inc_left, hepnd 0⟩
    have sa : N.datum.edgeIndex (NE (e a)) = N.datum.vertexIndex (B 0) :=
      hloc0 _ ⟨haa ▸ hNEinc (e a), hNEnd _⟩
    have s2 : N.datum.edgeIndex (ep 2) = N.datum.vertexIndex (B 3) :=
      hloc3 _ ⟨(hlink 2).inc_right, hepnd 2⟩
    have sd : N.datum.edgeIndex (NE (e d)) = N.datum.vertexIndex (B 3) :=
      hloc3 _ ⟨hdd ▸ hNEinc (e d), hNEnd _⟩
    rw [hes, hvs] at s0 s2
    rw [hNEidx, hvs] at sa sd
    have b1 : es 0 + es 1 ≤ vs 1 := by
      rw [← hes, ← hes, ← hvs]
      exact N.datum.toDTMorphism.edgeIndex_add_le_vertexIndex (hlink 0).inc_right
        (hlink 1).inc_left (fun h' ↦ by have := congrArg Fin.val (hepi h'); simp at this)
        ((hep1 0).trans (hep1 1).symm)
    have b2 : es 1 + es 2 ≤ vs 2 := by
      rw [← hes, ← hes, ← hvs]
      exact N.datum.toDTMorphism.edgeIndex_add_le_vertexIndex (hlink 1).inc_right
        (hlink 2).inc_left (fun h' ↦ by have := congrArg Fin.val (hepi h'); simp at this)
        ((hep1 1).trans (hep1 2).symm)
    have kb := hkle b
    have kc := hkle c
    rw [hbb] at kb
    rw [hcc] at kc
    have hpos1 : 1 ≤ es 1 := by rw [← hes]; exact N.datum.edgeIndex_pos _
    push_cast at e1 e2
    have hv1 : vs 1 = M₀.edgeIndex (e b).val := by omega
    have hv1' : vs 1 = es 0 + es 1 := by omega
    have hv2 : vs 2 = M₀.edgeIndex (e c).val := by omega
    have hv2' : vs 2 = es 1 + es 2 := by omega
    obtain ⟨σ, hσ, hσl, hpic⟩ := split_of_sizes e ℓ (L.source h₁) he hsz hac hbd hab haa hbb hcc
      hdd sa.symm s0 hv1 hv1' hv2 hv2' sd.symm s2 hpos1 (hlabℓ 0 0 a (.inl rfl) hnd0 haa)
      (hlab₁ 1 hnd1 hnd2) (hlabℓ 2 3 d (.inr rfl) hnd3 hdd)
    have h01 : (B (att (e 0))).val.1 ≠ (B (att (e 1))).val.1 := fun h' ↦ by
      have h1 := hall h' a
      have h2 := hall h' b
      rw [haa] at h1
      rw [hbb] at h2
      exact hlk 0 (h1.trans h2.symm)
    refine ⟨σ, hσl, (B (att (e 1))).val.1, hinc _, ?_, hpic⟩
    rcases hσ with rfl | rfl <;> exact hsideU h01

/-- Var26, §5.4, Configuration A (L1663–1864), C row: with the paper's labelling
(`k₂ ≤ k₃ ≤ k₄ ≤ k₅`), every member of `P*(M₀)`, read through a compatible identification, has a
listed shape: its side and its picture at `A` are those of
`DV19.GluingDatum.V2.T3.exists_member_of_listed`. -/
theorem members_complete (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (he : Monotone fun i ↦ M₀.edgeIndex (e i).val) {t₂ t₃ : E(T.contract {t.val})}
    (he₂ : (e 1).val.val.1 = t₂ ∧ (e 2).val.val.1 = t₂)
    (he₃ : (e 0).val.val.1 = t₃ ∧ (e 3).val.val.1 = t₃) (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (ℓ : Fin 4 → Fin m)
    (hℓ : ∀ i, ∃ hh : E(combinatorialType M.graph), h.edgeOver (e i).val.val ∈ hh.val ∧
      L.source hh = ℓ i)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) :
    ∃ σ ∈ listed (fun i ↦ M₀.edgeIndex (e i).val), ∃ x : V(N.tree),
      N.tree.Inc N.edge.val x.val ∧ N.side f x ∩ W4.edgesAt t u = σ.sideAtU t₂ ∧
        N.HasPictureVia f A (picture e ℓ (L.source h₁) σ) := by
  obtain ⟨P, hP⟩ := CompatibleMember.exists_hasPictureVia hM hg A (fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega) N hN f
  obtain ⟨σ, hσ, z, hz, hzs, hPσ | hPσ⟩ := exists_listed_of_hasPictureVia L huv hM h hg hH hw hA e
    he he₂ he₃ h₁ hh₁ ℓ hℓ N hN f hf hP
  · exact ⟨σ, hσ, z, hz, hzs, hPσ ▸ hP⟩
  · exact ⟨σ, hσ, z, hz, hzs, hPσ ▸ hP.reverse⟩

end Statements

end T3

namespace T2

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Var26, §5.4, Configuration B (L1874–1879): a picture `A_u – A_v – B′` with the two merged edges
at `A_u` (size `|e₁| = k_a + k_b`), `e₅` at `A_v` (size `k₅`) and the third edge `e_c` at `B′`
(size `|e″| = k_c`), labels `λ(h₁)` and `ℓ c`, is that of the shape of `c`, read in one
direction. -/
theorem merge_of_sizes (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ : Fin 4 → Fin m) (ℓ₁ : Fin m)
    {vs : Fin 3 → ℕ} {es : Fin 2 → ℕ} {el : Fin 2 → Fin m} {att : M₀.graph.ndEdges A.val → Fin 3}
    {b b' : Fin 3} {jb jb' : Fin 2}
    (hb : (b = 0 ∧ b' = 2 ∧ jb = 0 ∧ jb' = 1) ∨ (b = 2 ∧ b' = 0 ∧ jb = 1 ∧ jb' = 0))
    {c : Fin 4} (hc : c = 0 ∨ c = 1 ∨ c = 2) (h₃ : att (e 3) = 1) (hcb : att (e c) = b')
    (hother : ∀ i, i ≠ c → i ≠ 3 → att (e i) = b)
    (hvb : vs b + M₀.edgeIndex (e c).val = M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 1).val +
      M₀.edgeIndex (e 2).val)
    (hjb : es jb = vs b) (hv₁ : vs 1 = M₀.edgeIndex (e 3).val)
    (hjb' : es jb' = M₀.edgeIndex (e c).val) (hvb' : vs b' = M₀.edgeIndex (e c).val)
    (hl : el jb = ℓ₁) (hl' : el jb' = ℓ c) :
    ∃ σ : Shape, (⟨2, vs, es, el, att⟩ : LocalPicture M₀ A m) = picture e ℓ ℓ₁ σ ∨
      (⟨2, vs, es, el, att⟩ : LocalPicture M₀ A m).reverse = picture e ℓ ℓ₁ σ := by
  have hval : ∀ i, att (e i) = if i = 3 then 1 else if i = c then b' else b := fun i ↦ by
    split_ifs with h1 h2
    · rw [h1]; exact h₃
    · rw [h2]; exact hcb
    · exact hother i h2 h1
  rcases hc with rfl | rfl | rfl <;>
    rcases hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨.merge34, .inl (V2.T3.mk_two_eq (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun x ↦ ?_)⟩
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp [hl, hl']
    · obtain ⟨i, rfl⟩ := e.surjective x
      change att (e i) = ![2, 0, 0, 1] (e.symm (e i))
      rw [hval, Equiv.symm_apply_apply]
      fin_cases i <;> rfl
  · refine ⟨.merge34, .inr (V2.T3.mk_two_eq (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun x ↦ ?_)⟩
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp [hl, hl']
    · obtain ⟨i, rfl⟩ := e.surjective x
      change (att (e i)).rev = ![2, 0, 0, 1] (e.symm (e i))
      rw [hval, Equiv.symm_apply_apply]
      fin_cases i <;> rfl
  · refine ⟨.merge24, .inl (V2.T3.mk_two_eq (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun x ↦ ?_)⟩
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp [hl, hl']
    · obtain ⟨i, rfl⟩ := e.surjective x
      change att (e i) = ![0, 2, 0, 1] (e.symm (e i))
      rw [hval, Equiv.symm_apply_apply]
      fin_cases i <;> rfl
  · refine ⟨.merge24, .inr (V2.T3.mk_two_eq (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun x ↦ ?_)⟩
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp [hl, hl']
    · obtain ⟨i, rfl⟩ := e.surjective x
      change (att (e i)).rev = ![0, 2, 0, 1] (e.symm (e i))
      rw [hval, Equiv.symm_apply_apply]
      fin_cases i <;> rfl
  · refine ⟨.merge23, .inl (V2.T3.mk_two_eq (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun x ↦ ?_)⟩
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp [hl, hl']
    · obtain ⟨i, rfl⟩ := e.surjective x
      change att (e i) = ![0, 0, 2, 1] (e.symm (e i))
      rw [hval, Equiv.symm_apply_apply]
      fin_cases i <;> rfl
  · refine ⟨.merge23, .inr (V2.T3.mk_two_eq (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun x ↦ ?_)⟩
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp <;> omega
    · fin_cases i <;> simp [hl, hl']
    · obtain ⟨i, rfl⟩ := e.surjective x
      change (att (e i)).rev = ![0, 0, 2, 1] (e.symm (e i))
      rw [hval, Equiv.symm_apply_apply]
      fin_cases i <;> rfl

section Statements

variable {u v : V(T)}

set_option maxHeartbeats 1000000 in
-- The case analysis (three lengths of path) is one long proof over a large context (the
-- picture, its witnesses and the edges over the `e i`).
/-- Var26, §5.4, Configuration B (L1874–1879), the member side of the C row: a picture of a member
of `P*(M₀)` at the 4-valent vertex `A`, read in one of its two directions, is that of a shape. As
for Configuration A its vertices share `r₀(A) = 2`; now `e₂, e₃, e₄` lie above one edge, so above
one vertex of the tree of the member. That leaves only the path of two edges with `r = 1` at the
middle vertex, which carries `e₅`: the end with two edges is `A_u` (`r = 1`), the other `B′`. -/
theorem exists_shape_of_hasPictureVia (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {t₂ : E(T.contract {t.val})}
    (he₂ : (e 0).val.val.1 = t₂ ∧ (e 1).val.val.1 = t₂ ∧ (e 2).val.val.1 = t₂)
    (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (ℓ : Fin 4 → Fin m)
    (hℓ : ∀ i, ∃ hh : E(combinatorialType M.graph), h.edgeOver (e i).val.val ∈ hh.val ∧
      L.source hh = ℓ i)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {P : LocalPicture M₀ A m}
    (hP : N.HasPictureVia f A P) :
    ∃ σ : Shape, ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
      N.side f x ∩ W4.edgesAt t u = {t₂} ∧
        (P = picture e ℓ (L.source h₁) σ ∨ P.reverse = picture e ℓ (L.source h₁) σ) := by
  classical
  -- `A` is the vertex of Lemma 5.1: above `w₀`, with `r₀(A) = 4 - val w₀ = 2`
  obtain ⟨A₁, hAW, -, hA₁r, hA₁B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A₁ := by
    by_contra hne
    have := (hA₁B A hne).1
    omega
  have hrA : M₀.toDTMorphism.r A = 2 := by rw [hw] at hA₁r; push_cast at hA₁r; omega
  have hsum := sum_edgeIndex_eq huv hM h hg hH hw hA e
  have hsz := sizes huv hM h hg hH hw hA e he₂
  -- the four edges lie above the two edges `t₂ ≠ t₃` of `T₀` at `w₀`
  have hpos := M₀.vertexIndex_pos A
  have ht3 : (e 3).val.val.1 ≠ t₂ := fun h' ↦ by
    have hle := M₀.toDTMorphism.sum_edgeIndex_le_vertexIndex
      (M₀.toDTMorphism.map_inc (e 0).prop.1)
      (Finset.univ.map ⟨fun i ↦ (e i).val, fun a b hab ↦ e.injective (Subtype.ext hab)⟩)
      fun z hz ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        refine ⟨(e i).prop.1, ?_⟩
        change (e i).val.val.1 = (e 0).val.val.1
        fin_cases i
        · rfl
        · exact he₂.2.1.trans he₂.1.symm
        · exact he₂.2.2.trans he₂.1.symm
        · exact h'.trans he₂.1.symm
    rw [Finset.sum_map] at hle
    change ∑ i, M₀.edgeIndex (e i).val ≤ M₀.vertexIndex A at hle
    omega
  have hrng : Set.range (fun i ↦ (e i).val.val.1) = W4.edgesAt t u := by
    have hsub : Set.range (fun i ↦ (e i).val.val.1) ⊆ W4.edgesAt t u := by
      rintro _ ⟨i, rfl⟩
      have := M₀.toDTMorphism.map_inc (x := A) (e i).prop.1
      rw [hAW] at this
      exact this
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
    rw [W3.ncard_edgesAt, hw, ← Set.ncard_pair (Ne.symm ht3)]
    exact Set.ncard_le_ncard (by
      rintro _ (rfl | rfl)
      · exact ⟨0, he₂.1⟩
      · exact ⟨3, rfl⟩) (Set.toFinite _)
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  obtain ⟨-, hcmN, hdngN, -, h3N⟩ := CompatibleMember.localFacts hM h hg hH N hN
  have hgN := N.genus_limit hM hg hN f
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  obtain ⟨x, y, hxy⟩ : ∃ x y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  set A' := f.toGraphIso.vertexEquiv A with hA'def
  have hA' : N.limit.toDTMorphism.vertexMap A' = contractVertex {N.edge.val} x := by
    rw [N.vertexMap_vertexEquiv, hAW, N.vertexEquiv_eq_contractVertex h huv hg hcmM hcmN f hxy]
  have hrA' : N.limit.toDTMorphism.r A' = 2 := by rw [f.r_toGraphIso]; exact hrA
  obtain ⟨n, vs, es, el, att⟩ := P
  obtain ⟨B, ep, hBi, hepi, hBr, her, hlink, hvs, hes, hlab, hatt⟩ := id hP
  change Fin (n + 1) → V(N.datum.graph) at B
  change Fin n → E(N.datum.graph) at ep
  dsimp only at hBr her hlink hvs hes hlab hatt
  have hBfib : ∀ k, (B k).val ∈ V(ndFibre N.limit N.datum A') := fun k ↦ by
    obtain ⟨hc, hd⟩ := (hBr (B k)).mp ⟨k, rfl⟩
    exact ⟨hd, (B k).prop, hc⟩
  have hr0 : ∀ k, 0 ≤ N.datum.toDTMorphism.r (B k) := fun k ↦ N.datum.toDTMorphism.r_nonneg _
  have hsumr : ∑ k, N.datum.toDTMorphism.r (B k) = 2 := by
    rw [CompatibleMember.HasPictureVia.sum_r_eq (P := ⟨n, vs, es, el, att⟩) hgN hcmN
      (hN.isFD_of_card_add_one hM h hg hH).hasFullRank hxy hA' hBi hBr, hrA']
  have hpair : ∀ k k', k ≠ k' →
      N.datum.toDTMorphism.r (B k) + N.datum.toDTMorphism.r (B k') ≤ 2 := fun k k' hkk ↦ by
    have := N.isLimit.r_add_r_le_of_contractsTo hxy hgN _ hA' (hBfib k).2.2 (hBfib k').2.2
      fun h' ↦ hkk (hBi h')
    rwa [hrA'] at this
  have hdeg : ∀ k, N.datum.graph.ndDegree (B k).val =
      Multiset.card ((⟨n, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt k) +
        Nat.card {x // att x = k} := fun k ↦
    CompatibleMember.HasPictureVia.ndDegree_eq (P := ⟨n, vs, es, el, att⟩) hgN hBi hepi hBr her
      hlink hatt k
  have hreq := fun k ↦ CompatibleMember.HasPictureVia.r_eq_sum (P := ⟨n, vs, es, el, att⟩) hgN
    hdngN e hBi hepi hBr her hlink hatt hvs hes k
  have hep1 : ∀ j, (ep j).val.1 = N.edge := fun j ↦ ((her (ep j)).mp ⟨j, rfl⟩).1.1
  have hepnd : ∀ j, ¬ N.datum.graph.IsDanglingEdge (ep j).val := fun j ↦
    ((her (ep j)).mp ⟨j, rfl⟩).2
  have hcf : ∀ a, Nat.card {x // att x = a} =
      (Finset.univ.filter fun i ↦ att (e i) = a).card := fun a ↦ by
    rw [← LocalPicture.natCard_attach_eq e (fun i ↦ att (e i)) a]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [Equiv.apply_symm_apply])
  have hfib : ∑ a, (Finset.univ.filter fun i ↦ att (e i) = a).card = 4 := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun i _ ↦ Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  -- not one vertex: it would carry the four edges at `A`
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h0 := hdeg 0
    have hc0 : Multiset.card ((⟨0, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt 0) = 0 := by
      simp [LocalPicture.edgesAt]
    have hc4 : Nat.card {x // att x = 0} = 4 := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ Fin.ext (by omega)), Nat.card_coe_set_eq,
        ← ndDegree_eq_ncard_ndEdges, hA]
    have := h3N (B 0).val
    omega
  -- an inner vertex has `r = 1` and `nd = 3`: two of its edges lie above the contracted edge
  have hinner : ∀ j₀ j₁ : Fin n, j₀.succ = j₁.castSucc → j₀ ≠ j₁ →
      (N.datum.toDTMorphism.r (B j₁.castSucc) = 1 ∧
        N.datum.graph.ndDegree (B j₁.castSucc).val = 3) ∨
      (N.datum.toDTMorphism.r (B j₁.castSucc) = 2 ∧
        N.datum.graph.ndDegree (B j₁.castSucc).val = 2) := by
    intro j₀ j₁ hj hne'
    have hne : ep j₀ ≠ ep j₁ := fun h' ↦ hne' (hepi h')
    have hm0 : ep j₀ ∈ {ε ∈ N.datum.graph.ndEdges (B j₁.castSucc).val |
        N.datum.toDTMorphism.edgeMap ε = N.edge} :=
      ⟨⟨by rw [← hj]; exact (hlink j₀).inc_right, hepnd j₀⟩, hep1 j₀⟩
    have hm1 : ep j₁ ∈ {ε ∈ N.datum.graph.ndEdges (B j₁.castSucc).val |
        N.datum.toDTMorphism.edgeMap ε = N.edge} :=
      ⟨⟨(hlink j₁).inc_left, hepnd j₁⟩, hep1 j₁⟩
    have hd := h3N (B j₁.castSucc).val
    have h2 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph
      (B j₁.castSucc).prop (hBfib _).1
    have hl := DTMorphism.ncard_ndEdges_edgeMap_le hcmN hdngN (A := B j₁.castSucc) (by omega)
      N.edge
    have h2le : 2 ≤ {ε ∈ N.datum.graph.ndEdges (B j₁.castSucc).val |
        N.datum.toDTMorphism.edgeMap ε = N.edge}.ncard := by
      rw [← Set.ncard_pair hne]
      exact Set.ncard_le_ncard (by rintro z (rfl | rfl) <;> assumption) (Set.toFinite _)
    exact hl.2 h2le
  have hn4 : n < 4 := by
    by_contra hn
    have a1 := hinner ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ext rfl) (by simp [Fin.ext_iff])
    have a2 := hinner ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.ext rfl) (by simp [Fin.ext_iff])
    have a3 := hinner ⟨2, by omega⟩ ⟨3, by omega⟩ (Fin.ext rfl) (by simp [Fin.ext_iff])
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ N.datum.toDTMorphism.r (B k))
      (Finset.subset_univ {Fin.castSucc ⟨1, by omega⟩, Fin.castSucc ⟨2, by omega⟩,
        Fin.castSucc ⟨3, by omega⟩}) (fun k _ _ ↦ hr0 k)
    rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_pair (by simp [Fin.ext_iff]),
      hsumr] at hsub
    omega
  -- the edges of the member over the `e i`
  set NE : M₀.graph.ndEdges A.val → E(N.datum.graph) := fun x ↦
    ⟨N.isLimit.edgeOver (f.toGraphIso.edgeEquiv x.val).val, N.datum.mem_edgeSet_graph' _⟩
    with hNEdef
  have hNEinc : ∀ x, N.datum.graph.Inc (NE x).val (B (att x)).val := by
    rintro ⟨⟨⟨s, c⟩, hsc⟩, hx⟩
    induction c using Quotient.inductionOn with | h j => ?_
    exact hatt ⟨⟨⟨s, Quotient.mk _ j⟩, hsc⟩, hx⟩ (f.tree.edgeEquiv s) (f.edgePerm s j) rfl
  have hNEnd : ∀ x, ¬ N.datum.graph.IsDanglingEdge (NE x).val := fun x hd ↦
    x.prop.2 ((f.toGraphIso.isDanglingEdge_edgeEquiv_iff M₀.connected_graph x.val).mp
      ((N.isLimit.isDanglingEdge_edgeOver_iff hgN _).mp hd))
  have hNEt : ∀ x, (NE x).val.1 ≠ N.edge := fun x hE ↦
    (f.tree.edgeEquiv x.val.val.1).prop.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val hE))
  have hNEinj : Function.Injective NE := fun x x' h' ↦
    Subtype.ext (f.toGraphIso.edgeEquiv.injective
      (Subtype.ext (N.isLimit.edgeOver_injective (congrArg Subtype.val h'))))
  have hNEidx : ∀ x, N.datum.edgeIndex (NE x) = M₀.edgeIndex x.val := fun x ↦ by
    rw [N.isLimit.edgeIndex_edgeOver, f.edgeIndex_toGraphIso]
  have hNEmap : ∀ i j, N.datum.toDTMorphism.edgeMap (NE (e i)) =
      N.datum.toDTMorphism.edgeMap (NE (e j)) ↔ (e i).val.val.1 = (e j).val.val.1 := by
    intro i j
    constructor
    · intro h'
      change ofContractEdge (f.tree.edgeEquiv (e i).val.val.1) =
        ofContractEdge (f.tree.edgeEquiv (e j).val.val.1) at h'
      have h2 := congrArg Subtype.val h'
      exact f.tree.edgeEquiv.injective (Subtype.ext h2)
    · intro h'
      change ofContractEdge (f.tree.edgeEquiv (e i).val.val.1) =
        ofContractEdge (f.tree.edgeEquiv (e j).val.val.1)
      rw [h']
  have hkle : ∀ i, M₀.edgeIndex (e i).val ≤ vs (att (e i)) := fun i ↦ by
    rw [← hNEidx, ← hvs]
    exact N.datum.toDTMorphism.edgeIndex_le_vertexIndex (hNEinc (e i))
  -- the sides: an edge of `T₀` at `w₀` is on the side of the vertex its `e i` is attached to
  have hlinkB : ∀ k, ∃ y' : V(N.tree), N.tree.IsLink N.edge.val (B k).val.1.val y'.val :=
    fun k ↦ by
      rcases IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' (hBfib k).2.2 with h' | h'
      · exact ⟨y, h' ▸ hxy⟩
      · exact ⟨x, h' ▸ hxy.symm⟩
  have hfst : ∀ k i, (B (att (e i))).val.1 = (B k).val.1 ↔
      (e i).val.val.1 ∈ N.side f (B k).val.1 := fun k i ↦ by
    obtain ⟨y', hya⟩ := hlinkB k
    exact W4.fst_eq_iff_mem_side h huv hg hcmM N hcmN f hya hAW ((hBr _).mp ⟨_, rfl⟩).1
      (e i).prop.1 (hatt (e i))
  have hside : ∀ k, N.side f (B k).val.1 ∩ W4.edgesAt t u =
      (fun i ↦ (e i).val.val.1) '' {i | (B (att (e i))).val.1 = (B k).val.1} := by
    intro k
    ext s
    constructor
    · rintro ⟨hs, hsW⟩
      rw [← hrng] at hsW
      obtain ⟨i, rfl⟩ := hsW
      exact ⟨i, (hfst k i).mpr hs, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(hfst k i).mp hi, ?_⟩
      rw [← hrng]
      exact ⟨i, rfl⟩
  have hsame : ∀ i j, (e i).val.val.1 = (e j).val.val.1 →
      (B (att (e i))).val.1 = (B (att (e j))).val.1 := fun i j hij ↦ by
    have h1 := (hfst (att (e i)) i).mp rfl
    rw [hij] at h1
    exact ((hfst (att (e i)) j).mpr h1).symm
  have hinc : ∀ k, N.tree.Inc N.edge.val (B k).val.1.val := fun k ↦ by
    obtain ⟨y', hya⟩ := hlinkB k
    exact hya.inc_left
  have hlab₁ : ∀ j, N.datum.graph.ndDegree (B j.castSucc).val = 3 →
      N.datum.graph.ndDegree (B j.succ).val = 3 → el j = L.source h₁ := by
    intro j hd0 hd1
    obtain ⟨hNh, hmem, hsrc⟩ := hlab j
    have hstep : ∀ a b, ChainStep N.datum.graph a b → a ∈ ({(ep j).val} : Set _) →
        b ∈ ({(ep j).val} : Set _) := by
      rintro a b ⟨w, hw2, hwa, -⟩ ha
      exfalso
      rw [Set.mem_singleton_iff.mp ha] at hwa
      rw [degree_eq_incidenceCount] at hw2
      rcases (deleteDangling_inc_iff.mp hwa).1.eq_or_eq_of_isLink (hlink j) with h' | h' <;>
        rw [h'] at hw2
      · exact absurd hd0 (by rw [show N.datum.graph.ndDegree _ = 2 from hw2]; omega)
      · exact absurd hd1 (by rw [show N.datum.graph.ndDegree _ = 2 from hw2]; omega)
    have hchain : ∀ ε ∈ hNh.val, ε.1 = N.edge := by
      intro ε hε
      rw [val_eq_chain_of_mem hmem] at hε
      rw [Set.mem_singleton_iff.mp (chain_subset_of_forall_chainStep hstep rfl hε)]
      exact hep1 j
    have heq := N.free_subsingleton hgN hNh (N.labelling.source.symm (L.source h₁)) hchain
      (fun ε hε ↦ CompatibleMember.fst_eq_edge_of_mem_source_symm hg hgN f hf hh₁ hε)
    rw [← hsrc, heq, Equiv.apply_symm_apply]
  -- the label of a path edge at a divalent vertex is that of the edge `e i` attached there
  have hlabℓ : ∀ (j : Fin n) (k : Fin (n + 1)) (i : Fin 4), (k = j.castSucc ∨ k = j.succ) →
      N.datum.graph.ndDegree (B k).val = 2 → att (e i) = k → el j = ℓ i := by
    intro j k i hk hd2 hik
    obtain ⟨hNh, hmem, hsrc⟩ := hlab j
    have hdeg2 : N.datum.graph.deleteDangling.degree (B k).val = 2 := by
      rw [degree_eq_incidenceCount]
      exact hd2
    have hjk : N.datum.graph.deleteDangling.Inc (ep j).val (B k).val := by
      refine deleteDangling_inc_iff.mpr ⟨?_, hepnd j⟩
      rcases hk with rfl | rfl
      · exact (hlink j).inc_left
      · exact (hlink j).inc_right
    have hik' : N.datum.graph.deleteDangling.Inc (NE (e i)).val (B k).val :=
      deleteDangling_inc_iff.mpr ⟨hik ▸ hNEinc (e i), hNEnd _⟩
    have hmemNE : (NE (e i)).val ∈ hNh.val := by
      rw [val_eq_chain_of_mem hmem]
      exact mem_chain_of_inc_of_mem hdeg2 (mem_chain_self (by
        rw [edgeSet_deleteDangling]; exact ⟨(ep j).prop, hepnd j⟩)) hjk hik'
    obtain ⟨hh, hhm, hhl⟩ := hℓ i
    rw [← hsrc, ← hhl]
    revert hhm hmemNE
    generalize e i = z
    obtain ⟨⟨⟨s, c⟩, hsc⟩, hx⟩ := z
    induction c using Quotient.inductionOn with | h q => ?_
    intro hmemNE hhm
    exact (hf.2 hh hNh s q hhm hmemNE).symm
  -- `e₂, e₃, e₄` lie above one vertex of the tree of the member
  have h01 := hsame 0 1 (he₂.1.trans he₂.2.1.symm)
  have h02 := hsame 0 2 (he₂.1.trans he₂.2.2.symm)
  have hsideT : (B (att (e 3))).val.1 ≠ (B (att (e 0))).val.1 →
      N.side f (B (att (e 0))).val.1 ∩ W4.edgesAt t u = {t₂} := fun hne ↦ by
    rw [hside]
    have hset : {i | (B (att (e i))).val.1 = (B (att (e 0))).val.1} = {0, 1, 2} := by
      ext i
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      change (B (att (e i))).val.1 = (B (att (e 0))).val.1 ↔ _
      fin_cases i
      · exact iff_of_true rfl (by decide)
      · exact iff_of_true h01.symm (by decide)
      · exact iff_of_true h02.symm (by decide)
      · exact iff_of_false hne (by decide)
    rw [hset, Set.image_insert_eq, Set.image_pair, he₂.1, he₂.2.1, he₂.2.2, Set.pair_eq_singleton,
      Set.insert_eq_of_mem rfl]
  rw [Fin.sum_univ_four] at hsum
  have hfilt : ∀ c, ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = c),
      (M₀.edgeIndex (e i).val : ℤ) = ∑ i, if att (e i) = c then (M₀.edgeIndex (e i).val : ℤ)
        else 0 := fun c ↦ Finset.sum_filter _ _
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
  · -- one edge: `e₂, e₃, e₄` would all be at one end
    exfalso
    have hk01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
    have hE1 : ∀ a : Fin 2,
        Multiset.card ((⟨1, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt a) = 1 := fun a ↦ by
      have h' := LocalPicture.edgesAt_of_length_eq_one
        (⟨1, vs, es, el, att⟩ : LocalPicture M₀ A m) rfl a
      exact (congrArg Multiset.card h').trans (Multiset.card_singleton _)
    have hc2 := hfib
    rw [Fin.sum_univ_two] at hc2
    have hcard2 : ∀ a : Fin 2, (Finset.univ.filter fun i ↦ att (e i) = a).card = 2 := by
      have b0 := hdeg 0
      have b1 := hdeg 1
      rw [hE1, hcf] at b0 b1
      have := h3N (B 0).val
      have := h3N (B 1).val
      intro a
      rcases hk01 a with rfl | rfl <;> omega
    have hnd3 : ∀ a, N.datum.graph.ndDegree (B a).val = 3 := fun a ↦ by
      rw [hdeg, hE1, hcf, hcard2]
    have hpe : ∀ a : Fin 2, (∑ j ∈ Finset.univ.filter
        (fun j : Fin 1 ↦ j.castSucc = a ∨ j.succ = a), (es j : ℤ)) = es 0 := fun a ↦ by
      rw [Finset.filter_true_of_mem fun j _ ↦ by fin_cases j; rcases hk01 a with rfl | rfl <;> simp]
      simp
    have hl0 : N.datum.graph.IsLink (ep 0).val (B 0).val (B 1).val := hlink 0
    have hT : N.tree.IsLink N.edge.val (B 0).val.1.val (B 1).val.1.val := by
      have := (N.datum.graph_isLink.mp hl0).1
      rwa [hep1] at this
    have hover : ∀ a a' : Fin 2, (B a).val.1 = (B a').val.1 → a = a' := fun a a' h' ↦ by
      rcases hk01 a with rfl | rfl <;> rcases hk01 a' with rfl | rfl
      · rfl
      · exact absurd (congrArg Subtype.val h') hT.ne
      · exact absurd (congrArg Subtype.val h').symm hT.ne
      · rfl
    have a1 := hover _ _ h01
    have a2 := hover _ _ h02
    have hc := hcard2 (att (e 0))
    have h3le : ({0, 1, 2} : Finset (Fin 4)).card ≤
        (Finset.univ.filter fun i ↦ att (e i) = att (e 0)).card := by
      refine Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · rfl
      · exact a1.symm
      · exact a2.symm
    rw [hc] at h3le
    exact absurd h3le (by decide)
  · -- two edges
    have hinn : (N.datum.toDTMorphism.r (B 1) = 1 ∧ N.datum.graph.ndDegree (B 1).val = 3) ∨
        (N.datum.toDTMorphism.r (B 1) = 2 ∧ N.datum.graph.ndDegree (B 1).val = 2) :=
      hinner 0 1 (Fin.ext rfl) (by decide)
    have hT0 : N.tree.IsLink N.edge.val (B 0).val.1.val (B 1).val.1.val := by
      have := (N.datum.graph_isLink.mp (hlink 0)).1
      rwa [hep1] at this
    have hT1 : N.tree.IsLink N.edge.val (B 1).val.1.val (B 2).val.1.val := by
      have := (N.datum.graph_isLink.mp (hlink 1)).1
      rwa [hep1] at this
    have hover : ∀ k : Fin 3, (B k).val.1 = (B 1).val.1 ↔ k = 1 := by
      have h01 : (B 0).val.1 ≠ (B 1).val.1 := fun h' ↦ hT0.ne (congrArg Subtype.val h')
      have h21 : (B 2).val.1 ≠ (B 1).val.1 := fun h' ↦ hT1.ne (congrArg Subtype.val h').symm
      intro k
      fin_cases k
      · exact iff_of_false h01 (by decide)
      · exact iff_of_true rfl rfl
      · exact iff_of_false h21 (by decide)
    have hE : ∀ k : Fin 3, Multiset.card ((⟨2, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt k) =
        (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = k ∨ j.succ = k).card := fun k ↦ by
      unfold LocalPicture.edgesAt
      rw [Multiset.card_map]
      rfl
    have d0 := hdeg 0
    have d1 := hdeg 1
    have d2 := hdeg 2
    rw [hE, hcf] at d0 d1 d2
    simp only [show (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (0 : Fin 3) ∨
      j.succ = (0 : Fin 3)).card = 1 by decide,
      show (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (1 : Fin 3) ∨
      j.succ = (1 : Fin 3)).card = 2 by decide,
      show (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (2 : Fin 3) ∨
      j.succ = (2 : Fin 3)).card = 1 by decide] at d0 d1 d2
    have hc3 := hfib
    rw [Fin.sum_univ_three] at hc3
    have u0 := h3N (B 0).val
    have u2 := h3N (B 2).val
    have hs3 := hsumr
    rw [Fin.sum_univ_three] at hs3
    have := hr0 0
    have := hr0 2
    have g0 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B 0).prop
      (hBfib 0).1
    have g2 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B 2).prop
      (hBfib 2).1
    rcases hinn with ⟨hr1, hnd1⟩ | ⟨hr1, hnd1⟩
    · -- `r = 1` at `B 1`, which carries `e₅`
      obtain ⟨α', hα'⟩ := Finset.card_eq_one.mp (show (Finset.univ.filter
        fun i ↦ att (e i) = 1).card = 1 by omega)
      have hatt1 : ∀ i, att (e i) = 1 ↔ i = α' := fun i ↦ by
        have := Finset.ext_iff.mp hα' i
        simpa using this
      have h0n : att (e 0) ≠ 1 := fun h0 ↦ by
        have h1 : att (e 1) = 1 := (hover _).mp (by rw [← h01, h0])
        have := ((hatt1 0).mp h0).trans ((hatt1 1).mp h1).symm
        exact absurd this (by decide)
      have h1n : att (e 1) ≠ 1 := fun h1 ↦ h0n ((hover _).mp (by rw [h01, h1]))
      have h2n : att (e 2) ≠ 1 := fun h2 ↦ h0n ((hover _).mp (by rw [h02, h2]))
      have h3 : att (e 3) = 1 := by
        have : α' = 0 ∨ α' = 1 ∨ α' = 2 ∨ α' = 3 := by fin_cases α' <;> simp
        rcases this with rfl | rfl | rfl | rfl
        · exact absurd ((hatt1 0).mpr rfl) h0n
        · exact absurd ((hatt1 1).mpr rfl) h1n
        · exact absurd ((hatt1 2).mpr rfl) h2n
        · exact (hatt1 3).mpr rfl
      -- the end `b` with two edges, the end `b'` with one, `e_c`
      obtain ⟨b, b', jb, jb', hb, hcb, hcb'⟩ : ∃ (b b' : Fin 3) (jb jb' : Fin 2),
          ((b = 0 ∧ b' = 2 ∧ jb = 0 ∧ jb' = 1) ∨ (b = 2 ∧ b' = 0 ∧ jb = 1 ∧ jb' = 0)) ∧
          (Finset.univ.filter fun i ↦ att (e i) = b).card = 2 ∧
          (Finset.univ.filter fun i ↦ att (e i) = b').card = 1 := by
        rcases (show (Finset.univ.filter fun i ↦ att (e i) = 0).card = 2 ∨
          (Finset.univ.filter fun i ↦ att (e i) = 0).card = 1 by omega) with h' | h'
        · exact ⟨0, 2, 0, 1, .inl ⟨rfl, rfl, rfl, rfl⟩, h', by omega⟩
        · exact ⟨2, 0, 1, 0, .inr ⟨rfl, rfl, rfl, rfl⟩, by omega, h'⟩
      obtain ⟨c, hcS⟩ := Finset.card_eq_one.mp hcb'
      have hattc : ∀ i, att (e i) = b' ↔ i = c := fun i ↦ by
        have := Finset.ext_iff.mp hcS i
        simpa using this
      have hb1 : b ≠ 1 ∧ b' ≠ 1 ∧ b ≠ b' := by
        rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> decide
      have hc3 : c ≠ 3 := fun h' ↦ hb1.2.1 (((hattc c).mpr rfl).symm.trans (h' ▸ h3))
      have hc012 : c = 0 ∨ c = 1 ∨ c = 2 := by
        revert hc3; generalize c = z; fin_cases z <;> decide
      have hother : ∀ i, i ≠ c → i ≠ 3 → att (e i) = b := fun i hic hi3 ↦ by
        have hn1 : att (e i) ≠ 1 := fun h' ↦ hi3 ((hatt1 i).mp h' |>.trans
          ((hatt1 3).mp h3).symm)
        have hnb' := (hattc i).not.mpr hic
        rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> revert hn1 hnb' <;>
          generalize att (e i) = z <;> fin_cases z <;> decide
      have hndb : N.datum.graph.ndDegree (B b).val = 3 := by
        rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> omega
      have hndb' : N.datum.graph.ndDegree (B b').val = 2 := by
        rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> omega
      -- the two edges at `b` lie above `t₂`, so `r(B b) = 1` and `r(B b') = 0`
      obtain ⟨i₁, i₂, h12ne, hi₁, hi₂, himg⟩ : ∃ i₁ i₂ : Fin 4, i₁ ≠ i₂ ∧ att (e i₁) = b ∧
          att (e i₂) = b ∧ (e i₁).val.val.1 = (e i₂).val.val.1 := by
        rcases hc012 with rfl | rfl | rfl
        · exact ⟨1, 2, by decide, hother 1 (by decide) (by decide),
            hother 2 (by decide) (by decide), he₂.2.1.trans he₂.2.2.symm⟩
        · exact ⟨0, 2, by decide, hother 0 (by decide) (by decide),
            hother 2 (by decide) (by decide), he₂.1.trans he₂.2.2.symm⟩
        · exact ⟨0, 1, by decide, hother 0 (by decide) (by decide),
            hother 1 (by decide) (by decide), he₂.1.trans he₂.2.1.symm⟩
      have hsumb : N.datum.toDTMorphism.r (B b) + N.datum.toDTMorphism.r (B b') = 1 := by
        rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> omega
      have hrb : N.datum.toDTMorphism.r (B b) = 1 := by
        have := hr0 b
        have := hr0 b'
        by_contra hne
        have hrb0 : N.datum.toDTMorphism.r (B b) = 0 := by omega
        have hinj := (DTMorphism.local_r0_nd3 hcmN hdngN hrb0 hndb).1
        exact h12ne (e.injective (hNEinj (hinj ⟨hi₁ ▸ hNEinc (e i₁), hNEnd _⟩
          ⟨hi₂ ▸ hNEinc (e i₂), hNEnd _⟩ ((hNEmap i₁ i₂).mpr himg))))
      have hrb' : N.datum.toDTMorphism.r (B b') = 0 := by omega
      -- the sizes
      have hpe : ∀ k : Fin 3, (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.castSucc = k ∨
          j.succ = k), (es j : ℤ)) = if k = 0 then (es 0 : ℤ) else if k = 1 then
            (es 0 : ℤ) + es 1 else es 1 := fun k ↦ by
        rw [Finset.sum_filter, Fin.sum_univ_two]
        fin_cases k <;> simp (config := {decide := true})
      have hpeb : (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.castSucc = b ∨ j.succ = b),
          (es j : ℤ)) = es jb := by
        rcases hb with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩
        · simpa using hpe 0
        · simpa using hpe 2
      have hS1 : ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = 1),
          (M₀.edgeIndex (e i).val : ℤ) = M₀.edgeIndex (e 3).val := by
        rw [show (Finset.univ.filter fun i ↦ att (e i) = 1) = {3} by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [hatt1, (hatt1 3).mp h3], Finset.sum_singleton]
      have hSb' : ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = b'),
          (M₀.edgeIndex (e i).val : ℤ) = M₀.edgeIndex (e c).val := by
        rw [hcS, Finset.sum_singleton]
      have hfib' := Finset.sum_fiberwise Finset.univ (fun i ↦ att (e i))
        (fun i ↦ (M₀.edgeIndex (e i).val : ℤ))
      rw [Fin.sum_univ_three, Fin.sum_univ_four] at hfib'
      have hSb : ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = b),
          (M₀.edgeIndex (e i).val : ℤ) + M₀.edgeIndex (e c).val + M₀.edgeIndex (e 3).val =
          M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 1).val + M₀.edgeIndex (e 2).val +
            M₀.edgeIndex (e 3).val := by
        rw [← hS1, ← hSb']
        rcases hb with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> linarith
      have eb := hreq b
      have e1 := hreq 1
      rw [hrb, hndb, hpeb] at eb
      rw [hr1, hnd1, hpe 1, hS1] at e1
      simp only [Fin.isValue, ↓reduceIte] at e1
      have bb : es jb ≤ vs b := by
        rw [← hes, ← hvs]
        exact N.datum.toDTMorphism.edgeIndex_le_vertexIndex (by
          rcases hb with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩
          · exact (hlink 0).inc_left
          · exact (hlink 1).inc_right)
      have b12 : M₀.edgeIndex (e i₁).val + M₀.edgeIndex (e i₂).val ≤ vs b := by
        rw [← hNEidx, ← hNEidx, ← hvs]
        exact N.datum.toDTMorphism.edgeIndex_add_le_vertexIndex (hi₁ ▸ hNEinc (e i₁))
          (hi₂ ▸ hNEinc (e i₂)) (fun h' ↦ h12ne (e.injective (hNEinj h')))
          ((hNEmap i₁ i₂).mpr himg)
      have b1 : es 0 + es 1 ≤ vs 1 := by
        rw [← hes, ← hes, ← hvs]
        exact N.datum.toDTMorphism.edgeIndex_add_le_vertexIndex (hlink 0).inc_right
          (hlink 1).inc_left (fun h' ↦ zero_ne_one (hepi h')) ((hep1 0).trans (hep1 1).symm)
      have k3 := hkle 3
      rw [h3] at k3
      have hS2 : ∑ i ∈ Finset.univ.filter (fun i ↦ att (e i) = b), (M₀.edgeIndex (e i).val : ℤ)
          = M₀.edgeIndex (e i₁).val + M₀.edgeIndex (e i₂).val := by
        rw [show (Finset.univ.filter fun i ↦ att (e i) = b) = {i₁, i₂} from
          (Finset.eq_of_subset_of_card_le (fun q hq ↦ by
            rcases Finset.mem_insert.mp hq with rfl | hq
            · simpa using hi₁
            · rw [Finset.mem_singleton.mp hq]; simpa using hi₂)
            (by rw [hcb, Finset.card_pair h12ne])).symm, Finset.sum_pair h12ne]
      have hlocb' := (DTMorphism.local_r0_nd2 hcmN hdngN hrb' hndb').2.2
      have sjb' : N.datum.edgeIndex (ep jb') = N.datum.vertexIndex (B b') := hlocb' _ ⟨by
        rcases hb with ⟨rfl, rfl, -, rfl⟩ | ⟨rfl, rfl, -, rfl⟩
        · exact (hlink 1).inc_right
        · exact (hlink 0).inc_left, hepnd _⟩
      have sc : N.datum.edgeIndex (NE (e c)) = N.datum.vertexIndex (B b') :=
        hlocb' _ ⟨(hattc c).mpr rfl ▸ hNEinc (e c), hNEnd _⟩
      rw [hes, hvs] at sjb'
      rw [hNEidx, hvs] at sc
      push_cast at eb e1 hSb
      have hvb : vs b + M₀.edgeIndex (e c).val = M₀.edgeIndex (e 0).val +
          M₀.edgeIndex (e 1).val + M₀.edgeIndex (e 2).val := by omega
      have hjb : es jb = vs b := by omega
      have hv1 : vs 1 = M₀.edgeIndex (e 3).val := by omega
      have hl : el jb = L.source h₁ := hlab₁ jb (by
        rcases hb with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩
        · exact hndb
        · exact hnd1) (by
        rcases hb with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩
        · exact hnd1
        · exact hndb)
      have hl' : el jb' = ℓ c := hlabℓ jb' b' c (by
        rcases hb with ⟨rfl, rfl, -, rfl⟩ | ⟨rfl, rfl, -, rfl⟩
        · exact .inr rfl
        · exact .inl rfl) hndb' ((hattc c).mpr rfl)
      obtain ⟨σ, hpic⟩ := merge_of_sizes e ℓ (L.source h₁) hb hc012 h3 ((hattc c).mpr rfl)
        hother hvb hjb hv1 (sjb'.trans sc.symm) sc.symm hl hl'
      refine ⟨σ, (B (att (e 0))).val.1, hinc _, hsideT fun h' ↦ h0n ?_, hpic⟩
      rw [h3] at h'
      exact ((hover _).mp h'.symm)
    · -- `r = 2` at `B 1`: both ends have `r = 0`, and one of them two edges above `t₂`
      exfalso
      have hr02 : N.datum.toDTMorphism.r (B 0) = 0 ∧ N.datum.toDTMorphism.r (B 2) = 0 := by
        omega
      have hnd0 : N.datum.graph.ndDegree (B 0).val = 3 := by omega
      have hnd2 : N.datum.graph.ndDegree (B 2).val = 3 := by omega
      obtain ⟨k', hk', hk'3⟩ : ∃ k' : Fin 3, (k' = 0 ∨ k' = 2) ∧ att (e 3) ≠ k' := by
        rcases (show att (e 3) = 0 ∨ att (e 3) ≠ 0 from em _) with h' | h'
        · exact ⟨2, .inr rfl, by rw [h']; decide⟩
        · exact ⟨0, .inl rfl, h'⟩
      have hck : (Finset.univ.filter fun i ↦ att (e i) = k').card = 2 := by
        rcases hk' with rfl | rfl <;> omega
      obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp hck
      have hi : att (e i) = k' := by simpa using (Finset.ext_iff.mp hS i).mpr (by simp)
      have hj : att (e j) = k' := by simpa using (Finset.ext_iff.mp hS j).mpr (by simp)
      have hi3 : i ≠ 3 := fun h' ↦ hk'3 (h' ▸ hi)
      have hj3 : j ≠ 3 := fun h' ↦ hk'3 (h' ▸ hj)
      have himg : (e i).val.val.1 = (e j).val.val.1 := by
        have ht : ∀ q : Fin 4, q ≠ 3 → (e q).val.val.1 = t₂ := fun q hq ↦ by
          revert hq; generalize q = z; fin_cases z
          · exact fun _ ↦ he₂.1
          · exact fun _ ↦ he₂.2.1
          · exact fun _ ↦ he₂.2.2
          · exact fun h' ↦ absurd rfl h'
        rw [ht i hi3, ht j hj3]
      have hr' : N.datum.toDTMorphism.r (B k') = 0 ∧ N.datum.graph.ndDegree (B k').val = 3 := by
        rcases hk' with rfl | rfl
        · exact ⟨hr02.1, hnd0⟩
        · exact ⟨hr02.2, hnd2⟩
      have hinj := (DTMorphism.local_r0_nd3 hcmN hdngN hr'.1 hr'.2).1
      exact hij (e.injective (hNEinj (hinj ⟨hi ▸ hNEinc (e i), hNEnd _⟩
        ⟨hj ▸ hNEinc (e j), hNEnd _⟩ ((hNEmap i j).mpr himg))))
  · -- three edges: `e₂, e₃, e₄` at three vertices above one end, which has only two
    exfalso
    have i1 : (N.datum.toDTMorphism.r (B 1) = 1 ∧ N.datum.graph.ndDegree (B 1).val = 3) ∨
        (N.datum.toDTMorphism.r (B 1) = 2 ∧ N.datum.graph.ndDegree (B 1).val = 2) :=
      hinner 0 1 (Fin.ext rfl) (by decide)
    have i2 : (N.datum.toDTMorphism.r (B 2) = 1 ∧ N.datum.graph.ndDegree (B 2).val = 3) ∨
        (N.datum.toDTMorphism.r (B 2) = 2 ∧ N.datum.graph.ndDegree (B 2).val = 2) :=
      hinner 1 2 (Fin.ext rfl) (by decide)
    have hs4 := hsumr
    rw [Fin.sum_univ_four] at hs4
    have := hr0 0
    have := hr0 3
    have hr1 : N.datum.toDTMorphism.r (B 1) = 1 := by
      rcases i1 with h' | h' <;> rcases i2 with h'' | h'' <;> omega
    have hr2 : N.datum.toDTMorphism.r (B 2) = 1 := by
      rcases i1 with h' | h' <;> rcases i2 with h'' | h'' <;> omega
    have hnd1 : N.datum.graph.ndDegree (B 1).val = 3 := by rcases i1 with h' | h' <;> omega
    have hnd2 : N.datum.graph.ndDegree (B 2).val = 3 := by rcases i2 with h' | h' <;> omega
    have hr03 : N.datum.toDTMorphism.r (B 0) = 0 ∧ N.datum.toDTMorphism.r (B 3) = 0 := by omega
    have hE : ∀ k : Fin 4, Multiset.card ((⟨3, vs, es, el, att⟩ : LocalPicture M₀ A m).edgesAt k) =
        (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = k ∨ j.succ = k).card := fun k ↦ by
      unfold LocalPicture.edgesAt
      rw [Multiset.card_map]
      rfl
    have d0 := hdeg 0
    have d1 := hdeg 1
    have d2 := hdeg 2
    have d3 := hdeg 3
    rw [hE, hcf] at d0 d1 d2 d3
    simp only [show (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = (0 : Fin 4) ∨
      j.succ = (0 : Fin 4)).card = 1 by decide,
      show (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = (1 : Fin 4) ∨
      j.succ = (1 : Fin 4)).card = 2 by decide,
      show (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = (2 : Fin 4) ∨
      j.succ = (2 : Fin 4)).card = 2 by decide,
      show (Finset.univ.filter fun j : Fin 3 ↦ j.castSucc = (3 : Fin 4) ∨
      j.succ = (3 : Fin 4)).card = 1 by decide] at d0 d1 d2 d3
    have hc4 := hfib
    rw [Fin.sum_univ_four] at hc4
    have g0 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B 0).prop
      (hBfib 0).1
    have g3 := two_le_ndDegree_of_not_isDanglingVertex N.datum.connected_graph (B 3).prop
      (hBfib 3).1
    have hnd0 : N.datum.graph.ndDegree (B 0).val = 2 := by omega
    have hnd3 : N.datum.graph.ndDegree (B 3).val = 2 := by omega
    -- one edge `e_a, e_b, e_c, e_d` at each of `B 0, …, B 3`
    have hone : ∀ k, (Finset.univ.filter fun i ↦ att (e i) = k).card = 1 →
        ∃ i, ∀ i', att (e i') = k ↔ i' = i := fun k hk ↦ by
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hk
      exact ⟨i, fun i' ↦ by simpa using Finset.ext_iff.mp hi i'⟩
    obtain ⟨a, ha⟩ := hone 0 (by omega)
    obtain ⟨b, hb⟩ := hone 1 (by omega)
    obtain ⟨c, hc⟩ := hone 2 (by omega)
    obtain ⟨d, hd⟩ := hone 3 (by omega)
    -- `B 0, B 2` above one end of the contracted edge, `B 1, B 3` above the other
    have hend : ∀ k, (B k).val.1 = x ∨ (B k).val.1 = y := fun k ↦
      IsLimit.fst_eq_or_eq_of_contractsTo hxy hA' (hBfib k).2.2
    have hxy' : x ≠ y := fun h' ↦ hxy.ne (congrArg Subtype.val h')
    have hlk : ∀ j : Fin 3, (B j.castSucc).val.1 ≠ (B j.succ).val.1 := fun j h' ↦ by
      have := (N.datum.graph_isLink.mp (hlink j)).1
      rw [hep1] at this
      exact this.ne (congrArg Subtype.val h')
    have hov : ∀ k k' : Fin 4, (B k).val.1 = (B k').val.1 ↔ k.val % 2 = k'.val % 2 := by
      have l0 := hlk 0
      have l1 := hlk 1
      have l2 := hlk 2
      change (B 0).val.1 ≠ (B 1).val.1 at l0
      change (B 1).val.1 ≠ (B 2).val.1 at l1
      change (B 2).val.1 ≠ (B 3).val.1 at l2
      have h02 : (B 0).val.1 = (B 2).val.1 := by
        rcases hend 0 with h0 | h0 <;> rcases hend 1 with h1 | h1 <;>
          rcases hend 2 with h2 | h2 <;>
          first
          | exact h0.trans h2.symm
          | exact absurd (h0.trans h1.symm) l0
          | exact absurd (h1.trans h2.symm) l1
      have h13 : (B 1).val.1 = (B 3).val.1 := by
        rcases hend 1 with h1 | h1 <;> rcases hend 2 with h2 | h2 <;>
          rcases hend 3 with h3 | h3 <;>
          first
          | exact h1.trans h3.symm
          | exact absurd (h1.trans h2.symm) l1
          | exact absurd (h2.trans h3.symm) l2
      intro k k'
      fin_cases k <;> fin_cases k' <;>
        first
        | exact iff_of_true rfl rfl
        | exact iff_of_true h02 rfl
        | exact iff_of_true h02.symm rfl
        | exact iff_of_true h13 rfl
        | exact iff_of_true h13.symm rfl
        | exact iff_of_false l0 (by decide)
        | exact iff_of_false (Ne.symm l0) (by decide)
        | exact iff_of_false l1 (by decide)
        | exact iff_of_false (Ne.symm l1) (by decide)
        | exact iff_of_false l2 (by decide)
        | exact iff_of_false (Ne.symm l2) (by decide)
        | exact iff_of_false (fun h' ↦ l2 (h02.symm.trans h')) (by decide)
        | exact iff_of_false (fun h' ↦ l0 (h13.trans h').symm) (by decide)
    have hcnt : ∀ k, (Finset.univ.filter fun i ↦ att (e i) = k).card = 1 → ∀ i j,
        att (e i) = k → att (e j) = k → i = j := fun k hk i j hi hj ↦ by
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hk
      have h1 := Finset.ext_iff.mp hq i
      have h2 := Finset.ext_iff.mp hq j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at h1 h2
      exact (h1.mp hi).trans (h2.mp hj).symm
    have hval1 : ∀ k : Fin 4, (Finset.univ.filter fun i ↦ att (e i) = k).card = 1 := by
      intro k
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
      rcases this with rfl | rfl | rfl | rfl <;> omega
    have q01 := (hov _ _).mp h01
    have q02 := (hov _ _).mp h02
    have n01 : att (e 0) ≠ att (e 1) := fun h' ↦
      absurd (hcnt _ (hval1 _) 0 1 rfl h'.symm) (by decide)
    have n02 : att (e 0) ≠ att (e 2) := fun h' ↦
      absurd (hcnt _ (hval1 _) 0 2 rfl h'.symm) (by decide)
    have n12 : att (e 1) ≠ att (e 2) := fun h' ↦
      absurd (hcnt _ (hval1 _) 1 2 rfl h'.symm) (by decide)
    rw [Ne, Fin.ext_iff] at n01 n02 n12
    have := (att (e 0)).isLt
    have := (att (e 1)).isLt
    have := (att (e 2)).isLt
    omega


/-- Var26, §5.4, Configuration B (L1874–1879), C row: every member of `P*(M₀)`, read through a
compatible identification, has one of the three shapes: no Base I (L1874), and its side and
picture at `A` are those of `DV19.GluingDatum.V2.T2.exists_member_of_shape`. No ordering of the
sizes is needed. -/
theorem members_complete (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {t₂ : E(T.contract {t.val})}
    (he₂ : (e 0).val.val.1 = t₂ ∧ (e 1).val.val.1 = t₂ ∧ (e 2).val.val.1 = t₂)
    (h₁ : E(combinatorialType M.graph))
    (hh₁ : h₁.val ⊆ M.edgesAbove t) (ℓ : Fin 4 → Fin m)
    (hℓ : ∀ i, ∃ hh : E(combinatorialType M.graph), h.edgeOver (e i).val.val ∈ hh.val ∧
      L.source hh = ℓ i)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) :
    ∃ σ : Shape, ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val ∧
      N.side f x ∩ W4.edgesAt t u = {t₂} ∧ N.HasPictureVia f A (picture e ℓ (L.source h₁) σ) := by
  obtain ⟨P, hP⟩ := CompatibleMember.exists_hasPictureVia hM hg A (fun hd ↦ by
    have := ndDegree_eq_zero_of_isDanglingVertex hd
    omega) N hN f
  obtain ⟨σ, z, hz, hzs, hPσ | hPσ⟩ := exists_shape_of_hasPictureVia L huv hM h hg hH hw hA e
    he₂ h₁ hh₁ ℓ hℓ N hN f hf hP
  · exact ⟨σ, z, hz, hzs, hPσ ▸ hP⟩
  · exact ⟨σ, z, hz, hzs, hPσ ▸ hP.reverse⟩

end Statements

end T2

end V2

end GluingDatum

end DV19
