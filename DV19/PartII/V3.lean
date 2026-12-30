/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.PictureCount
public import DV19.PartII.SplitPicture
public import DV19.PartII.PictureUnique

/-!
# Part II, Case {v3-nd4}: valency-3 limits (Var26, §5.3)

Var26, §5.3 (L1468–1632). Let the limit `M₀` of `M ∈ 𝔽𝔻_g` at `t = uv` lose one edge of `H`,
with `val w₀ = 3`. In a member the contracted edge `t₁` has a divalent end `u` and a trivalent
end `v` (L1469; Part I's `DV19.GluingDatum.W3.members_side`), and `r₀(A) = 1` (Lemma 5.1), so
(⊞) `k₂ + k₃ + k₄ + k₅ = 2|A| + 1` (L1471–1477). The four non-dangling edges of `G₀` at `A` lie
above all three edges of `T₀` at `w₀` (L1479). We write them `e 0, e 1, e 2, e 3` for the paper's
`e₂, e₃, e₄, e₅` (L1480–1483): `e₂, e₅` above `t₂` with `k₂ ≤ k₅`, `e₃` above `t₃`, `e₄` above
`t₄` with `k₃ ≤ k₄`. With this shift, `Fin.rev` exchanges the indices of `e₂, e₅` and of `e₃, e₄`.

A member is fixed by its base tree, named by the edge of `T₀` at `u` (L1491), and on `T₃`, `T₄`
by the edge `e_δ` above `t₂` that continues across `t₁`:
* on `T₂` (datum `none`, L1493–1498): the picture `A_u –e₁– A_v` with `|A_u| = k₁ = k₂ + k₅` and
  `|A_v| = |A|`; Type III;
* on `T_α`, `α ∈ {3, 4}` (datum `some (α, δ)`, `δ ∈ {2, 5}`, L1500–1517): the picture
  `A′ –e′– A_u –e₁– A_v` with `|A′| = |e′| = k_δ`, `|A_u| = k_α`, `k₁ = k_α - k_δ` and
  `|A_v| = |A| - k_δ`. It exists iff `k_α + k_γ ≥ |A| + 1`, `γ` the other edge above `t₂`. So
  `(4, 2)` always exists (Type II) and `(3, 5)` never; Type I is `(3, 2)` if `k₄ + k₂ ≤ |A|`
  ({v3-nd4-1}) and `(4, 5)` if `k₄ + k₂ ≥ |A| + 1` ({v3-nd4-2}) (L1519–1526).

So each Type has exactly one member (L1632).

## Main definitions

* `DV19.GluingDatum.V3.picture`: the picture at `A` of the member with a given datum.
* `DV19.GluingDatum.V3.listed`: the data of the members.
* `DV19.GluingDatum.V3.atU`, `DV19.GluingDatum.V3.indexAtU`: the edges `e i` whose edges of `H`
  meet `A_u` (the member's Type), and the edge `e i` that gives the edge of `T₀` at `u`.

## Main statements

* `DV19.GluingDatum.V3.sum_edgeIndex` (⊞), `DV19.GluingDatum.V3.range_edge`,
  `DV19.GluingDatum.V3.exists_equiv`: the setting and the paper's labelling.
* `DV19.GluingDatum.V3.exists_member_of_listed` (E, PartII/V3Slot),
  `DV19.GluingDatum.V3.members_complete` (C, PartII/V3Rows).
* `DV19.GluingDatum.V3.hasSplitVia` (Type): the member with datum `D` has the Type of `atU D`.
* `DV19.GluingDatum.V3.listed_eq_of_add_le` ({v3-nd4-1}),
  `DV19.GluingDatum.V3.listed_eq_of_lt_add` ({v3-nd4-2}).
* `DV19.GluingDatum.V3.card_filter_listed` (N): each Type has exactly one datum.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace V3

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A : V(M₀.graph)}

/-- Var26, §5.3 (L1493–1517). The edges `e i` of `G₀` at `A` whose edges of `H` meet `A_u` in the
member with datum `D`: `{e₂, e₅}` on `T₂` (`D = none`, L1498) and `{e_α, e_δ}` on `T_α`
(`D = some (α, δ)`, L1517). Through `DV19.GluingDatum.V3.hasSplitVia` this is the Type:
`{0, 1}` or its complement is Type I, `{0, 2}` or its complement Type II, `{0, 3}` or its
complement Type III (L1229–1234). -/
def atU : Option (Fin 4 × Fin 4) → Finset (Fin 4)
  | none => {0, 3}
  | some p => {p.1, p.2}

/-- Var26, §5.3 (L1491). The edge `e i` of `G₀` at `A` above the edge of `T₀` that the base tree
of the member with datum `D` puts at the divalent end `u` of `t₁`: `e₂` (above `t₂`) on `T₂`
(`D = none`), and `e_α` (above `t_α`) on `T_α` (`D = some (α, δ)`). -/
def indexAtU : Option (Fin 4 × Fin 4) → Fin 4
  | none => 0
  | some p => p.1

/-- On `T₂` the edges `e₂, e₅` meet `A_u`: Type III. -/
example : atU none = {0, 3} ∧ indexAtU none = 0 := by
  decide

/-- The pair `(4, 5)` (Type I in {v3-nd4-2}): `e₄, e₅` meet `A_u`, so `e₂, e₃` meet `A_v`; the
edge of `T₀` at `u` is that of `e₄`. -/
example : (atU (some (2, 3)))ᶜ = {0, 1} ∧ indexAtU (some (2, 3)) = 2 := by
  decide

/-- Degenerate: a pair with `α = δ` is no datum; `atU` then has one element. -/
example : (atU (some (1, 1))).card = 1 := by
  decide

/-- Var26, §5.3 (L1493–1509). The picture at `A` of the member with datum `D`, for
`k i = |e i|`, the label `ℓ₁` of the contracted edge of `H` and the labels `ℓ i` of the edges of
`H(M)` through the edges `e i`.
* `D = none` (base tree `T₂`, L1493–1498): two vertices, `B₀ = A_u` of size `k₂ + k₅` and
  `B₁ = A_v` of size `|A|`, joined by `e₁` of size `k₂ + k₅` and label `ℓ₁`; `e₂, e₅` meet `A_u`,
  `e₃, e₄` meet `A_v`.
* `D = some (α, δ)` (base tree `T_α`, L1500–1509): the path `B₀ = A′`, `B₁ = A_u`, `B₂ = A_v` of
  sizes `k_δ`, `k_α`, `|A| - k_δ`, with `e′ = B₀B₁` of size `k_δ` and the label `ℓ δ` of the edge
  of `H` through `e_δ` (`e′` and `e_δ` meet at the divalent `A′`), and `e₁ = B₁B₂` of size
  `k_α - k_δ` and label `ℓ₁`; `e_δ` meets `A′`, `e_α` meets `A_u`, the other two meet `A_v`.
  The paper leaves `|A′| = k_δ` and `|A_u| = k_α` implicit: they are Lemma 2.20 at the divalent
  `A′` (`r = 0`) and at `A_u` (`r = 1`) with `k_α = k₁ + |e′|`.

(`ℕ` subtraction: on a listed datum, `|A| ≥ k₂ + k₅ ≥ k_δ` (L1485) and `k_α > k_δ` (L1515).) -/
noncomputable def picture (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (D : Option (Fin 4 × Fin 4))
    (ℓ₁ : Fin m) (ℓ : Fin 4 → Fin m) : LocalPicture M₀ A m :=
  match D with
  | none =>
    { length := 1
      vertexSize := ![M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 3).val, M₀.vertexIndex A]
      edgeSize := ![M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 3).val]
      edgeLabel := ![ℓ₁]
      attach := fun x ↦ if e.symm x = 0 ∨ e.symm x = 3 then 0 else 1 }
  | some p =>
    { length := 2
      vertexSize := ![M₀.edgeIndex (e p.2).val, M₀.edgeIndex (e p.1).val,
        M₀.vertexIndex A - M₀.edgeIndex (e p.2).val]
      edgeSize := ![M₀.edgeIndex (e p.2).val,
        M₀.edgeIndex (e p.1).val - M₀.edgeIndex (e p.2).val]
      edgeLabel := ![ℓ p.2, ℓ₁]
      attach := fun x ↦ if e.symm x = p.2 then 0 else if e.symm x = p.1 then 1 else 2 }

/-- On `T₂`, `e₅` meets `A_u`, the first vertex. -/
example (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ₁ : Fin m) (ℓ : Fin 4 → Fin m) :
    (picture e none ℓ₁ ℓ).attach (e 3) = 0 := by
  simp only [picture, Equiv.symm_apply_apply]
  rfl

/-- For the pair `(4, 5)`, `e₂` meets `A_v`, the last vertex. -/
example (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ₁ : Fin m) (ℓ : Fin 4 → Fin m) :
    (picture e (some (2, 3)) ℓ₁ ℓ).attach (e 0) = 2 := by
  simp only [picture, Equiv.symm_apply_apply]
  rfl

/-- The contribution of the picture on `T₂` (DV19, L2924–2933): `c(ℓ₁) / k₁`, `k₁ = k₂ + k₅`. -/
example (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ₁ : Fin m) (ℓ : Fin 4 → Fin m) (c : Fin m → ℝ) :
    (picture e none ℓ₁ ℓ).contribution c =
      c ℓ₁ / (M₀.edgeIndex (e 0).val + M₀.edgeIndex (e 3).val) := by
  change ∑ i : Fin 1, _ = _
  simp [picture]

/-- The contribution of the picture of the pair `(4, 5)`: `e′` carries the label of `e₅` and has
size `k₅`, and `k₁ = k₄ - k₅`. -/
example (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ₁ : Fin m) (ℓ : Fin 4 → Fin m) (c : Fin m → ℝ) :
    (picture e (some (2, 3)) ℓ₁ ℓ).contribution c =
      c (ℓ 3) / M₀.edgeIndex (e 3).val +
        c ℓ₁ / (M₀.edgeIndex (e 2).val - M₀.edgeIndex (e 3).val : ℕ) := by
  change ∑ i : Fin 2, _ = _
  simp [picture, Fin.sum_univ_two]

/-- Var26, §5.3 (L1491–1526). The data of the members, for the indices `k i = |e i|` and
`a = |A|`: `none` (base tree `T₂`, which always exists, L1493–1498), and the pairs `some (α, δ)`
with `α ∈ {1, 2}` (the paper's `3, 4`), `δ ∈ {0, 3}` (the paper's `2, 5`) and
`k_α + k_γ ≥ a + 1`, where `γ = δ.rev` is the other edge above `t₂` (L1511–1515). -/
def listed (k : Fin 4 → ℕ) (a : ℕ) : Finset (Option (Fin 4 × Fin 4)) :=
  insert none ((((({1, 2} : Finset (Fin 4)) ×ˢ ({0, 3} : Finset (Fin 4))).filter
    fun p ↦ a + 1 ≤ k p.1 + k p.2.rev)).image some)

/-- A small wall in {v3-nd4-2}: `k = (1, 1, 2, 1)`, `|A| = 2` (`k₄ + k₂ = 3 ≥ |A| + 1`). Type I
is the pair `(4, 5)`, so `T₄` carries two members (Types I and II). -/
example : listed ![1, 1, 2, 1] 2 = {none, some (2, 0), some (2, 3)} := by
  decide

/-- A wall in {v3-nd4-1}: `k = (1, 2, 2, 2)`, `|A| = 3` (`k₄ + k₂ = 3 ≤ |A|`). Type I is the pair
`(3, 2)`. -/
example : listed ![1, 2, 2, 2] 3 = {none, some (2, 0), some (1, 0)} := by
  decide

/-- One member of each Type at the wall `k = (1, 1, 2, 1)`, `|A| = 2`. -/
example : ∀ s : Fin 3, ((listed ![1, 1, 2, 1] 2).filter fun D ↦
    atU D = {0, s.succ} ∨ (atU D)ᶜ = {0, s.succ}).card = 1 := by
  decide

/-- Degenerate: with all `k i = 0` (no such edges, `k i ≥ 1`) only `T₂` is listed. -/
example : listed (fun _ ↦ 0) 0 = {none} := by
  decide

/-- The paper's labelling as a permutation (L1479–1483): a map `f` on `Fin 4` with three values
takes one of them twice, so `f` can be listed by a permutation `σ` with `f (σ 0) = f (σ 3)` and
`f` injective on `σ {0, 1, 2}`, ordered by a given `k` so that `k (σ 0) ≤ k (σ 3)` and
`k (σ 1) ≤ k (σ 2)`. -/
theorem exists_perm_of_ncard_range_eq_three {X : Type*} (f : Fin 4 → X) (k : Fin 4 → ℕ)
    (hf : (Set.range f).ncard = 3) :
    ∃ σ : Equiv.Perm (Fin 4), f (σ 0) = f (σ 3) ∧ Set.InjOn (f ∘ σ) {0, 1, 2} ∧
      k (σ 0) ≤ k (σ 3) ∧ k (σ 1) ≤ k (σ 2) := by
  classical
  -- four distinct `a, b, c, d` with `f a = f b` and three values, listed as `a, c, d, b`
  have key : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      f a = f b → f a ≠ f c → f a ≠ f d → f c ≠ f d → k a ≤ k b → k c ≤ k d →
      ∃ σ : Equiv.Perm (Fin 4), f (σ 0) = f (σ 3) ∧ Set.InjOn (f ∘ σ) {0, 1, 2} ∧
        k (σ 0) ≤ k (σ 3) ∧ k (σ 1) ≤ k (σ 2) := by
    intro a b c d hab hac had hbc hbd hcd hfab hfac hfad hfcd hkab hkcd
    have hinj : Function.Injective ![a, c, d, b] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    refine ⟨Equiv.ofBijective _ hinj.bijective_of_finite, ?_, ?_, ?_, ?_⟩
    · simpa using hfab
    · intro x hx y hy hxy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
    · simpa using hkab
    · simpa using hkcd
  -- `f` is not injective: `f a = f b` with `a ≠ b`; `c, d` are the other two
  have hni : ¬ Function.Injective f := fun hi ↦ by
    rw [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_fin] at hf
    omega
  obtain ⟨a, b, hfab, hab⟩ := Function.not_injective_iff.mp hni
  obtain ⟨c, d, hcd, hcdeq⟩ := Finset.card_eq_two.mp
    (show ({a, b} : Finset (Fin 4))ᶜ.card = 2 by
      rw [Finset.card_compl, Finset.card_pair hab, Fintype.card_fin])
  have hc : c ∈ ({a, b} : Finset (Fin 4))ᶜ := by rw [hcdeq]; simp
  have hd : d ∈ ({a, b} : Finset (Fin 4))ᶜ := by rw [hcdeq]; simp
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
  have hall : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d := fun i ↦ by
    by_cases hi : i ∈ ({a, b} : Finset (Fin 4))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      tauto
    · rw [← Finset.mem_compl, hcdeq] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      tauto
  -- the values `f a, f c, f d` are distinct: otherwise `f` would take at most two values
  have h2 : ∀ p q : X, Set.range f ⊆ {p, q} → False := fun p q hpq ↦ by
    have := (Set.ncard_le_ncard hpq (Set.toFinite _)).trans (Set.ncard_insert_le p {q})
    rw [Set.ncard_singleton] at this
    omega
  have hfac : f a ≠ f c := fun heq ↦ h2 (f a) (f d) fun x ⟨i, hi⟩ ↦ by
    subst hi
    rcases hall i with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inl hfab.symm, .inl heq.symm, .inr rfl]
  have hfad : f a ≠ f d := fun heq ↦ h2 (f a) (f c) fun x ⟨i, hi⟩ ↦ by
    subst hi
    rcases hall i with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inl hfab.symm, .inr rfl, .inl heq.symm]
  have hfcd : f c ≠ f d := fun heq ↦ h2 (f a) (f c) fun x ⟨i, hi⟩ ↦ by
    subst hi
    rcases hall i with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inl hfab.symm, .inr rfl, .inr heq.symm]
  have hfbc : f b ≠ f c := fun h' ↦ hfac (hfab.trans h')
  have hfbd : f b ≠ f d := fun h' ↦ hfad (hfab.trans h')
  -- order each pair by `k`
  rcases le_total (k a) (k b) with h₁ | h₁ <;> rcases le_total (k c) (k d) with h₂ | h₂
  · exact key a b c d hab (Ne.symm hc.1) (Ne.symm hd.1) (Ne.symm hc.2) (Ne.symm hd.2) hcd hfab
      hfac hfad hfcd h₁ h₂
  · exact key a b d c hab (Ne.symm hd.1) (Ne.symm hc.1) (Ne.symm hd.2) (Ne.symm hc.2)
      (Ne.symm hcd) hfab hfad hfac (Ne.symm hfcd) h₁ h₂
  · exact key b a c d (Ne.symm hab) (Ne.symm hc.2) (Ne.symm hd.2) (Ne.symm hc.1) (Ne.symm hd.1)
      hcd hfab.symm hfbc hfbd hfcd h₁ h₂
  · exact key b a d c (Ne.symm hab) (Ne.symm hd.2) (Ne.symm hc.2) (Ne.symm hd.1) (Ne.symm hc.1)
      (Ne.symm hcd) hfab.symm hfbd hfbc (Ne.symm hfcd) h₁ h₂

section Statements

variable {u v : V(T)}

/-- Var26, §5.3, (⊞) (L1471–1477). If `val w₀ = 3`, the non-dangling edges of `G₀` at the
4-valent vertex `A` satisfy `k₂ + k₃ + k₄ + k₅ = 2|A| + 1`: Lemma 2.20 (DV19, Lemma 54,
`DV19.DTMorphism.DanglingNoGlue.frozen_r_eq`) with `r₀(A) = 4 - val w₀ = 1` (Lemma 5.1,
`DV19.GluingDatum.IsLimit.nontrivalent_vertex`). -/
theorem sum_edgeIndex (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val) :
    ∑ i, M₀.edgeIndex (e i).val = 2 * M₀.vertexIndex A + 1 := by
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  -- `A` is the vertex of Lemma 5.1, so `r₀(A) = 4 - val w₀ = 1`
  obtain ⟨A', -, hA'4, hA'r, hA'B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A' := by
    by_contra hne
    have := (hA'B A hne).1
    omega
  have hreq := DTMorphism.DanglingNoGlue.r_eq M₀.toDTMorphism hdng₀ A
  -- the sum over `E_nd(A)`, read through the listing `e`
  rw [hA'r, hw, hA, ← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv e,
    finsum_eq_sum_of_fintype] at hreq
  change (4 : ℤ) - (3 : ℕ) = ((4 : ℕ) : ℤ) - 2 + 2 * (M₀.vertexIndex A : ℤ) -
    ∑ i, (M₀.edgeIndex (e i).val : ℤ) at hreq
  have : ((∑ i, M₀.edgeIndex (e i).val : ℕ) : ℤ) = 2 * M₀.vertexIndex A + 1 := by
    push_cast at hreq ⊢
    linarith
  exact_mod_cast this

/-- Var26, §5.3 (L1479). If `val w₀ = 3`, the four non-dangling edges of `G₀` at the 4-valent
vertex `A` lie above all three edges of `T₀` at `w₀`: above at most two, they would have
`∑ k i ≤ 2|A|` (balancing, `DV19.DTMorphism.sum_edgeIndex_le_vertexIndex`), against (⊞). So
exactly two of them lie above one edge. (The paper also cites no-return, which is not needed.) -/
theorem range_edge (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (hA : M₀.graph.ndDegree A.val = 4) (e : Fin 4 ≃ M₀.graph.ndEdges A.val) :
    Set.range (fun i ↦ (e i).val.val.1) = W4.edgesAt t u := by
  classical
  have hsum := sum_edgeIndex huv hM h hg hH hw hA e
  obtain ⟨A', hA'W, hA'4, -, hA'B⟩ := h.nontrivalent_vertex huv hM hg hH
  obtain rfl : A = A' := by
    by_contra hne
    have := (hA'B A hne).1
    omega
  set f : Fin 4 → E(T.contract {t.val}) := fun i ↦ (e i).val.val.1 with hf
  -- the edges lie above edges of `T₀` at `w₀`
  have hinc : ∀ i, (T.contract {t.val}).Inc (f i).val (contractVertex {t.val} u).val := fun i ↦ by
    have := M₀.toDTMorphism.map_inc (e i).prop.1
    rwa [hA'W] at this
  have hsub : Set.range f ⊆ W4.edgesAt t u := by
    rintro _ ⟨i, rfl⟩
    exact hinc i
  -- balancing: the indices above each edge of `T₀` add up to at most `|A|`
  have hle : ∑ i, M₀.edgeIndex (e i).val ≤ (Finset.univ.image f).card * M₀.vertexIndex A := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image f) (g := f)
      fun i _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ i), ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun s hs ↦ ?_
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hs
    have := M₀.toDTMorphism.sum_edgeIndex_le_vertexIndex (M₀.toDTMorphism.map_inc (e i₀).prop.1)
      ((Finset.univ.filter fun i ↦ f i = f i₀).map
        ⟨fun i ↦ (e i).val, fun a b hab ↦ e.injective (Subtype.ext hab)⟩) fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
          exact ⟨(e i).prop.1, (Finset.mem_filter.mp hi).2⟩
    rwa [Finset.sum_map] at this
  have hcard : (Finset.univ.image f).card = (Set.range f).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  -- above at most two edges, `∑ k i ≤ 2|A|`, against (⊞)
  by_contra hne
  have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_ne hne) (Set.toFinite _)
  rw [W3.ncard_edgesAt, hw, ← hcard] at hlt
  have := Nat.mul_le_mul_right (M₀.vertexIndex A) (show (Finset.univ.image f).card ≤ 2 by omega)
  omega

/-- Var26, §5.3, the labelling (L1479–1483). If `val w₀ = 3`, the four non-dangling edges of `G₀`
at the 4-valent vertex `A` can be listed as `e 0, e 1, e 2, e 3` (the paper's `e₂, …, e₅`) with
`e₂, e₅` above one edge `t₂` of `T₀`, `e₂, e₃, e₄` above three distinct edges `t₂, t₃, t₄`,
`k₂ ≤ k₅` and `k₃ ≤ k₄`. From `DV19.GluingDatum.V3.range_edge`. -/
theorem exists_equiv (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (hA : M₀.graph.ndDegree A.val = 4) :
    ∃ e : Fin 4 ≃ M₀.graph.ndEdges A.val, (e 0).val.val.1 = (e 3).val.val.1 ∧
      Set.InjOn (fun i ↦ (e i).val.val.1) {0, 1, 2} ∧
      M₀.edgeIndex (e 0).val ≤ M₀.edgeIndex (e 3).val ∧
      M₀.edgeIndex (e 1).val ≤ M₀.edgeIndex (e 2).val := by
  have h4 : Nat.card (M₀.graph.ndEdges A.val) = 4 := by
    rw [Nat.card_coe_set_eq, ← ndDegree_eq_ncard_ndEdges, hA]
  have : Finite (M₀.graph.ndEdges A.val) := Nat.finite_of_card_ne_zero (by omega)
  set e₀ := (Finite.equivFinOfCardEq h4).symm
  have h3 : (Set.range fun i ↦ (e₀ i).val.val.1).ncard = 3 := by
    rw [range_edge huv hM h hg hH hw hA e₀, W3.ncard_edgesAt, hw]
  obtain ⟨σ, h03, hinj, hk03, hk12⟩ :=
    exists_perm_of_ncard_range_eq_three _ (fun i ↦ M₀.edgeIndex (e₀ i).val) h3
  exact ⟨σ.trans e₀, h03, hinj, hk03, hk12⟩

omit [(T.contract {t.val}).Loopless] in
/-- Var26, §5.3 (L1498, L1517): the member with the picture
`DV19.GluingDatum.V3.picture e D ℓ₁ ℓ` has the Type of `atU D`: it resolves `A` with the
`e i`, `i ∈ atU D`, at one end. The edge of its `H` above the contracted edge is `e₁` alone,
between `A_u` and `A_v`; on `T_α` the edge `e′` lies in the edge of `H` through `e_δ`. The
hypothesis `hD` (the paper's `α ≠ δ`) excludes the pairs that are no data. -/
theorem hasSplitVia (L : M.Labelling m m) (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (e : Fin 4 ≃ M₀.graph.ndEdges A.val)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (D : Option (Fin 4 × Fin 4)) (hD : ∀ p ∈ D, p.1 ≠ p.2) (ℓ₁ : Fin m) (ℓ : Fin 4 → Fin m)
    (hP : N.HasPictureVia f A (picture e D ℓ₁ ℓ)) :
    N.HasSplitVia f A (e '' ↑(atU D)) := by
  rcases D with _ | ⟨a, b⟩
  · -- `T₂`: `A_u = B₀` carries `e₁`, `e₂`, `e₅`; `A_v = B₁` carries `e₁`, `e₃`, `e₄`.
    have hB₀ : Multiset.card ((picture e none ℓ₁ ℓ).edgesAt 0) +
        Nat.card {x // (picture e none ℓ₁ ℓ).attach x = 0} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 1 ↦ j.castSucc = (0 : Fin 2) ∨ j.succ = 0).card +
        Nat.card {x // (if e.symm x = 0 ∨ e.symm x = 3 then (0 : Fin 2) else 1) = 0} = 3
      rw [LocalPicture.natCard_attach_eq e fun j ↦ if j = 0 ∨ j = 3 then (0 : Fin 2) else 1]
      decide
    have hB₁ : Multiset.card ((picture e none ℓ₁ ℓ).edgesAt 1) +
        Nat.card {x // (picture e none ℓ₁ ℓ).attach x = 1} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 1 ↦ j.castSucc = (1 : Fin 2) ∨ j.succ = 1).card +
        Nat.card {x // (if e.symm x = 0 ∨ e.symm x = 3 then (0 : Fin 2) else 1) = 1} = 3
      rw [LocalPicture.natCard_attach_eq e fun j ↦ if j = 0 ∨ j = 3 then (0 : Fin 2) else 1]
      decide
    have key := CompatibleMember.hasSplitVia_of_hasPictureVia (P := picture e none ℓ₁ ℓ) hM hg
      N hN f hP 0 1 Fin.zero_lt_one hB₀ hB₁ (fun x ↦ by
        change (if e.symm x = 0 ∨ e.symm x = 3 then (0 : Fin 2) else 1) ≤ 0 ∨
          (1 : Fin 2) ≤ (if e.symm x = 0 ∨ e.symm x = 3 then (0 : Fin 2) else 1)
        split_ifs <;> decide)
    convert key using 1
    ext x
    obtain ⟨j, rfl⟩ := e.surjective x
    change e j ∈ e '' ↑({0, 3} : Finset (Fin 4)) ↔
      (if e.symm (e j) = 0 ∨ e.symm (e j) = 3 then (0 : Fin 2) else 1) ≤ 0
    rw [Set.mem_image_equiv, Equiv.symm_apply_apply, Finset.mem_coe]
    revert j
    decide
  · -- `T_α` with `(α, δ) = (a, b)`: `A_u = B₁` carries `e′`, `e₁`, `e_α`; `A_v = B₂` carries
    -- `e₁` and the two edges other than `e_α`, `e_δ`.
    have hab : a ≠ b := hD (a, b) rfl
    have hc₁ : ∀ a b : Fin 4, a ≠ b → (Finset.univ.filter fun j ↦
        (if j = b then (0 : Fin 3) else if j = a then 1 else 2) = 1).card = 1 := by
      decide
    have hc₂ : ∀ a b : Fin 4, a ≠ b → (Finset.univ.filter fun j ↦
        (if j = b then (0 : Fin 3) else if j = a then 1 else 2) = 2).card = 2 := by
      decide
    have hB₁ : Multiset.card ((picture e (some (a, b)) ℓ₁ ℓ).edgesAt 1) +
        Nat.card {x // (picture e (some (a, b)) ℓ₁ ℓ).attach x = 1} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (1 : Fin 3) ∨ j.succ = 1).card +
        Nat.card {x // (if e.symm x = b then (0 : Fin 3) else if e.symm x = a then 1 else 2) = 1}
          = 3
      rw [LocalPicture.natCard_attach_eq e
        fun j ↦ if j = b then (0 : Fin 3) else if j = a then 1 else 2, hc₁ a b hab]
      decide
    have hB₂ : Multiset.card ((picture e (some (a, b)) ℓ₁ ℓ).edgesAt 2) +
        Nat.card {x // (picture e (some (a, b)) ℓ₁ ℓ).attach x = 2} = 3 := by
      rw [LocalPicture.card_edgesAt]
      change (Finset.univ.filter fun j : Fin 2 ↦ j.castSucc = (2 : Fin 3) ∨ j.succ = 2).card +
        Nat.card {x // (if e.symm x = b then (0 : Fin 3) else if e.symm x = a then 1 else 2) = 2}
          = 3
      rw [LocalPicture.natCard_attach_eq e
        fun j ↦ if j = b then (0 : Fin 3) else if j = a then 1 else 2, hc₂ a b hab]
      decide
    have key := CompatibleMember.hasSplitVia_of_hasPictureVia
      (P := picture e (some (a, b)) ℓ₁ ℓ) hM hg N hN f hP 1 2 (show (1 : Fin 3) < 2 by decide)
      hB₁ hB₂ (fun x ↦ by
        change (if e.symm x = b then (0 : Fin 3) else if e.symm x = a then 1 else 2) ≤ 1 ∨
          (2 : Fin 3) ≤ (if e.symm x = b then (0 : Fin 3) else if e.symm x = a then 1 else 2)
        split_ifs <;> decide)
    convert key using 1
    ext x
    change x ∈ e '' ↑({a, b} : Finset (Fin 4)) ↔
      (if e.symm x = b then (0 : Fin 3) else if e.symm x = a then 1 else 2) ≤ 1
    rw [Set.mem_image_equiv, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    split_ifs with h₁ h₂
    · exact iff_of_true (Or.inr h₁) (by decide)
    · exact iff_of_true (Or.inl h₂) (by decide)
    · exact iff_of_false (by rintro (h | h) <;> contradiction) (by decide)


omit [Fintype E(T)] [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- The listed data are told apart by their pictures, even read backwards: `T₂` has one path
edge and `T_α` two, and on `T_α` the attachments of the four edges give `δ` (the edge at `A′`)
and `α` (the edge at `A_u`), whereas a reversed picture would put two edges at `A′`. With
`DV19.GluingDatum.CompatibleMember.HasPictureVia.eq_or_eq_reverse`, members of distinct data are
distinct branches. -/
theorem eq_of_picture_eq_or_eq_reverse (e : Fin 4 ≃ M₀.graph.ndEdges A.val) (ℓ₁ : Fin m)
    (ℓ : Fin 4 → Fin m) {D D' : Option (Fin 4 × Fin 4)}
    (hD : D ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A))
    (hD' : D' ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A))
    (h : picture e D' ℓ₁ ℓ = picture e D ℓ₁ ℓ ∨ picture e D' ℓ₁ ℓ = (picture e D ℓ₁ ℓ).reverse) :
    D' = D := by
  -- Compare the lengths and the positions of the four edges (reversed: `length - position`).
  have key : ∀ P P' : LocalPicture M₀ A m, (P' = P ∨ P' = P.reverse) →
      P'.length = P.length ∧ ((fun j ↦ (P'.attach (e j) : ℕ)) = (fun j ↦ (P.attach (e j) : ℕ)) ∨
        (fun j ↦ (P'.attach (e j) : ℕ)) = fun j ↦ P.length - (P.attach (e j) : ℕ)) := by
    rintro P P' (rfl | rfl)
    · exact ⟨rfl, .inl rfl⟩
    · refine ⟨rfl, .inr (funext fun j ↦ ?_)⟩
      simp only [LocalPicture.reverse, Fin.val_rev]
      omega
  obtain ⟨hl, hv⟩ := key _ _ h
  -- A listed datum is `T₂`, or `T_α` with `α ∈ {1, 2}` and `δ ∈ {0, 3}`.
  have hmem : ∀ {D}, D ∈ listed (fun i ↦ M₀.edgeIndex (e i).val) (M₀.vertexIndex A) →
      D = none ∨ ∃ α δ, D = some (α, δ) ∧ (α = 1 ∨ α = 2) ∧ (δ = 0 ∨ δ = 3) := by
    intro D hD
    simp only [listed, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | ⟨⟨α, δ⟩, ⟨⟨hα, hδ⟩, -⟩, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨α, δ, rfl, hα, hδ⟩
  rcases hmem hD with rfl | ⟨α, δ, rfl, hα, hδ⟩ <;>
    rcases hmem hD' with rfl | ⟨α', δ', rfl, hα', hδ'⟩
  · rfl
  · exfalso
    simp only [picture] at hl
    omega
  · exfalso
    simp only [picture] at hl
    omega
  · simp only [picture, Equiv.symm_apply_apply] at hv
    revert hv
    rcases hα with rfl | rfl <;> rcases hδ with rfl | rfl <;> rcases hα' with rfl | rfl <;>
      rcases hδ' with rfl | rfl <;> decide
end Statements

/-- Var26, §5.3, Subcase {v3-nd4-1} (L1519–1528). With (⊞), `k₃ ≤ k₄` and `k₄ + k₂ ≤ |A|`
(the paper also assumes `k₂ ≤ k₅`, which is not needed), the members are `T₂` (Type III),
`(4, 2)` (Type II) and `(3, 2)` (Type I): the condition `k_α + k_γ ≥ |A| + 1` holds for `(4, 2)`
by L1489 and for `(3, 2)` by (⊞), and fails for `(3, 5)` (L1522) and `(4, 5)`. -/
theorem listed_eq_of_add_le (k : Fin 4 → ℕ) (a : ℕ) (hsum : k 0 + k 1 + k 2 + k 3 = 2 * a + 1)
    (h₁₂ : k 1 ≤ k 2) (hle : k 2 + k 0 ≤ a) :
    listed k a = {none, some (2, 0), some (1, 0)} := by
  ext (_ | ⟨α, δ⟩)
  · simp [listed]
  · simp only [listed, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_singleton, Option.some.injEq, Prod.mk.injEq, false_or,
      exists_eq_right]
    fin_cases α <;> fin_cases δ <;> simp [Fin.rev] <;> omega

/-- Var26, §5.3, Subcase {v3-nd4-2} (L1519–1526, L1580). With (⊞), `k₂ ≤ k₅` and
`k₄ + k₂ ≥ |A| + 1` (the paper also assumes `k₃ ≤ k₄`, which is not needed), the members are
`T₂` (Type III), `(4, 2)` (Type II) and `(4, 5)` (Type I); `T₄` carries two of them. -/
theorem listed_eq_of_lt_add (k : Fin 4 → ℕ) (a : ℕ) (hsum : k 0 + k 1 + k 2 + k 3 = 2 * a + 1)
    (h₀₃ : k 0 ≤ k 3) (hlt : a + 1 ≤ k 2 + k 0) :
    listed k a = {none, some (2, 0), some (2, 3)} := by
  ext (_ | ⟨α, δ⟩)
  · simp [listed]
  · simp only [listed, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_singleton, Option.some.injEq, Prod.mk.injEq, false_or,
      exists_eq_right]
    fin_cases α <;> fin_cases δ <;> simp [Fin.rev] <;> omega

/-- Var26, §5.3 (L1526, L1632), N row: with (⊞), `k₂ ≤ k₅` and `k₃ ≤ k₄`, each Type has exactly one
listed datum. A Type is a split `{S, Sᶜ}` of the four edges with `e 0` and `e (s + 1)` together,
and the datum `D` has the split `{atU D, (atU D)ᶜ}`. -/
theorem card_filter_listed (k : Fin 4 → ℕ) (a : ℕ) (hsum : k 0 + k 1 + k 2 + k 3 = 2 * a + 1)
    (h₀₃ : k 0 ≤ k 3) (h₁₂ : k 1 ≤ k 2) (s : Fin 3) :
    ((listed k a).filter fun D ↦ atU D = {0, s.succ} ∨ (atU D)ᶜ = {0, s.succ}).card = 1 := by
  rcases le_or_gt (k 2 + k 0) a with hle | hlt
  · rw [listed_eq_of_add_le k a hsum h₁₂ hle]
    revert s
    decide
  · rw [listed_eq_of_lt_add k a hsum h₀₃ hlt]
    revert s
    decide

end V3

end GluingDatum

end DV19
