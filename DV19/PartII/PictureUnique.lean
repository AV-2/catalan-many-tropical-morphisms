/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.LocalPicture
public import DV19.Constructions.W2Members

/-!
# A member's picture is unique up to reversal

DV19, §6.5–§6.7, and Var26, §5. A picture of the member `N` at `A₀` through `f`
(`DV19.GluingDatum.CompatibleMember.HasPictureVia`) lists the non-dangling vertices of `G^(q)`
contracting to `f(A₀)` and the non-dangling edges above the contracted edge between them as a path
`B₀ –e₀– B₁ – ⋯ – B_n`. A path can be listed in two directions only, and the sizes, the labels and
the attachments are then read off `G^(q)`. So two pictures of one member through one `f` agree, or
one is the other read backwards (`DV19.GluingDatum.LocalPicture.reverse`). The case analysis of
Var26 §5 normalises the direction, so its listed data are pictures of distinct branches.

## Main definitions

* `DV19.GluingDatum.LocalPicture.reverse`: the picture read from `B_n` to `B₀`.

## Main statements

* `DV19.GluingDatum.CompatibleMember.HasPictureVia.eq_or_eq_reverse`.
* `DV19.eq_id_or_eq_rev_of_step`: a permutation of `{0, …, n}` that moves along the path
  `0 – 1 – ⋯ – n` (consecutive numbers go to consecutive numbers) is the identity or `i ↦ n - i`.
-/

@[expose] public section

open Graph

namespace DV19

/-! ### Walks along `0 – 1 – ⋯ – n` without repeats -/

/-- A sequence `g 0, …, g n` of numbers at most `n`, without repeats, with steps `±1`, whose first
step goes up, is the identity on `{0, …, n}`: a step down after a step up repeats a number. -/
theorem eq_self_of_injOn_of_step {n : ℕ} {g : ℕ → ℕ} (hinj : Set.InjOn g (Set.Iic n))
    (hle : ∀ i ≤ n, g i ≤ n) (hstep : ∀ i < n, g (i + 1) = g i + 1 ∨ g i = g (i + 1) + 1)
    (h1 : 0 < n → g 1 = g 0 + 1) : ∀ i ≤ n, g i = i := by
  have key : ∀ i, i + 1 ≤ n → g i = g 0 + i ∧ g (i + 1) = g 0 + i + 1 := by
    intro i
    induction i with
    | zero => exact fun h ↦ ⟨rfl, h1 (by omega)⟩
    | succ k ih =>
      intro h
      obtain ⟨-, h₂⟩ := ih (by omega)
      refine ⟨h₂, ?_⟩
      rcases hstep (k + 1) (by omega) with h3 | h3
      · omega
      · obtain ⟨h₁, -⟩ := ih (by omega)
        have h4 : g (k + 1 + 1) = g k := by omega
        have := hinj (show k + 1 + 1 ∈ Set.Iic n from by simp; omega)
          (show k ∈ Set.Iic n from by simp; omega) h4
        omega
  intro i hi
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := hle 0 le_rfl
    have : i = 0 := by omega
    subst this
    omega
  · have hn' := (key (n - 1) (by omega)).2
    rw [show n - 1 + 1 = n by omega] at hn'
    have := hle n le_rfl
    rcases Nat.lt_or_ge i n with hi' | hi'
    · have := (key i (by omega)).1
      omega
    · have : i = n := by omega
      subst this
      omega

/-- A sequence `g 0, …, g n` of numbers at most `n`, without repeats, with steps `±1`, is
`i ↦ i` or `i ↦ n - i` on `{0, …, n}`. -/
theorem eq_self_or_eq_sub_of_injOn_of_step {n : ℕ} {g : ℕ → ℕ} (hinj : Set.InjOn g (Set.Iic n))
    (hle : ∀ i ≤ n, g i ≤ n) (hstep : ∀ i < n, g (i + 1) = g i + 1 ∨ g i = g (i + 1) + 1) :
    (∀ i ≤ n, g i = i) ∨ ∀ i ≤ n, g i = n - i := by
  by_cases h : 0 < n → g 1 = g 0 + 1
  · exact .inl (eq_self_of_injOn_of_step hinj hle hstep h)
  · right
    obtain ⟨hn, h1⟩ := not_imp.mp h
    have h0 : g 0 = g 1 + 1 := (hstep 0 hn).resolve_left h1
    have hinj' : Set.InjOn (fun i ↦ n - g i) (Set.Iic n) := by
      intro i hi j hj hij
      have := hle i hi
      have := hle j hj
      exact hinj hi hj (by simp only at hij; omega)
    have hstep' : ∀ i < n, n - g (i + 1) = n - g i + 1 ∨ n - g i = n - g (i + 1) + 1 := by
      intro i hi
      have := hle i hi.le
      have := hle (i + 1) hi
      rcases hstep i hi with h' | h' <;> omega
    have h1' : 0 < n → n - g 1 = n - g 0 + 1 := fun _ ↦ by
      have := hle 0 (by omega)
      omega
    intro i hi
    have := eq_self_of_injOn_of_step hinj' (fun i _ ↦ Nat.sub_le n (g i)) hstep' h1' i hi
    have := hle i hi
    omega

/-- A bijection `σ` of `Fin (n + 1)` that sends consecutive numbers to consecutive numbers is the
identity or `Fin.rev`: it reads the path `0 – 1 – ⋯ – n` in one of its two directions. -/
theorem eq_id_or_eq_rev_of_step {n : ℕ} {σ : Fin (n + 1) → Fin (n + 1)}
    (hσ : Function.Injective σ)
    (hstep : ∀ i : Fin n, (σ i.succ).val = (σ i.castSucc).val + 1 ∨
      (σ i.castSucc).val = (σ i.succ).val + 1) :
    σ = id ∨ σ = Fin.rev := by
  set g : ℕ → ℕ := fun i ↦ if h : i < n + 1 then (σ ⟨i, h⟩).val else 0 with hg_def
  have hg : ∀ i (h : i < n + 1), g i = (σ ⟨i, h⟩).val := fun i h ↦ by
    simp only [hg_def, h, ↓reduceDIte]
  have hinj : Set.InjOn g (Set.Iic n) := by
    intro i hi j hj hij
    simp only [Set.mem_Iic] at hi hj
    rw [hg i (by omega), hg j (by omega)] at hij
    exact Fin.ext_iff.mp (hσ (Fin.ext hij))
  have hle : ∀ i ≤ n, g i ≤ n := fun i hi ↦ by
    rw [hg i (by omega)]
    exact Nat.lt_succ_iff.mp (σ _).isLt
  have hst : ∀ i < n, g (i + 1) = g i + 1 ∨ g i = g (i + 1) + 1 := fun i hi ↦ by
    rw [hg i (by omega), hg (i + 1) (by omega)]
    exact hstep ⟨i, hi⟩
  rcases eq_self_or_eq_sub_of_injOn_of_step hinj hle hst with h | h
  · left
    funext i
    have := h i.val (by omega)
    rw [hg _ i.isLt] at this
    exact Fin.ext this
  · right
    funext i
    have := h i.val (by omega)
    rw [hg _ i.isLt] at this
    apply Fin.ext
    rw [Fin.val_rev]
    simp only [Fin.eta] at this
    omega

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {m : ℕ}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A₀ : V(M₀.graph)}

namespace LocalPicture

/-- The picture read backwards, from `B_n` to `B₀`: vertex `i` becomes vertex `n - i` and edge
`i` (between `B_i` and `B_{i+1}`) becomes edge `n - 1 - i`. -/
def reverse (P : LocalPicture M₀ A₀ m) : LocalPicture M₀ A₀ m where
  length := P.length
  vertexSize i := P.vertexSize i.rev
  edgeSize i := P.edgeSize i.rev
  edgeLabel i := P.edgeLabel i.rev
  attach x := (P.attach x).rev

/-- Reading backwards twice gives the picture back. -/
@[simp]
theorem reverse_reverse (P : LocalPicture M₀ A₀ m) : P.reverse.reverse = P := by
  cases P
  simp [reverse]

/-- The picture of one edge `A₋ –e₁– A₊` read backwards: the two vertices are exchanged. -/
example (a b k : ℕ) (ℓ : Fin m) (att : M₀.graph.ndEdges A₀.val → Fin 2) :
    (⟨1, ![a, b], ![k], ![ℓ], att⟩ : LocalPicture M₀ A₀ m).reverse.vertexSize 0 = b :=
  rfl

/-- Degenerate: a picture with no edges (one vertex) is its own reverse. -/
example (a : ℕ) (att : M₀.graph.ndEdges A₀.val → Fin 1) :
    (⟨0, ![a], Fin.elim0, Fin.elim0, att⟩ : LocalPicture M₀ A₀ m).reverse =
      ⟨0, ![a], Fin.elim0, Fin.elim0, att⟩ := by
  simp only [reverse, LocalPicture.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ i.elim0, funext fun i ↦ i.elim0,
    funext fun x ↦ Subsingleton.elim (α := Fin 1) _ _⟩
  rw [Subsingleton.elim (α := Fin 1) i.rev i]

end LocalPicture

variable [T.Loopless] [(T.contract {t.val}).Loopless] {M : GluingDatum T d}
  {L : M.Labelling m m}

omit [T.Loopless] [(T.contract {t.val}).Loopless] in
/-- DV19, §6.5–§6.7; Var26, §5. Two pictures of one member through one isomorphism of limits are
equal or reverses of each other: both list the same path of non-dangling vertices and edges above
the contracted edge, which has only these two directions, and its sizes, labels and attachments
are read off `G^(q)`. -/
theorem CompatibleMember.HasPictureVia.eq_or_eq_reverse {N : CompatibleMember L M₀}
    {f : M₀.Iso N.limit} {P P' : LocalPicture M₀ A₀ m} (hP : N.HasPictureVia f A₀ P)
    (hP' : N.HasPictureVia f A₀ P') : P' = P ∨ P' = P.reverse := by
  classical
  rcases P with ⟨n, vs, es, el, att⟩
  rcases P' with ⟨n', vs', es', el', att'⟩
  obtain ⟨B, e, hBi, hei, hBr, her, hl, hvs, hes, hlab, hatt⟩ := hP
  obtain ⟨B', e', hBi', hei', hBr', her', hl', hvs', hes', hlab', hatt'⟩ := hP'
  change Fin (n + 1) → V(N.datum.graph) at B
  change Fin n → E(N.datum.graph) at e
  change Fin (n' + 1) → V(N.datum.graph) at B'
  change Fin n' → E(N.datum.graph) at e'
  dsimp only at hBr her hl hvs hes hlab hatt hBr' her' hl' hvs' hes' hlab' hatt'
  -- Both pictures list the same edges, so they have the same length.
  have hre : Set.range e' = Set.range e := Set.ext fun x ↦ (her' x).trans (her x).symm
  have hlen : n = n' := by
    have h1 := Set.ncard_range_of_injective hei
    have h2 := Set.ncard_range_of_injective hei'
    rw [hre] at h2
    simpa using h1.symm.trans h2
  subst hlen
  -- The second listing read through the first: `B ∘ σ = B'` and `e ∘ τ = e'`.
  choose σ hσ using fun i ↦ (hBr (B' i)).mpr ((hBr' (B' i)).mp ⟨i, rfl⟩)
  choose τ hτ using fun i ↦ (her (e' i)).mpr ((her' (e' i)).mp ⟨i, rfl⟩)
  have hσi : Function.Injective σ := fun i i' h ↦ hBi' (by rw [← hσ i, ← hσ i', h])
  -- `σ` sends the ends of edge `i` to the ends of edge `τ i`.
  have hend : ∀ i, (σ i.castSucc = (τ i).castSucc ∧ σ i.succ = (τ i).succ) ∨
      (σ i.castSucc = (τ i).succ ∧ σ i.succ = (τ i).castSucc) := by
    intro i
    have h1 := hl' i
    rw [← hτ i, ← hσ i.castSucc, ← hσ i.succ] at h1
    rcases h1.eq_and_eq_or_eq_and_eq (hl (τ i)) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact .inl ⟨hBi (Subtype.ext h2), hBi (Subtype.ext h3)⟩
    · exact .inr ⟨hBi (Subtype.ext h2), hBi (Subtype.ext h3)⟩
  have hstep : ∀ i : Fin n, (σ i.succ).val = (σ i.castSucc).val + 1 ∨
      (σ i.castSucc).val = (σ i.succ).val + 1 := by
    intro i
    rcases hend i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [h1, h2]
      simp
    · right
      rw [h1, h2]
      simp
  -- The lifted edge `f(x)` meets one vertex contracting to `f(A₀)`, so both pictures attach `x`
  -- there.
  have hA : ∀ x : M₀.graph.ndEdges A₀.val, B' (att' x) = B (att x) := by
    intro x
    have h1 : N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv x.val).val)
        (B (att x)).val := by
      obtain ⟨⟨⟨s', c⟩, hsc⟩, hx⟩ := x
      obtain ⟨j, rfl⟩ := Quotient.exists_rep c
      exact hatt _ (f.tree.edgeEquiv s') (f.edgePerm s' j) rfl
    have h2 : N.datum.graph.Inc (N.isLimit.edgeOver (f.toGraphIso.edgeEquiv x.val).val)
        (B' (att' x)).val := by
      obtain ⟨⟨⟨s', c⟩, hsc⟩, hx⟩ := x
      obtain ⟨j, rfl⟩ := Quotient.exists_rep c
      exact hatt' _ (f.tree.edgeEquiv s') (f.edgePerm s' j) rfl
    exact N.eq_of_inc_edgeOver _ ((hBr' _).mp ⟨_, rfl⟩).1 ((hBr _).mp ⟨_, rfl⟩).1 h2 h1
  -- An edge of `G^(q)` lies in one edge of `H`, so equal edges have equal labels.
  have hlabel : ∀ i k, e' i = e k → el' i = el k := by
    intro i k hik
    obtain ⟨h, hm, hh⟩ := hlab k
    obtain ⟨h', hm', hh'⟩ := hlab' i
    rw [hik] at hm'
    have : h' = h := Subtype.ext ((val_eq_chain_of_mem hm').trans (val_eq_chain_of_mem hm).symm)
    rw [← hh', ← hh, this]
  rcases eq_id_or_eq_rev_of_step hσi hstep with hid | hrev
  · -- The two listings agree.
    left
    have hBB : ∀ i, B' i = B i := fun i ↦ by rw [← hσ i, hid, id]
    have hτi : ∀ i, τ i = i := by
      intro i
      rcases hend i with ⟨h1, -⟩ | ⟨h1, h2⟩
      · rw [hid] at h1
        exact (Fin.castSucc_inj.mp h1).symm
      · rw [hid] at h1 h2
        have h1 := congrArg Fin.val h1
        have h2 := congrArg Fin.val h2
        simp at h1 h2
        omega
    have hee : ∀ i, e' i = e i := fun i ↦ by rw [← hτ i, hτi]
    simp only [LocalPicture.mk.injEq, heq_eq_eq, true_and]
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ hlabel i i (hee i),
      funext fun x ↦ hBi ?_⟩
    · rw [← hvs' i, ← hvs i, hBB]
    · rw [← hes' i, ← hes i, hee]
    · rw [← hA x, hBB]
  · -- The second listing is the first read backwards.
    right
    have hBB : ∀ i, B' i = B i.rev := fun i ↦ by rw [← hσ i, hrev]
    have hτi : ∀ i, τ i = i.rev := by
      intro i
      rcases hend i with ⟨h1, h2⟩ | ⟨-, h2⟩
      · rw [hrev] at h1 h2
        have h1 := congrArg Fin.val h1
        have h2 := congrArg Fin.val h2
        simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ] at h1 h2
        omega
      · rw [hrev] at h2
        have h2 := congrArg Fin.val h2
        simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ] at h2
        apply Fin.ext
        rw [Fin.val_rev]
        omega
    have hee : ∀ i, e' i = e i.rev := fun i ↦ by rw [← hτ i, hτi]
    simp only [LocalPicture.reverse, LocalPicture.mk.injEq, heq_eq_eq, true_and]
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ hlabel i i.rev (hee i),
      funext fun x ↦ ?_⟩
    · rw [← hvs' i, ← hvs i.rev, hBB]
    · rw [← hes' i, ← hes i.rev, hee]
    · have := hBi ((hBB (att' x)).symm.trans (hA x))
      rw [← this, Fin.rev_rev]

end GluingDatum

end DV19
