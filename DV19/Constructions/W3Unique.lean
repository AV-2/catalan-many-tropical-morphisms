/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.RegrowIso

/-!
# Case {w3}: members with the same shape at `A₀` are isomorphic

DV19, §6.7, Case {w3}, uniqueness of members. Two gluing datums on `T₀.regrow w S`, where `S`
holds one edge `a` at `w`, that agree off `w` with `M₁ ≅ M₂` (over the identity of `T₀`), carry
the slot relations off a class `A₁` of `∼w` (`∼u = ∼a`, `∼v = ∼w`, `∼t = ∼u ⊓ ∼v`), and are
related on `A₁` by a permutation `π` compatible with the edges at `w` up to moves `τ_e` beyond
them, are isomorphic. The isomorphism is `π` on `A₁` and `ψ_a` off it, on all three new cells.

## Main statements

* `DV19.GluingDatum.W3.iff_of_split`: a relation carried class by class.
* `DV19.GluingDatum.W3.exists_iso`: the comparison, following `ψ` on the non-dangling edges of
  `T` when the moves `τ` move only dangling sheets.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace W3

variable {α β : Type*} {T : Graph α β} {d : ℕ}

/-- A permutation `ρ` that keeps a predicate `P₁ ↦ P₂` constant on the classes of `r₁`, `r₂`
carries `R₁ ≤ r₁` to `R₂ ≤ r₂` once it does so inside `P₁` and outside `P₁`. -/
theorem iff_of_split {R₁ R₂ r₁ r₂ : Setoid (Fin d)} (ρ : Equiv.Perm (Fin d))
    {P₁ P₂ : Fin d → Prop} (hρ : ∀ j, P₁ j ↔ P₂ (ρ j)) (h₁ : R₁ ≤ r₁) (h₂ : R₂ ≤ r₂)
    (hP₁ : ∀ j k, r₁ j k → (P₁ j ↔ P₁ k)) (hP₂ : ∀ j k, r₂ j k → (P₂ j ↔ P₂ k))
    (hin : ∀ j k, P₁ j → P₁ k → (R₁ j k ↔ R₂ (ρ j) (ρ k)))
    (hout : ∀ j k, ¬ P₁ j → ¬ P₁ k → (R₁ j k ↔ R₂ (ρ j) (ρ k))) (j k : Fin d) :
    R₁ j k ↔ R₂ (ρ j) (ρ k) := by
  by_cases hj : P₁ j <;> by_cases hk : P₁ k
  · exact hin j k hj hk
  · exact ⟨fun h ↦ absurd ((hP₁ j k (h₁ h)).mp hj) hk,
      fun h ↦ absurd ((hρ k).mpr ((hP₂ _ _ (h₂ h)).mp ((hρ j).mp hj))) hk⟩
  · exact ⟨fun h ↦ absurd ((hP₁ j k (h₁ h)).mpr hk) hj,
      fun h ↦ absurd ((hρ j).mpr ((hP₂ _ _ (h₂ h)).mpr ((hρ k).mp hk))) hj⟩
  · exact hout j k hj hk

variable [T.Loopless] {w : α} (hw : w ∈ V(T)) {S : Set β}

/-- DV19, §6.7, Case {w3} (uniqueness of members): two datums `D₁`, `D₂` on `T.regrow w S`, with
`a` the one edge of `S` at `w`, that agree off `w` with `M₁ ≅ M₂` (over the identity of `T`) and
carry the slot relations off the class `A₁ = [w, i₁]` and its image `A₂` (`∼u = ∼a`, `∼v = ∼w`,
`∼t = ∼u ⊓ ∼v`, all below `∼w`), are isomorphic, given a permutation `π` from `A₁` onto `A₂`
that carries their relations over `u` and `v` on `A₁`, and moves `τ_e` beyond the edges `e` at `w`,
fixing the sheets off `A₂`, with `π(j) ∼ τ_e(ψ_e(j))` over `u` for `e = a` and over `v` for the
other edges. -/
theorem exists_iso (hT : T.IsForest) {M₁ M₂ : GluingDatum T d} (ψ : M₁.Iso M₂)
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e)
    {D₁ D₂ : GluingDatum (T.regrow w S) d}
    (hD₁v : ∀ z : V(T), z.val ≠ w →
      D₁.vertexRel ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ = M₁.vertexRel z)
    (hD₂v : ∀ z : V(T), z.val ≠ w →
      D₂.vertexRel ⟨some z.val, some_mem_vertexSet_regrow.mpr z.prop⟩ = M₂.vertexRel z)
    (hD₁e : ∀ s : E(T),
      D₁.edgeRel ⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩ = M₁.edgeRel s)
    (hD₂e : ∀ s : E(T),
      D₂.edgeRel ⟨some s.val, (some_mem_edgeSet_regrow hw).mpr s.prop⟩ = M₂.edgeRel s)
    (a : E(T)) (ha : T.Inc a.val w) (hS : ∀ e : E(T), T.Inc e.val w → (e.val ∈ S ↔ e = a))
    (i₁ : Fin d)
    (hD₁uw : D₁.vertexRel (regrowU hw) ≤ M₁.vertexRel ⟨w, hw⟩)
    (hD₂uw : D₂.vertexRel (regrowU hw) ≤ M₂.vertexRel ⟨w, hw⟩)
    (hD₁vw : D₁.vertexRel regrowV ≤ M₁.vertexRel ⟨w, hw⟩)
    (hD₂vw : D₂.vertexRel regrowV ≤ M₂.vertexRel ⟨w, hw⟩)
    (hD₁u : ∀ j k, ¬ M₁.vertexRel ⟨w, hw⟩ i₁ j →
      (D₁.vertexRel (regrowU hw) j k ↔ M₁.edgeRel a j k))
    (hD₂u : ∀ j k, ¬ M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) j →
      (D₂.vertexRel (regrowU hw) j k ↔ M₂.edgeRel a j k))
    (hD₁n : ∀ j k, ¬ M₁.vertexRel ⟨w, hw⟩ i₁ j →
      (D₁.vertexRel regrowV j k ↔ M₁.vertexRel ⟨w, hw⟩ j k))
    (hD₂n : ∀ j k, ¬ M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) j →
      (D₂.vertexRel regrowV j k ↔ M₂.vertexRel ⟨w, hw⟩ j k))
    (hD₁t : D₁.edgeRel (regrowT hw) = D₁.vertexRel (regrowU hw) ⊓ D₁.vertexRel regrowV)
    (hD₂t : D₂.edgeRel (regrowT hw) = D₂.vertexRel (regrowU hw) ⊓ D₂.vertexRel regrowV)
    (π : Equiv.Perm (Fin d))
    (hπA : ∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j →
      M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) (π j))
    (hπu : ∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k →
      (D₁.vertexRel (regrowU hw) j k ↔ D₂.vertexRel (regrowU hw) (π j) (π k)))
    (hπv : ∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k →
      (D₁.vertexRel regrowV j k ↔ D₂.vertexRel regrowV (π j) (π k)))
    (τ : E(T) → Equiv.Perm (Fin d))
    (hτv : ∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ z : V(T), Beyond T e.val y z.val →
      (M₂.vertexRel z).comap (τ e) = M₂.vertexRel z)
    (hτe : ∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ (s : E(T)) (z : V(T)),
      T.Inc s.val z.val → Beyond T e.val y z.val → (M₂.edgeRel s).comap (τ e) = M₂.edgeRel s)
    (hτ₀ : ∀ e j, ¬ M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) j → τ e j = j)
    (hmoved : ∀ (e : E(T)) k, τ e k ≠ k →
      M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
        ¬ M₂.graph.IsDanglingVertex ⟨⟨w, hw⟩, Quotient.mk _ k⟩)
    (hSu : ∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j →
      D₂.vertexRel (regrowU hw) (π j) (τ a (ψ.edgePerm a j)))
    (hSv : ∀ e : E(T), T.Inc e.val w → e ≠ a → ∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j →
      D₂.vertexRel regrowV (π j) (τ e (ψ.edgePerm e j))) :
    ∃ φ : D₁.Iso D₂, (∀ e, φ.tree.edgeEquiv e = e) ∧
      ∀ (s : E(T)) (hs : some s.val ∈ E(T.regrow w S)) (k : Fin d),
        ¬ M₂.graph.IsDanglingEdge ⟨s, Quotient.mk _ (ψ.edgePerm s k)⟩ →
          φ.edgePerm ⟨some s.val, hs⟩ k = ψ.edgePerm s k := by
  classical
  set W : V(T) := ⟨w, hw⟩
  set πw := ψ.vertexPerm W
  set P₁ : Fin d → Prop := fun j ↦ M₁.vertexRel W i₁ j
  set P₂ : Fin d → Prop := fun j ↦ M₂.vertexRel W (πw i₁) j
  have hψw : ∀ i j, M₁.vertexRel W i j ↔ M₂.vertexRel W (πw i) (πw j) := fun i j ↦ by
    have := ψ.vertexRel_iff W i j
    rwa [hψv] at this
  have hψE : ∀ (e : E(T)) i j, M₁.edgeRel e i j ↔ M₂.edgeRel e (ψ.edgePerm e i) (ψ.edgePerm e j) :=
    fun e i j ↦ by
      have := ψ.edgeRel_iff e i j
      rwa [hψe] at this
  have hinc : ∀ (e : E(T)), T.Inc e.val w → ∀ j, M₂.vertexRel W (πw j) (ψ.edgePerm e j) :=
    fun e he j ↦ ψ.vertexRel_vertexPerm_edgePerm hψv hψe W e he j
  have hP₁ : ∀ j k, M₁.vertexRel W j k → (P₁ j ↔ P₁ k) := fun j k hjk ↦
    ⟨fun h ↦ (M₁.vertexRel W).iseqv.trans h hjk,
      fun h ↦ (M₁.vertexRel W).iseqv.trans h ((M₁.vertexRel W).iseqv.symm hjk)⟩
  have hP₂ : ∀ j k, M₂.vertexRel W j k → (P₂ j ↔ P₂ k) := fun j k hjk ↦
    ⟨fun h ↦ (M₂.vertexRel W).iseqv.trans h hjk,
      fun h ↦ (M₂.vertexRel W).iseqv.trans h ((M₂.vertexRel W).iseqv.symm hjk)⟩
  -- the sheets off `A₁` go off `A₂` along every `ψ_e`
  have hoff : ∀ (e : E(T)), T.Inc e.val w → ∀ j, ¬ P₁ j → ¬ P₂ (ψ.edgePerm e j) := fun e he j hj h ↦
    hj ((hψw i₁ j).mpr ((hP₂ _ _ (hinc e he j)).mpr h))
  -- the permutation: `π` on `A₁`, `ψ_a` off it
  let σ : Fin d → Equiv.Perm (Fin d) := fun j ↦ if P₁ j then π else ψ.edgePerm a
  have hσ : ∀ j k, M₂.vertexRel W (πw j) (πw k) → σ j = σ k := fun j k h ↦ by
    have hjk := (hψw j k).mpr h
    simp only [σ, show P₁ j ↔ P₁ k from hP₁ j k hjk]
  have hcl : ∀ j, M₂.vertexRel W (πw j) (σ j j) := fun j ↦ by
    by_cases hj : P₁ j
    · simp only [σ, hj, ↓reduceIte]
      exact (M₂.vertexRel W).iseqv.trans ((M₂.vertexRel W).iseqv.symm ((hψw i₁ j).mp hj))
        (hπA j hj)
    · simp only [σ, hj, ↓reduceIte]
      exact hinc a ha j
  set ρ := gluePerm (M₂.vertexRel W) πw σ hσ hcl
  have hρin : ∀ j, P₁ j → ρ j = π j := fun j hj ↦ by
    rw [gluePerm_apply]; simp only [σ, hj, ↓reduceIte]
  have hρout : ∀ j, ¬ P₁ j → ρ j = ψ.edgePerm a j := fun j hj ↦ by
    rw [gluePerm_apply]; simp only [σ, hj, ↓reduceIte]
  have hρP : ∀ j, P₁ j ↔ P₂ (ρ j) := fun j ↦ by
    by_cases hj : P₁ j
    · exact ⟨fun _ ↦ by rw [hρin j hj]; exact hπA j hj, fun _ ↦ hj⟩
    · exact ⟨fun h ↦ absurd h hj, fun h ↦ absurd (by rw [hρout j hj] at h; exact h)
        (hoff a ha j hj)⟩
  -- off `A₁` both sides are the slot relations, carried by `ψ`
  have hρu : ∀ i j, D₁.vertexRel (regrowU hw) i j ↔ D₂.vertexRel (regrowU hw) (ρ i) (ρ j) :=
    iff_of_split ρ hρP hD₁uw hD₂uw hP₁ hP₂ (fun j k hj hk ↦ by
      rw [hρin j hj, hρin k hk]; exact hπu j k hj hk) fun j k hj hk ↦ by
      rw [hD₁u j k hj, hρout j hj, hρout k hk, hD₂u _ _ (hoff a ha j hj)]
      exact hψE a j k
  have hρv : ∀ i j, D₁.vertexRel regrowV i j ↔ D₂.vertexRel regrowV (ρ i) (ρ j) :=
    iff_of_split ρ hρP hD₁vw hD₂vw hP₁ hP₂ (fun j k hj hk ↦ by
      rw [hρin j hj, hρin k hk]; exact hπv j k hj hk) fun j k hj hk ↦ by
      rw [hD₁n j k hj, hρout j hj, hρout k hk, hD₂n _ _ (hoff a ha j hj), hψw]
      exact ⟨fun h ↦ (M₂.vertexRel W).iseqv.trans ((M₂.vertexRel W).iseqv.symm (hinc a ha j))
          ((M₂.vertexRel W).iseqv.trans h (hinc a ha k)),
        fun h ↦ (M₂.vertexRel W).iseqv.trans (hinc a ha j)
          ((M₂.vertexRel W).iseqv.trans h ((M₂.vertexRel W).iseqv.symm (hinc a ha k)))⟩
  suffices hfin : ∃ φ : D₁.Iso D₂, (∀ e, φ.tree.edgeEquiv e = e) ∧
      ∀ (b : β) (hb : some b ∈ E(T.regrow w S)) (k : Fin d),
        φ.edgePerm ⟨some b, hb⟩ k =
          branchPermEdge T w τ b (ψ.edgePerm ⟨b, (some_mem_edgeSet_regrow hw).mp hb⟩ k) by
    obtain ⟨φ, hφt, hφe⟩ := hfin
    exact ⟨φ, hφt, fun s hs k hnd ↦ by
      rw [hφe]
      exact branchPermEdge_apply_of_not_isDanglingEdge hw hmoved s hnd⟩
  refine exists_iso_of_regrow hw hT ψ hψv hψe hD₁v hD₂v hD₁e hD₂e τ hτv hτe ρ ρ ρ hρu hρv
    (fun i j ↦ by rw [hD₁t, hD₂t]; exact and_congr (hρu i j) (hρv i j)) ?_ ?_
    (fun j ↦ (D₂.vertexRel _).iseqv.refl _) (fun j ↦ (D₂.vertexRel _).iseqv.refl _)
  · intro e he heS j
    obtain rfl := (hS e he).mp heS
    by_cases hj : P₁ j
    · rw [hρin j hj]; exact hSu j hj
    · rw [hρout j hj, hτ₀ e _ (hoff e he j hj)]
  · intro e he heS j
    have hea : e ≠ a := fun h ↦ heS ((hS e he).mpr h)
    by_cases hj : P₁ j
    · rw [hρin j hj]; exact hSv e he hea j hj
    · rw [hρout j hj, hτ₀ e _ (hoff e he j hj), hD₂n _ _ (hoff a ha j hj)]
      exact (M₂.vertexRel W).iseqv.trans ((M₂.vertexRel W).iseqv.symm (hinc a ha j))
        (hinc e he j)

/-- DV19, §6.7, Case {w3}, Position II.a: two shapes `∼v` whole on `A`, `∼u` with the one class
`E_a ∪ {j_i}` (`j_i ∈ A ∖ E_a`), match by `π = (ψ_a j₁ j₂) ∘ ψ_a` and the same swap beyond `a`
(both sheets lie on dangling edges above `a`, hence on single-sheet branches). -/
theorem match_IIa {M₁ M₂ : GluingDatum T d} (ψ : M₁.Iso M₂)
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e)
    (hdng₂ : M₂.toDTMorphism.DanglingNoGlue) (a : E(T)) (ha : T.Inc a.val w) (i₁ : Fin d)
    (hndA₂ : ¬ M₂.graph.IsDanglingVertex
      ⟨⟨w, hw⟩, Quotient.mk _ (ψ.vertexPerm ⟨w, hw⟩ i₁)⟩)
    {Ru₁ Rv₁ Ru₂ Rv₂ : Setoid (Fin d)}
    {pa j₁ j₂ c₂ qa : Fin d} (hc₂ : c₂ = ψ.vertexPerm ⟨w, hw⟩ i₁) (hqa : qa = ψ.edgePerm a pa)
    (hdir₂ : ∀ k, M₂.vertexRel ⟨w, hw⟩ c₂ k →
      ¬ M₂.graph.IsDanglingEdge ⟨a, Quotient.mk _ k⟩ → M₂.edgeRel a qa k)
    (hj₁ : M₁.vertexRel ⟨w, hw⟩ i₁ j₁) (hj₁a : ¬ M₁.edgeRel a pa j₁)
    (hj₂ : M₂.vertexRel ⟨w, hw⟩ c₂ j₂)
    (hj₂a : ¬ M₂.edgeRel a qa j₂)
    (hv₁ : ∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → Rv₁ j k)
    (hv₂ : ∀ j k, M₂.vertexRel ⟨w, hw⟩ c₂ j → M₂.vertexRel ⟨w, hw⟩ c₂ k → Rv₂ j k)
    (hu₁ : ∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → (Ru₁ j k ↔
      j = k ∨ ((M₁.edgeRel a pa j ∨ j = j₁) ∧ (M₁.edgeRel a pa k ∨ k = j₁))))
    (hu₂ : ∀ j k, M₂.vertexRel ⟨w, hw⟩ c₂ j → M₂.vertexRel ⟨w, hw⟩ c₂ k → (Ru₂ j k ↔
      j = k ∨ ((M₂.edgeRel a qa j ∨ j = j₂) ∧ (M₂.edgeRel a qa k ∨ k = j₂)))) :
    ∃ (π : Equiv.Perm (Fin d)) (τ : E(T) → Equiv.Perm (Fin d)),
      (∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) (π j)) ∧
      (∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → (Ru₁ j k ↔ Ru₂ (π j) (π k))) ∧
      (∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → (Rv₁ j k ↔ Rv₂ (π j) (π k))) ∧
      (∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ z : V(T), Beyond T e.val y z.val →
        (M₂.vertexRel z).comap (τ e) = M₂.vertexRel z) ∧
      (∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ (s : E(T)) (z : V(T)),
        T.Inc s.val z.val → Beyond T e.val y z.val → (M₂.edgeRel s).comap (τ e) = M₂.edgeRel s) ∧
      (∀ e j, ¬ M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) j → τ e j = j) ∧
      (∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j → Ru₂ (π j) (τ a (ψ.edgePerm a j))) ∧
      (∀ e : E(T), T.Inc e.val w → e ≠ a → ∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j →
        Rv₂ (π j) (τ e (ψ.edgePerm e j))) ∧
      (∀ e k, τ e k ≠ k → M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
        ¬ M₂.graph.IsDanglingVertex ⟨⟨w, hw⟩, Quotient.mk _ k⟩) := by
  classical
  subst hc₂ hqa
  set W : V(T) := ⟨w, hw⟩
  set πw := ψ.vertexPerm W
  have hψw : ∀ i j, M₁.vertexRel W i j ↔ M₂.vertexRel W (πw i) (πw j) := fun i j ↦ by
    have := ψ.vertexRel_iff W i j
    rwa [hψv] at this
  have hψE : ∀ (e : E(T)) i j,
      M₁.edgeRel e i j ↔ M₂.edgeRel e (ψ.edgePerm e i) (ψ.edgePerm e j) := fun e i j ↦ by
    have := ψ.edgeRel_iff e i j
    rwa [hψe] at this
  have hinc : ∀ (e : E(T)), T.Inc e.val w → ∀ j, M₂.vertexRel W (πw j) (ψ.edgePerm e j) :=
    fun e he j ↦ ψ.vertexRel_vertexPerm_edgePerm hψv hψe W e he j
  have hA : ∀ (e : E(T)), T.Inc e.val w → ∀ j,
      (M₁.vertexRel W i₁ j ↔ M₂.vertexRel W (πw i₁) (ψ.edgePerm e j)) := fun e he j ↦ by
    rw [hψw i₁ j]
    exact ⟨fun h ↦ (M₂.vertexRel W).iseqv.trans h (hinc e he j),
      fun h ↦ (M₂.vertexRel W).iseqv.trans h ((M₂.vertexRel W).iseqv.symm (hinc e he j))⟩
  -- a swap of two sheets of `A₂` keeps `A₂`, fixes the sheets off it, and moves sheets of `A₂`
  -- that are dangling at `e`
  have hswapA : ∀ p q k, M₂.vertexRel W (πw i₁) p → M₂.vertexRel W (πw i₁) q →
      (M₂.vertexRel W (πw i₁) (Equiv.swap p q k) ↔ M₂.vertexRel W (πw i₁) k) := by
    intro p q k hp hq
    rcases eq_or_ne k p with rfl | h1
    · rw [Equiv.swap_apply_left]; exact iff_of_true hq hp
    rcases eq_or_ne k q with rfl | h2
    · rw [Equiv.swap_apply_right]; exact iff_of_true hp hq
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hswapoff : ∀ p q k, M₂.vertexRel W (πw i₁) p → M₂.vertexRel W (πw i₁) q →
      ¬ M₂.vertexRel W (πw i₁) k → Equiv.swap p q k = k := fun p q k hp hq hk ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk (h ▸ hp)) (fun h ↦ hk (h ▸ hq))
  have hswapmoved : ∀ (e : E(T)) p q k, M₂.vertexRel W (πw i₁) p → M₂.vertexRel W (πw i₁) q →
      M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ p⟩ → M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ q⟩ →
      Equiv.swap p q k ≠ k → M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
        ¬ M₂.graph.IsDanglingVertex ⟨W, Quotient.mk _ k⟩ := by
    intro e p q k hp hq hdp hdq hk
    have hk' : k = p ∨ k = q := by
      by_contra h'
      push Not at h'
      exact hk (Equiv.swap_apply_of_ne_of_ne h'.1 h'.2)
    have hkA : M₂.vertexRel W (πw i₁) k := by rcases hk' with rfl | rfl; exacts [hp, hq]
    refine ⟨by rcases hk' with rfl | rfl; exacts [hdp, hdq], ?_⟩
    rwa [show (Quotient.mk (M₂.vertexRel W) k) = Quotient.mk _ (πw i₁) from
      Quotient.sound ((M₂.vertexRel W).iseqv.symm hkA)]
  set ψa := ψ.edgePerm a
  have hj₁' : M₂.vertexRel W (πw i₁) (ψa j₁) := (hA a ha j₁).mp hj₁
  have hj₁a' : ¬ M₂.edgeRel a (ψa pa) (ψa j₁) := fun h ↦ hj₁a ((hψE a pa j₁).mpr h)
  have hd₁ : M₂.graph.IsDanglingEdge ⟨a, Quotient.mk _ (ψa j₁)⟩ := by
    by_contra hnd
    exact hj₁a' (hdir₂ _ hj₁' hnd)
  have hd₂ : M₂.graph.IsDanglingEdge ⟨a, Quotient.mk _ j₂⟩ := by
    by_contra hnd
    exact hj₂a (hdir₂ _ hj₂ hnd)
  set σ := Equiv.swap (ψa j₁) j₂
  let τ : E(T) → Equiv.Perm (Fin d) := fun e ↦ if e = a then σ else 1
  have hτa : τ a = σ := by simp only [τ, ↓reduceIte]
  have hτne : ∀ e, e ≠ a → τ e = 1 := fun e he ↦ by simp only [τ, he, ↓reduceIte]
  have hmoved : ∀ e k, τ e k ≠ k → M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
      ¬ M₂.graph.IsDanglingVertex ⟨W, Quotient.mk _ k⟩ := by
    intro e k hk
    by_cases hea : e = a
    · subst hea
      rw [hτa] at hk
      exact hswapmoved _ _ _ k hj₁' hj₂ hd₁ hd₂ hk
    · rw [hτne e hea] at hk
      exact absurd rfl hk
  set π := σ * ψa
  have hπ : ∀ k, π k = σ (ψa k) := fun k ↦ rfl
  have hπA : ∀ j, M₁.vertexRel W i₁ j → M₂.vertexRel W (πw i₁) (π j) := fun j hj ↦ by
    rw [hπ, hswapA _ _ _ hj₁' hj₂]
    exact (hA a ha j).mp hj
  have hX : ∀ j, ((M₂.edgeRel a (ψa pa) (π j) ∨ π j = j₂) ↔ (M₁.edgeRel a pa j ∨ j = j₁)) := by
    intro j
    rw [hπ]
    by_cases hj : j = j₁
    · rw [hj, Equiv.swap_apply_left]
      exact iff_of_true (.inr rfl) (.inr rfl)
    by_cases hj2 : ψa j = j₂
    · rw [hj2, Equiv.swap_apply_right]
      refine iff_of_false (fun h ↦ h.elim hj₁a' fun h' ↦ hj (ψa.injective (hj2.trans h'.symm)))
        fun h ↦ h.elim (fun h' ↦ hj₂a (by rw [← hj2]; exact (hψE a pa j).mp h')) hj
    · have h1 : ψa j ≠ ψa j₁ := fun h ↦ hj (ψa.injective h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 hj2, ← hψE]
      exact or_congr_right (iff_of_false hj2 hj)
  refine ⟨π, τ, hπA, fun j k hj hk ↦ ?_, fun j k hj hk ↦
    iff_of_true (hv₁ j k hj hk) (hv₂ _ _ (hπA j hj) (hπA k hk)), fun e y hl z hz ↦ ?_,
    fun e y hl s z hs hz ↦ ?_, fun e j hj ↦ ?_, fun j hj ↦ ?_, fun e he hea j hj ↦ ?_, hmoved⟩
  · rw [hu₁ j k hj hk, hu₂ _ _ (hπA j hj) (hπA k hk), hX j, hX k]
    exact or_congr_left π.injective.eq_iff.symm
  · exact M₂.comap_vertexRel_eq_of_beyond hdng₂ (w := W) (y := ⟨y, hl.right_mem⟩) hl
      (fun k hk ↦ hmoved e k hk) hz
  · exact M₂.comap_edgeRel_eq_of_beyond hdng₂ (w := W) (y := ⟨y, hl.right_mem⟩) hl
      (fun k hk ↦ hmoved e k hk) hs hz
  · by_cases hea : e = a
    · rw [hea, hτa]
      exact hswapoff _ _ _ hj₁' hj₂ hj
    · rw [hτne e hea]
      rfl
  · rw [hτa]
    exact Ru₂.iseqv.refl _
  · rw [hτne e hea, Equiv.Perm.one_apply]
    exact hv₂ _ _ (hπA j hj) ((hA e he j).mp hj)

/-- DV19, §6.7, Case {w3}, Position II.b: two shapes `∼u` with the one class `E_a`, `∼v` with the
classes `A ∖ {j_i}`, `{j_i}` (`j_i ∈ E_a ∖ (E_b ∪ E_c)`), match by `π = (ψ_a j₁ j₂) ∘ ψ_a` and the
swaps `(ψ_e j₁ j₂)` beyond `e = b, c` (both sheets lie on dangling edges above `e`). -/
theorem match_IIb {M₁ M₂ : GluingDatum T d} (ψ : M₁.Iso M₂)
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e)
    (hdng₂ : M₂.toDTMorphism.DanglingNoGlue) (a : E(T)) (ha : T.Inc a.val w) (i₁ : Fin d)
    (hndA₂ : ¬ M₂.graph.IsDanglingVertex
      ⟨⟨w, hw⟩, Quotient.mk _ (ψ.vertexPerm ⟨w, hw⟩ i₁)⟩)
    {Ru₁ Rv₁ Ru₂ Rv₂ : Setoid (Fin d)}
    {b c : E(T)} (hb : T.Inc b.val w) (hc : T.Inc c.val w) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hedges : ∀ e : E(T), T.Inc e.val w → e = a ∨ e = b ∨ e = c)
    {pa pb pc j₁ j₂ c₂ qa qb qc : Fin d} (hc₂ : c₂ = ψ.vertexPerm ⟨w, hw⟩ i₁)
    (hqa : qa = ψ.edgePerm a pa) (hqb : qb = ψ.edgePerm b pb) (hqc : qc = ψ.edgePerm c pc)
    (hdirb₂ : ∀ k, M₂.vertexRel ⟨w, hw⟩ c₂ k →
      ¬ M₂.graph.IsDanglingEdge ⟨b, Quotient.mk _ k⟩ → M₂.edgeRel b qb k)
    (hdirc₂ : ∀ k, M₂.vertexRel ⟨w, hw⟩ c₂ k →
      ¬ M₂.graph.IsDanglingEdge ⟨c, Quotient.mk _ k⟩ → M₂.edgeRel c qc k)
    (hj₁ : M₁.vertexRel ⟨w, hw⟩ i₁ j₁) (hj₁a : M₁.edgeRel a pa j₁) (hj₁b : ¬ M₁.edgeRel b pb j₁)
    (hj₁c : ¬ M₁.edgeRel c pc j₁)
    (hj₂ : M₂.vertexRel ⟨w, hw⟩ c₂ j₂) (hj₂a : M₂.edgeRel a qa j₂) (hj₂b : ¬ M₂.edgeRel b qb j₂)
    (hj₂c : ¬ M₂.edgeRel c qc j₂)
    (hu₁ : ∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k →
      (Ru₁ j k ↔ j = k ∨ (M₁.edgeRel a pa j ∧ M₁.edgeRel a pa k)))
    (hu₂ : ∀ j k, M₂.vertexRel ⟨w, hw⟩ c₂ j → M₂.vertexRel ⟨w, hw⟩ c₂ k →
      (Ru₂ j k ↔ j = k ∨ (M₂.edgeRel a qa j ∧ M₂.edgeRel a qa k)))
    (hv₁ : ∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k →
      (Rv₁ j k ↔ j = k ∨ (j ≠ j₁ ∧ k ≠ j₁)))
    (hv₂ : ∀ j k, M₂.vertexRel ⟨w, hw⟩ c₂ j → M₂.vertexRel ⟨w, hw⟩ c₂ k →
      (Rv₂ j k ↔ j = k ∨ (j ≠ j₂ ∧ k ≠ j₂))) :
    ∃ (π : Equiv.Perm (Fin d)) (τ : E(T) → Equiv.Perm (Fin d)),
      (∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) (π j)) ∧
      (∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → (Ru₁ j k ↔ Ru₂ (π j) (π k))) ∧
      (∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → (Rv₁ j k ↔ Rv₂ (π j) (π k))) ∧
      (∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ z : V(T), Beyond T e.val y z.val →
        (M₂.vertexRel z).comap (τ e) = M₂.vertexRel z) ∧
      (∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ (s : E(T)) (z : V(T)),
        T.Inc s.val z.val → Beyond T e.val y z.val → (M₂.edgeRel s).comap (τ e) = M₂.edgeRel s) ∧
      (∀ e j, ¬ M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) j → τ e j = j) ∧
      (∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j → Ru₂ (π j) (τ a (ψ.edgePerm a j))) ∧
      (∀ e : E(T), T.Inc e.val w → e ≠ a → ∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j →
        Rv₂ (π j) (τ e (ψ.edgePerm e j))) ∧
      (∀ e k, τ e k ≠ k → M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
        ¬ M₂.graph.IsDanglingVertex ⟨⟨w, hw⟩, Quotient.mk _ k⟩) := by
  subst hc₂ hqa hqb hqc
  classical
  set W : V(T) := ⟨w, hw⟩
  set πw := ψ.vertexPerm W
  have hψw : ∀ i j, M₁.vertexRel W i j ↔ M₂.vertexRel W (πw i) (πw j) := fun i j ↦ by
    have := ψ.vertexRel_iff W i j
    rwa [hψv] at this
  have hψE : ∀ (e : E(T)) i j,
      M₁.edgeRel e i j ↔ M₂.edgeRel e (ψ.edgePerm e i) (ψ.edgePerm e j) := fun e i j ↦ by
    have := ψ.edgeRel_iff e i j
    rwa [hψe] at this
  have hinc : ∀ (e : E(T)), T.Inc e.val w → ∀ j, M₂.vertexRel W (πw j) (ψ.edgePerm e j) :=
    fun e he j ↦ ψ.vertexRel_vertexPerm_edgePerm hψv hψe W e he j
  have hA : ∀ (e : E(T)), T.Inc e.val w → ∀ j,
      (M₁.vertexRel W i₁ j ↔ M₂.vertexRel W (πw i₁) (ψ.edgePerm e j)) := fun e he j ↦ by
    rw [hψw i₁ j]
    exact ⟨fun h ↦ (M₂.vertexRel W).iseqv.trans h (hinc e he j),
      fun h ↦ (M₂.vertexRel W).iseqv.trans h ((M₂.vertexRel W).iseqv.symm (hinc e he j))⟩
  -- a swap of two sheets of `A₂` keeps `A₂`, fixes the sheets off it, and moves sheets of `A₂`
  -- that are dangling at `e`
  have hswapA : ∀ p q k, M₂.vertexRel W (πw i₁) p → M₂.vertexRel W (πw i₁) q →
      (M₂.vertexRel W (πw i₁) (Equiv.swap p q k) ↔ M₂.vertexRel W (πw i₁) k) := by
    intro p q k hp hq
    rcases eq_or_ne k p with rfl | h1
    · rw [Equiv.swap_apply_left]; exact iff_of_true hq hp
    rcases eq_or_ne k q with rfl | h2
    · rw [Equiv.swap_apply_right]; exact iff_of_true hp hq
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hswapoff : ∀ p q k, M₂.vertexRel W (πw i₁) p → M₂.vertexRel W (πw i₁) q →
      ¬ M₂.vertexRel W (πw i₁) k → Equiv.swap p q k = k := fun p q k hp hq hk ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk (h ▸ hp)) (fun h ↦ hk (h ▸ hq))
  have hswapmoved : ∀ (e : E(T)) p q k, M₂.vertexRel W (πw i₁) p → M₂.vertexRel W (πw i₁) q →
      M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ p⟩ → M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ q⟩ →
      Equiv.swap p q k ≠ k → M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
        ¬ M₂.graph.IsDanglingVertex ⟨W, Quotient.mk _ k⟩ := by
    intro e p q k hp hq hdp hdq hk
    have hk' : k = p ∨ k = q := by
      by_contra h'
      push Not at h'
      exact hk (Equiv.swap_apply_of_ne_of_ne h'.1 h'.2)
    have hkA : M₂.vertexRel W (πw i₁) k := by rcases hk' with rfl | rfl; exacts [hp, hq]
    refine ⟨by rcases hk' with rfl | rfl; exacts [hdp, hdq], ?_⟩
    rwa [show (Quotient.mk (M₂.vertexRel W) k) = Quotient.mk _ (πw i₁) from
      Quotient.sound ((M₂.vertexRel W).iseqv.symm hkA)]
  set ψa := ψ.edgePerm a
  have hj₁' : M₂.vertexRel W (πw i₁) (ψa j₁) := (hA a ha j₁).mp hj₁
  have hj₁a' : M₂.edgeRel a (ψa pa) (ψa j₁) := (hψE a pa j₁).mp hj₁a
  -- the swaps beyond `b` and `c` move sheets on dangling edges
  have hdb : ∀ k, M₂.vertexRel W (πw i₁) k → ¬ M₂.edgeRel b (ψ.edgePerm b pb) k →
      M₂.graph.IsDanglingEdge ⟨b, Quotient.mk _ k⟩ := fun k hk hkb ↦ by
    by_contra hnd
    exact hkb (hdirb₂ k hk hnd)
  have hdc : ∀ k, M₂.vertexRel W (πw i₁) k → ¬ M₂.edgeRel c (ψ.edgePerm c pc) k →
      M₂.graph.IsDanglingEdge ⟨c, Quotient.mk _ k⟩ := fun k hk hkc ↦ by
    by_contra hnd
    exact hkc (hdirc₂ k hk hnd)
  set σ := Equiv.swap (ψa j₁) j₂
  let τ : E(T) → Equiv.Perm (Fin d) := fun e ↦
    if e = b then Equiv.swap (ψ.edgePerm b j₁) j₂
    else if e = c then Equiv.swap (ψ.edgePerm c j₁) j₂ else 1
  have hτb : τ b = Equiv.swap (ψ.edgePerm b j₁) j₂ := by simp only [τ, ↓reduceIte]
  have hτc : τ c = Equiv.swap (ψ.edgePerm c j₁) j₂ := by
    simp only [τ, hbc.symm, ↓reduceIte]
  have hτa : τ a = 1 := by simp only [τ, hab, hac, ↓reduceIte]
  have hτo : ∀ e, e ≠ b → e ≠ c → τ e = 1 := fun e h1 h2 ↦ by simp only [τ, h1, h2, ↓reduceIte]
  have hmoved : ∀ e k, τ e k ≠ k → M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
      ¬ M₂.graph.IsDanglingVertex ⟨W, Quotient.mk _ k⟩ := by
    intro e k hk
    by_cases heb : e = b
    · subst heb
      rw [hτb] at hk
      have h1 := (hA e hb j₁).mp hj₁
      exact hswapmoved _ _ _ k h1 hj₂ (hdb _ h1 fun h' ↦ hj₁b ((hψE e pb j₁).mpr h'))
        (hdb _ hj₂ hj₂b) hk
    by_cases hec : e = c
    · subst hec
      rw [hτc] at hk
      have h1 := (hA e hc j₁).mp hj₁
      exact hswapmoved _ _ _ k h1 hj₂ (hdc _ h1 fun h' ↦ hj₁c ((hψE e pc j₁).mpr h'))
        (hdc _ hj₂ hj₂c) hk
    · rw [hτo e heb hec] at hk
      exact absurd rfl hk
  set π := σ * ψa
  have hπ : ∀ k, π k = σ (ψa k) := fun k ↦ rfl
  have hπA : ∀ j, M₁.vertexRel W i₁ j → M₂.vertexRel W (πw i₁) (π j) := fun j hj ↦ by
    rw [hπ, hswapA _ _ _ hj₁' hj₂]
    exact (hA a ha j).mp hj
  have hσE : ∀ m, M₂.edgeRel a (ψa pa) (σ m) ↔ M₂.edgeRel a (ψa pa) m := fun m ↦ by
    rcases eq_or_ne m (ψa j₁) with rfl | h1
    · rw [Equiv.swap_apply_left]; exact iff_of_true hj₂a hj₁a'
    rcases eq_or_ne m j₂ with rfl | h2
    · rw [Equiv.swap_apply_right]; exact iff_of_true hj₁a' hj₂a
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hEa : ∀ j, M₂.edgeRel a (ψa pa) (π j) ↔ M₁.edgeRel a pa j := fun j ↦ by
    rw [hπ, hσE, ← hψE]
  have hπj₂ : ∀ j, π j = j₂ ↔ j = j₁ := fun j ↦ by
    rw [hπ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    exact ψa.injective.eq_iff
  have hτj₂ : ∀ e : E(T), e = b ∨ e = c → ∀ j, τ e (ψ.edgePerm e j) = j₂ ↔ j = j₁ := by
    rintro e (rfl | rfl) j
    · rw [hτb, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
      exact (ψ.edgePerm e).injective.eq_iff
    · rw [hτc, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
      exact (ψ.edgePerm e).injective.eq_iff
  refine ⟨π, τ, hπA, fun j k hj hk ↦ ?_, fun j k hj hk ↦ ?_, fun e y hl z hz ↦ ?_,
    fun e y hl s z hs hz ↦ ?_, fun e j hj ↦ ?_, fun j hj ↦ ?_, fun e he hea j hj ↦ ?_, hmoved⟩
  · rw [hu₁ j k hj hk, hu₂ _ _ (hπA j hj) (hπA k hk), hEa j, hEa k]
    exact or_congr_left π.injective.eq_iff.symm
  · rw [hv₁ j k hj hk, hv₂ _ _ (hπA j hj) (hπA k hk), ne_eq, ne_eq, ne_eq, ne_eq, hπj₂, hπj₂]
    exact or_congr_left π.injective.eq_iff.symm
  · exact M₂.comap_vertexRel_eq_of_beyond hdng₂ (w := W) (y := ⟨y, hl.right_mem⟩) hl
      (fun k hk ↦ hmoved e k hk) hz
  · exact M₂.comap_edgeRel_eq_of_beyond hdng₂ (w := W) (y := ⟨y, hl.right_mem⟩) hl
      (fun k hk ↦ hmoved e k hk) hs hz
  · by_cases heb : e = b
    · rw [heb, hτb]
      exact hswapoff _ _ _ ((hA b hb j₁).mp hj₁) hj₂ hj
    by_cases hec : e = c
    · rw [hec, hτc]
      exact hswapoff _ _ _ ((hA c hc j₁).mp hj₁) hj₂ hj
    · rw [hτo e heb hec]
      rfl
  · rw [hτa, Equiv.Perm.one_apply, hu₂ _ _ (hπA j hj) ((hA a ha j).mp hj), hπ]
    by_cases hm : σ (ψa j) = ψa j
    · exact .inl hm
    · refine .inr ⟨(hσE _).mpr ?_, ?_⟩ <;>
      · have hm' : ψa j = ψa j₁ ∨ ψa j = j₂ := by
          by_contra h'
          push Not at h'
          exact hm (Equiv.swap_apply_of_ne_of_ne h'.1 h'.2)
        rcases hm' with h' | h'
        · rw [h']; exact hj₁a'
        · rw [h']; exact hj₂a
  · have hbc' : e = b ∨ e = c := (hedges e he).resolve_left hea
    have hA' : M₂.vertexRel W (πw i₁) (τ e (ψ.edgePerm e j)) := by
      rcases hbc' with rfl | rfl
      · rw [hτb, hswapA _ _ _ ((hA e hb j₁).mp hj₁) hj₂]
        exact (hA e hb j).mp hj
      · rw [hτc, hswapA _ _ _ ((hA e hc j₁).mp hj₁) hj₂]
        exact (hA e hc j).mp hj
    rw [hv₂ _ _ (hπA j hj) hA']
    by_cases hj1 : j = j₁
    · exact .inl (((hπj₂ j).mpr hj1).trans ((hτj₂ e hbc' j).mpr hj1).symm)
    · exact .inr ⟨fun h' ↦ hj1 ((hπj₂ j).mp h'), fun h' ↦ hj1 ((hτj₂ e hbc' j).mp h')⟩

omit [T.Loopless] in
/-- DV19, §6.7, Case {w3}, Position I: two shapes `∼u` whole on `A`, `∼v` with the classes `E_b`,
`E_c` (a partition of `A`), match by `ψ_b` on `E_b` and `ψ_c` on the rest, with no moves. -/
theorem match_I {M₁ M₂ : GluingDatum T d} (ψ : M₁.Iso M₂)
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e)
    (a : E(T)) (ha : T.Inc a.val w) (i₁ : Fin d)
    {Ru₁ Rv₁ Ru₂ Rv₂ : Setoid (Fin d)}
    {b c : E(T)} (hb : T.Inc b.val w) (hc : T.Inc c.val w) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hedges : ∀ e : E(T), T.Inc e.val w → e = a ∨ e = b ∨ e = c)
    {pb pc c₂ qb qc : Fin d} (hc₂ : c₂ = ψ.vertexPerm ⟨w, hw⟩ i₁)
    (hqb : qb = ψ.edgePerm b pb) (hqc : qc = ψ.edgePerm c pc) (hpb : M₁.vertexRel ⟨w, hw⟩ i₁ pb)
    (hpart₁ : ∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j → (M₁.edgeRel b pb j ↔ ¬ M₁.edgeRel c pc j))
    (hpart₂ : ∀ j, M₂.vertexRel ⟨w, hw⟩ c₂ j → (M₂.edgeRel b qb j ↔ ¬ M₂.edgeRel c qc j))
    (hu₁ : ∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → Ru₁ j k)
    (hu₂ : ∀ j k, M₂.vertexRel ⟨w, hw⟩ c₂ j → M₂.vertexRel ⟨w, hw⟩ c₂ k → Ru₂ j k)
    (hv₁ : ∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k →
      (Rv₁ j k ↔ (M₁.edgeRel b pb j ↔ M₁.edgeRel b pb k)))
    (hv₂ : ∀ j k, M₂.vertexRel ⟨w, hw⟩ c₂ j → M₂.vertexRel ⟨w, hw⟩ c₂ k →
      (Rv₂ j k ↔ (M₂.edgeRel b qb j ↔ M₂.edgeRel b qb k))) :
    ∃ (π : Equiv.Perm (Fin d)) (τ : E(T) → Equiv.Perm (Fin d)),
      (∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) (π j)) ∧
      (∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → (Ru₁ j k ↔ Ru₂ (π j) (π k))) ∧
      (∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → (Rv₁ j k ↔ Rv₂ (π j) (π k))) ∧
      (∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ z : V(T), Beyond T e.val y z.val →
        (M₂.vertexRel z).comap (τ e) = M₂.vertexRel z) ∧
      (∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ (s : E(T)) (z : V(T)),
        T.Inc s.val z.val → Beyond T e.val y z.val → (M₂.edgeRel s).comap (τ e) = M₂.edgeRel s) ∧
      (∀ e j, ¬ M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) j → τ e j = j) ∧
      (∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j → Ru₂ (π j) (τ a (ψ.edgePerm a j))) ∧
      (∀ e : E(T), T.Inc e.val w → e ≠ a → ∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j →
        Rv₂ (π j) (τ e (ψ.edgePerm e j))) ∧
      (∀ e k, τ e k ≠ k → M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
        ¬ M₂.graph.IsDanglingVertex ⟨⟨w, hw⟩, Quotient.mk _ k⟩) := by
  subst hc₂ hqb hqc
  classical
  set W : V(T) := ⟨w, hw⟩
  set πw := ψ.vertexPerm W
  have hψw : ∀ i j, M₁.vertexRel W i j ↔ M₂.vertexRel W (πw i) (πw j) := fun i j ↦ by
    have := ψ.vertexRel_iff W i j
    rwa [hψv] at this
  have hψE : ∀ (e : E(T)) i j,
      M₁.edgeRel e i j ↔ M₂.edgeRel e (ψ.edgePerm e i) (ψ.edgePerm e j) := fun e i j ↦ by
    have := ψ.edgeRel_iff e i j
    rwa [hψe] at this
  have hinc : ∀ (e : E(T)), T.Inc e.val w → ∀ j, M₂.vertexRel W (πw j) (ψ.edgePerm e j) :=
    fun e he j ↦ ψ.vertexRel_vertexPerm_edgePerm hψv hψe W e he j
  have hA : ∀ (e : E(T)), T.Inc e.val w → ∀ j,
      (M₁.vertexRel W i₁ j ↔ M₂.vertexRel W (πw i₁) (ψ.edgePerm e j)) := fun e he j ↦ by
    rw [hψw i₁ j]
    exact ⟨fun h ↦ (M₂.vertexRel W).iseqv.trans h (hinc e he j),
      fun h ↦ (M₂.vertexRel W).iseqv.trans h ((M₂.vertexRel W).iseqv.symm (hinc e he j))⟩
  set ψb := ψ.edgePerm b
  set ψc := ψ.edgePerm c
  -- `E_b` of `M₂` lies in `A₂`
  have hEbA : ∀ k, M₂.edgeRel b (ψb pb) k → M₂.vertexRel W (πw i₁) k := fun k hk ↦
    (M₂.vertexRel W).iseqv.trans ((hA b hb pb).mp hpb) (M₂.refinement W b hb hk)
  -- `ψ_c` sends the sheets off `E_b` off `E_b`
  have hcb : ∀ j, ¬ M₁.edgeRel b pb j → ¬ M₂.edgeRel b (ψb pb) (ψc j) := fun j hj h' ↦ by
    by_cases hjA : M₁.vertexRel W i₁ j
    · have hjc := not_not.mp (mt (hpart₁ j hjA).mpr hj)
      have h2 := (hpart₂ _ ((hA c hc j).mp hjA)).mp h'
      exact h2 ((hψE c pc j).mp hjc)
    · exact hjA ((hA c hc j).mpr (hEbA _ h'))
  let σ : Fin d → Equiv.Perm (Fin d) := fun j ↦ if M₁.edgeRel b pb j then ψb else ψc
  have hEbσ : ∀ j, M₂.edgeRel b (ψb pb) (σ j j) ↔ M₁.edgeRel b pb j := fun j ↦ by
    by_cases hj : M₁.edgeRel b pb j
    · have h1 : σ j = ψb := by simp only [σ, hj, ↓reduceIte]
      rw [h1]
      exact (hψE b pb j).symm
    · have h1 : σ j = ψc := by simp only [σ, hj, ↓reduceIte]
      rw [h1]
      exact iff_of_false (hcb j hj) hj
  have hσ : ∀ j k, (Setoid.ker fun m ↦ M₂.edgeRel b (ψb pb) m) (ψb j) (ψb k) → σ j = σ k := by
    intro j k h'
    rw [Setoid.ker_def] at h'
    have hjk : M₁.edgeRel b pb j ↔ M₁.edgeRel b pb k := by
      rw [hψE b pb j, hψE b pb k]
      exact Iff.of_eq h'
    simp only [σ, hjk]
  have hcl : ∀ j, (Setoid.ker fun m ↦ M₂.edgeRel b (ψb pb) m) (ψb j) (σ j j) := fun j ↦ by
    rw [Setoid.ker_def]
    exact propext (((hψE b pb j).symm).trans (hEbσ j).symm)
  set π := gluePerm (Setoid.ker fun m ↦ M₂.edgeRel b (ψb pb) m) ψb σ hσ hcl
  have hπ : ∀ j, π j = σ j j := fun j ↦ gluePerm_apply _ _ _ _ _ j
  have hEb : ∀ j, M₂.edgeRel b (ψb pb) (π j) ↔ M₁.edgeRel b pb j := fun j ↦ by
    rw [hπ]; exact hEbσ j
  have hπA : ∀ j, M₁.vertexRel W i₁ j → M₂.vertexRel W (πw i₁) (π j) := fun j hj ↦ by
    rw [hπ]
    by_cases hjb : M₁.edgeRel b pb j
    · simp only [σ, hjb, ↓reduceIte]; exact (hA b hb j).mp hj
    · simp only [σ, hjb, ↓reduceIte]; exact (hA c hc j).mp hj
  refine ⟨π, fun _ ↦ 1, hπA, fun j k hj hk ↦
    iff_of_true (hu₁ j k hj hk) (hu₂ _ _ (hπA j hj) (hπA k hk)), fun j k hj hk ↦ ?_,
    fun _ _ _ _ _ ↦ Setoid.ext fun _ _ ↦ Iff.rfl, fun _ _ _ _ _ _ _ ↦ Setoid.ext fun _ _ ↦ Iff.rfl,
    fun _ _ _ ↦ rfl, fun j hj ↦ hu₂ _ _ (hπA j hj) ((hA a ha j).mp hj),
    fun e he hea j hj ↦ ?_, fun _ _ h ↦ absurd rfl h⟩
  · rw [hv₁ j k hj hk, hv₂ _ _ (hπA j hj) (hπA k hk), hEb, hEb]
  · rw [Equiv.Perm.one_apply]
    rcases (hedges e he).resolve_left hea with rfl | rfl
    · rw [hv₂ _ _ (hπA j hj) ((hA e hb j).mp hj), hEb, ← hψE]
    · rw [hv₂ _ _ (hπA j hj) ((hA e hc j).mp hj), hEb]
      rw [hpart₂ _ ((hA e hc j).mp hj), ← hψE, ← hpart₁ j hj]

omit [T.Loopless] in
/-- DV19, §6.7, Case {w3}: two shapes whole over both ends on `A` match by `ψ_a`, with no
moves. -/
theorem match_whole {M₁ M₂ : GluingDatum T d} (ψ : M₁.Iso M₂)
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e)
    (a : E(T)) (ha : T.Inc a.val w) (i₁ : Fin d)
    {Ru₁ Rv₁ Ru₂ Rv₂ : Setoid (Fin d)}
    {c₂ : Fin d} (hc₂ : c₂ = ψ.vertexPerm ⟨w, hw⟩ i₁)
    (hu₁ : ∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → Ru₁ j k)
    (hu₂ : ∀ j k, M₂.vertexRel ⟨w, hw⟩ c₂ j → M₂.vertexRel ⟨w, hw⟩ c₂ k → Ru₂ j k)
    (hv₁ : ∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → Rv₁ j k)
    (hv₂ : ∀ j k, M₂.vertexRel ⟨w, hw⟩ c₂ j → M₂.vertexRel ⟨w, hw⟩ c₂ k → Rv₂ j k) :
    ∃ (π : Equiv.Perm (Fin d)) (τ : E(T) → Equiv.Perm (Fin d)),
      (∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) (π j)) ∧
      (∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → (Ru₁ j k ↔ Ru₂ (π j) (π k))) ∧
      (∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → (Rv₁ j k ↔ Rv₂ (π j) (π k))) ∧
      (∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ z : V(T), Beyond T e.val y z.val →
        (M₂.vertexRel z).comap (τ e) = M₂.vertexRel z) ∧
      (∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ (s : E(T)) (z : V(T)),
        T.Inc s.val z.val → Beyond T e.val y z.val → (M₂.edgeRel s).comap (τ e) = M₂.edgeRel s) ∧
      (∀ e j, ¬ M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) j → τ e j = j) ∧
      (∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j → Ru₂ (π j) (τ a (ψ.edgePerm a j))) ∧
      (∀ e : E(T), T.Inc e.val w → e ≠ a → ∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j →
        Rv₂ (π j) (τ e (ψ.edgePerm e j))) ∧
      (∀ e k, τ e k ≠ k → M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
        ¬ M₂.graph.IsDanglingVertex ⟨⟨w, hw⟩, Quotient.mk _ k⟩) := by
  subst hc₂
  classical
  set W : V(T) := ⟨w, hw⟩
  set πw := ψ.vertexPerm W
  have hψw : ∀ i j, M₁.vertexRel W i j ↔ M₂.vertexRel W (πw i) (πw j) := fun i j ↦ by
    have := ψ.vertexRel_iff W i j
    rwa [hψv] at this
  have hψE : ∀ (e : E(T)) i j,
      M₁.edgeRel e i j ↔ M₂.edgeRel e (ψ.edgePerm e i) (ψ.edgePerm e j) := fun e i j ↦ by
    have := ψ.edgeRel_iff e i j
    rwa [hψe] at this
  have hinc : ∀ (e : E(T)), T.Inc e.val w → ∀ j, M₂.vertexRel W (πw j) (ψ.edgePerm e j) :=
    fun e he j ↦ ψ.vertexRel_vertexPerm_edgePerm hψv hψe W e he j
  have hA : ∀ (e : E(T)), T.Inc e.val w → ∀ j,
      (M₁.vertexRel W i₁ j ↔ M₂.vertexRel W (πw i₁) (ψ.edgePerm e j)) := fun e he j ↦ by
    rw [hψw i₁ j]
    exact ⟨fun h ↦ (M₂.vertexRel W).iseqv.trans h (hinc e he j),
      fun h ↦ (M₂.vertexRel W).iseqv.trans h ((M₂.vertexRel W).iseqv.symm (hinc e he j))⟩
  refine ⟨ψ.edgePerm a, fun _ ↦ 1, fun j hj ↦ (hA a ha j).mp hj, fun j k hj hk ↦
    iff_of_true (hu₁ j k hj hk) (hu₂ _ _ ((hA a ha j).mp hj) ((hA a ha k).mp hk)),
    fun j k hj hk ↦ iff_of_true (hv₁ j k hj hk) (hv₂ _ _ ((hA a ha j).mp hj) ((hA a ha k).mp hk)),
    fun _ _ _ _ _ ↦ Setoid.ext fun _ _ ↦ Iff.rfl, fun _ _ _ _ _ _ _ ↦ Setoid.ext fun _ _ ↦ Iff.rfl,
    fun _ _ _ ↦ rfl, fun j hj ↦ hu₂ _ _ ((hA a ha j).mp hj) ((hA a ha j).mp hj),
    fun e he _ j hj ↦ hv₂ _ _ ((hA a ha j).mp hj) ((hA e he j).mp hj), fun _ _ h ↦ absurd rfl h⟩

/-- DV19, §6.7, Case {w3} (leaves t3 and nd2, side `{p}`): two shapes whole over `u` on `A` and
`∼s` over `v` on `A` match by `ψ_s`, with the move `ψ_s ∘ ψ_q⁻¹` of `A₂` beyond the third edge `q`
(no direction of `A₂` lies above `q`, so every sheet of `A₂` is on a single-sheet branch there). -/
theorem match_s {M₁ M₂ : GluingDatum T d} (ψ : M₁.Iso M₂)
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e)
    (hdng₂ : M₂.toDTMorphism.DanglingNoGlue) (a : E(T)) (ha : T.Inc a.val w) (i₁ : Fin d)
    (hndA₂ : ¬ M₂.graph.IsDanglingVertex
      ⟨⟨w, hw⟩, Quotient.mk _ (ψ.vertexPerm ⟨w, hw⟩ i₁)⟩)
    {Ru₁ Rv₁ Ru₂ Rv₂ : Setoid (Fin d)}
    {s q : E(T)} (hs : T.Inc s.val w) (hq : T.Inc q.val w) (has : a ≠ s) (haq : a ≠ q)
    (hsq : s ≠ q) (hedges : ∀ e : E(T), T.Inc e.val w → e = a ∨ e = s ∨ e = q)
    {c₂ : Fin d} (hc₂ : c₂ = ψ.vertexPerm ⟨w, hw⟩ i₁)
    (hnoq₂ : ∀ k, M₂.vertexRel ⟨w, hw⟩ c₂ k → M₂.graph.IsDanglingEdge ⟨q, Quotient.mk _ k⟩)
    (hu₁ : ∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → Ru₁ j k)
    (hu₂ : ∀ j k, M₂.vertexRel ⟨w, hw⟩ c₂ j → M₂.vertexRel ⟨w, hw⟩ c₂ k → Ru₂ j k)
    (hv₁ : ∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k →
      (Rv₁ j k ↔ M₁.edgeRel s j k))
    (hv₂ : ∀ j k, M₂.vertexRel ⟨w, hw⟩ c₂ j → M₂.vertexRel ⟨w, hw⟩ c₂ k →
      (Rv₂ j k ↔ M₂.edgeRel s j k)) :
    ∃ (π : Equiv.Perm (Fin d)) (τ : E(T) → Equiv.Perm (Fin d)),
      (∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) (π j)) ∧
      (∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → (Ru₁ j k ↔ Ru₂ (π j) (π k))) ∧
      (∀ j k, M₁.vertexRel ⟨w, hw⟩ i₁ j → M₁.vertexRel ⟨w, hw⟩ i₁ k → (Rv₁ j k ↔ Rv₂ (π j) (π k))) ∧
      (∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ z : V(T), Beyond T e.val y z.val →
        (M₂.vertexRel z).comap (τ e) = M₂.vertexRel z) ∧
      (∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ (s : E(T)) (z : V(T)),
        T.Inc s.val z.val → Beyond T e.val y z.val → (M₂.edgeRel s).comap (τ e) = M₂.edgeRel s) ∧
      (∀ e j, ¬ M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ i₁) j → τ e j = j) ∧
      (∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j → Ru₂ (π j) (τ a (ψ.edgePerm a j))) ∧
      (∀ e : E(T), T.Inc e.val w → e ≠ a → ∀ j, M₁.vertexRel ⟨w, hw⟩ i₁ j →
        Rv₂ (π j) (τ e (ψ.edgePerm e j))) ∧
      (∀ e k, τ e k ≠ k → M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
        ¬ M₂.graph.IsDanglingVertex ⟨⟨w, hw⟩, Quotient.mk _ k⟩) := by
  subst hc₂
  classical
  set W : V(T) := ⟨w, hw⟩
  set πw := ψ.vertexPerm W
  have hψw : ∀ i j, M₁.vertexRel W i j ↔ M₂.vertexRel W (πw i) (πw j) := fun i j ↦ by
    have := ψ.vertexRel_iff W i j
    rwa [hψv] at this
  have hψE : ∀ (e : E(T)) i j,
      M₁.edgeRel e i j ↔ M₂.edgeRel e (ψ.edgePerm e i) (ψ.edgePerm e j) := fun e i j ↦ by
    have := ψ.edgeRel_iff e i j
    rwa [hψe] at this
  have hinc : ∀ (e : E(T)), T.Inc e.val w → ∀ j, M₂.vertexRel W (πw j) (ψ.edgePerm e j) :=
    fun e he j ↦ ψ.vertexRel_vertexPerm_edgePerm hψv hψe W e he j
  have hA : ∀ (e : E(T)), T.Inc e.val w → ∀ j,
      (M₁.vertexRel W i₁ j ↔ M₂.vertexRel W (πw i₁) (ψ.edgePerm e j)) := fun e he j ↦ by
    rw [hψw i₁ j]
    exact ⟨fun h ↦ (M₂.vertexRel W).iseqv.trans h (hinc e he j),
      fun h ↦ (M₂.vertexRel W).iseqv.trans h ((M₂.vertexRel W).iseqv.symm (hinc e he j))⟩
  set ψs := ψ.edgePerm s
  set ψq := ψ.edgePerm q
  -- the move beyond `q`: `ψ_s ∘ ψ_q⁻¹` on `A₂`, the identity elsewhere
  let σ : Fin d → Equiv.Perm (Fin d) := fun k ↦
    if M₂.vertexRel W (πw i₁) k then ψq.symm.trans ψs else 1
  have hσ : ∀ j k, (Setoid.ker fun m ↦ M₂.vertexRel W (πw i₁) m) ((1 : Equiv.Perm (Fin d)) j)
      ((1 : Equiv.Perm (Fin d)) k) → σ j = σ k := by
    intro j k h'
    rw [Setoid.ker_def] at h'
    have h'' : M₂.vertexRel W (πw i₁) j ↔ M₂.vertexRel W (πw i₁) k := Iff.of_eq h'
    simp only [σ, h'']
  have hσA : ∀ k, M₂.vertexRel W (πw i₁) (σ k k) ↔ M₂.vertexRel W (πw i₁) k := fun k ↦ by
    by_cases hk : M₂.vertexRel W (πw i₁) k
    · have h1 : σ k = ψq.symm.trans ψs := by simp only [σ, hk, ↓reduceIte]
      rw [h1, Equiv.trans_apply]
      refine iff_of_true ((hA s hs _).mp ((hA q hq _).mpr ?_)) hk
      rwa [Equiv.apply_symm_apply]
    · have h1 : σ k = 1 := by simp only [σ, hk, ↓reduceIte]
      rw [h1]
      rfl
  have hcl : ∀ j, (Setoid.ker fun m ↦ M₂.vertexRel W (πw i₁) m) ((1 : Equiv.Perm (Fin d)) j)
      (σ j j) := fun j ↦ by
    rw [Setoid.ker_def]
    exact propext (hσA j).symm
  set ρ := gluePerm (Setoid.ker fun m ↦ M₂.vertexRel W (πw i₁) m) 1 σ hσ hcl
  have hρ : ∀ k, ρ k = σ k k := fun k ↦ gluePerm_apply _ _ _ _ _ k
  have hρA : ∀ k, M₂.vertexRel W (πw i₁) k → ρ k = ψs (ψq.symm k) := fun k hk ↦ by
    rw [hρ]
    simp only [σ, hk, ↓reduceIte, Equiv.trans_apply]
  have hρoff : ∀ k, ¬ M₂.vertexRel W (πw i₁) k → ρ k = k := fun k hk ↦ by
    rw [hρ]
    simp only [σ, hk, ↓reduceIte, Equiv.Perm.one_apply]
  let τ : E(T) → Equiv.Perm (Fin d) := fun e ↦ if e = q then ρ else 1
  have hτq : τ q = ρ := by simp only [τ, ↓reduceIte]
  have hτne : ∀ e, e ≠ q → τ e = 1 := fun e he ↦ by simp only [τ, he, ↓reduceIte]
  have hmoved : ∀ e k, τ e k ≠ k → M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
      ¬ M₂.graph.IsDanglingVertex ⟨W, Quotient.mk _ k⟩ := by
    intro e k hk
    by_cases heq : e = q
    · subst heq
      rw [hτq] at hk
      have hkA : M₂.vertexRel W (πw i₁) k := by
        by_contra h'
        exact hk (hρoff k h')
      refine ⟨hnoq₂ k hkA, ?_⟩
      rwa [show (Quotient.mk (M₂.vertexRel W) k) = Quotient.mk _ (πw i₁) from
        Quotient.sound ((M₂.vertexRel W).iseqv.symm hkA)]
    · rw [hτne e heq] at hk
      exact absurd rfl hk
  have hπA : ∀ j, M₁.vertexRel W i₁ j → M₂.vertexRel W (πw i₁) (ψs j) := fun j hj ↦
    (hA s hs j).mp hj
  refine ⟨ψs, τ, hπA, fun j k hj hk ↦ iff_of_true (hu₁ j k hj hk) (hu₂ _ _ (hπA j hj) (hπA k hk)),
    fun j k hj hk ↦ ?_, fun e y hl z hz ↦ ?_, fun e y hl s' z hs' hz ↦ ?_, fun e j hj ↦ ?_,
    fun j hj ↦ ?_, fun e he hea j hj ↦ ?_, hmoved⟩
  · rw [hv₁ j k hj hk, hv₂ _ _ (hπA j hj) (hπA k hk)]
    exact hψE s j k
  · exact M₂.comap_vertexRel_eq_of_beyond hdng₂ (w := W) (y := ⟨y, hl.right_mem⟩) hl
      (fun k hk ↦ hmoved e k hk) hz
  · exact M₂.comap_edgeRel_eq_of_beyond hdng₂ (w := W) (y := ⟨y, hl.right_mem⟩) hl
      (fun k hk ↦ hmoved e k hk) hs' hz
  · by_cases heq : e = q
    · rw [heq, hτq]
      exact hρoff j hj
    · rw [hτne e heq]
      rfl
  · rw [hτne a haq, Equiv.Perm.one_apply]
    exact hu₂ _ _ (hπA j hj) ((hA a ha j).mp hj)
  · rcases (hedges e he).resolve_left hea with rfl | rfl
    · rw [hτne e hsq, Equiv.Perm.one_apply]
    · rw [hτq, hρA _ ((hA e hq j).mp hj), Equiv.symm_apply_apply]

end W3

end GluingDatum

end DV19
