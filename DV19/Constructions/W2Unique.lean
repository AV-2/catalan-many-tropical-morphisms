/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.W2Shape
public import DV19.Constructions.MembersUnique
public import DV19.Constructions.W2
public import DV19.Constructions.W2Self

/-!
# Case {w2}: uniqueness of members

DV19, §6.7, Case {w2}, uniqueness of members ("`T^(q)` and the position determine `M^(q)`"): two
members of `P*(M₀)` on the same tree, with the same orientation-free position (`edgeData`, attach
partition, `edgesAt`) at every vertex above `w₀` with `r₀ ≥ 1`, are isomorphic.

## Main statements

* `DV19.GluingDatum.W2.exists_iso_sat`: the comparison of two datums on `T.regrow w S` through a
  set `Q` of sheets, a union of classes of `∼w`.
* `DV19.GluingDatum.W2.members_unique_of_match`: two members on one tree are the same branch
  (`SameBranchVia`) once a matching permutation and moves (of dangling sheets only) are given on
  the classes with `r₀ ≥ 1`; off them the relations are those of the slot members.
* `DV19.GluingDatum.W2.match_psi`: shapes `j ∼ k ↔ (G j ↔ G k)` carried by `ψ_p` match by `ψ_p`.
* `DV19.GluingDatum.W2.members_unique_of_classes`: the same, with no moves, from one matching
  permutation per class with `r₀ ≥ 1`.
* `DV19.GluingDatum.W2.R1.class_match`: Case {w2-r1}, two members with the same side and
  `edgeData` at an `r₀ = 1` vertex match on its class (`R1.Nd3.rel`, `R1.Nd2.rel`).
* `DV19.GluingDatum.W2.R2.Nd3.rel`, `.R2.class_match_two`, `.R2.class_match_baseI`: Case
  {w2-r2-nd3}, a member's relations in each position, and the two swap matches.
* `DV19.GluingDatum.W2.R2.Nd2P.rel`, `.R2.one_le_r_iff`: Case {w2-r2-nd2-P}, a member's
  relations; the sheets with `r₀ ≥ 1` in Case {w2-r2}.
* `DV19.GluingDatum.W2.R2.Nd2P.members_unique`: Case {w2-r2-nd2-P}, U (swap beyond `p`).
* `DV19.GluingDatum.W2.members_unique_of_hD`, `.members_unique`, `.members_unique_sameBranchVia`:
  Case {w2}, U, assembled (for `α β : Type`; moved here from Constructions/W2.lean).
* `DV19.GluingDatum.W2.R2.Nd3.class_match`: Case {w2-r2-nd3}, two members with the same side and
  position match on the class of `A₀`.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace W2

section Sat

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] {w : α} (hw : w ∈ V(T))
  {S : Set β}

/-- DV19, §6.7, Case {w2} (uniqueness of members): the comparison of two datums `D₁`, `D₂` on
`T.regrow w S` that agree off `w` with `M₁ ≅ M₂` (over the identity of `T`), with `∼t = ∼u ⊓ ∼v`
and `∼u`, `∼v` below `∼w`. A set `Q₁` of sheets, a union of classes of `∼w` (the classes with
`r₀ ≥ 1`), goes to `Q₂` along `ψ_w`. Off `Q₁` a permutation `σ₀` within the classes of `∼w`
carries the relations over `u` and `v` and the incidences at `w` (the slot relations); on `Q₁`
a permutation `π`, class by class onto the images, does, up to moves `τ_e` beyond the edges `e`
at `w` that fix the sheets off `Q₂`. As `W3.nonempty_iso`, with `Q₁` for one class and `σ₀`
for `ψ_a`. -/
theorem exists_iso_sat (hT : T.IsForest) {M₁ M₂ : GluingDatum T d} (ψ : M₁.Iso M₂)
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
    (hD₁uw : D₁.vertexRel (regrowU hw) ≤ M₁.vertexRel ⟨w, hw⟩)
    (hD₂uw : D₂.vertexRel (regrowU hw) ≤ M₂.vertexRel ⟨w, hw⟩)
    (hD₁vw : D₁.vertexRel regrowV ≤ M₁.vertexRel ⟨w, hw⟩)
    (hD₂vw : D₂.vertexRel regrowV ≤ M₂.vertexRel ⟨w, hw⟩)
    (hD₁t : D₁.edgeRel (regrowT hw) = D₁.vertexRel (regrowU hw) ⊓ D₁.vertexRel regrowV)
    (hD₂t : D₂.edgeRel (regrowT hw) = D₂.vertexRel (regrowU hw) ⊓ D₂.vertexRel regrowV)
    (Q₁ Q₂ : Fin d → Prop) (hQ₁ : ∀ j k, M₁.vertexRel ⟨w, hw⟩ j k → (Q₁ j ↔ Q₁ k))
    (hQ₂ : ∀ j k, M₂.vertexRel ⟨w, hw⟩ j k → (Q₂ j ↔ Q₂ k))
    (hQ : ∀ j, Q₁ j ↔ Q₂ (ψ.vertexPerm ⟨w, hw⟩ j))
    (σ₀ : Equiv.Perm (Fin d))
    (hσ₀w : ∀ j, M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ j) (σ₀ j))
    (hσ₀u : ∀ j k, ¬ Q₁ j → ¬ Q₁ k →
      (D₁.vertexRel (regrowU hw) j k ↔ D₂.vertexRel (regrowU hw) (σ₀ j) (σ₀ k)))
    (hσ₀v : ∀ j k, ¬ Q₁ j → ¬ Q₁ k →
      (D₁.vertexRel regrowV j k ↔ D₂.vertexRel regrowV (σ₀ j) (σ₀ k)))
    (hS₀u : ∀ e : E(T), T.Inc e.val w → e.val ∈ S → ∀ j, ¬ Q₁ j →
      D₂.vertexRel (regrowU hw) (σ₀ j) (ψ.edgePerm e j))
    (hS₀v : ∀ e : E(T), T.Inc e.val w → e.val ∉ S → ∀ j, ¬ Q₁ j →
      D₂.vertexRel regrowV (σ₀ j) (ψ.edgePerm e j))
    (π : Equiv.Perm (Fin d))
    (hπw : ∀ j, Q₁ j → M₂.vertexRel ⟨w, hw⟩ (ψ.vertexPerm ⟨w, hw⟩ j) (π j))
    (hπu : ∀ j k, Q₁ j → Q₁ k →
      (D₁.vertexRel (regrowU hw) j k ↔ D₂.vertexRel (regrowU hw) (π j) (π k)))
    (hπv : ∀ j k, Q₁ j → Q₁ k →
      (D₁.vertexRel regrowV j k ↔ D₂.vertexRel regrowV (π j) (π k)))
    (τ : E(T) → Equiv.Perm (Fin d))
    (hτv : ∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ z : V(T), Beyond T e.val y z.val →
      (M₂.vertexRel z).comap (τ e) = M₂.vertexRel z)
    (hτe : ∀ (e : E(T)) (y : α), T.IsLink e.val w y → ∀ (s : E(T)) (z : V(T)),
      T.Inc s.val z.val → Beyond T e.val y z.val → (M₂.edgeRel s).comap (τ e) = M₂.edgeRel s)
    (hτ₀ : ∀ e j, ¬ Q₂ j → τ e j = j)
    (hmoved : ∀ (e : E(T)) k, τ e k ≠ k →
      M₂.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
        ¬ M₂.graph.IsDanglingVertex ⟨⟨w, hw⟩, Quotient.mk _ k⟩)
    (hSu : ∀ e : E(T), T.Inc e.val w → e.val ∈ S → ∀ j, Q₁ j →
      D₂.vertexRel (regrowU hw) (π j) (τ e (ψ.edgePerm e j)))
    (hSv : ∀ e : E(T), T.Inc e.val w → e.val ∉ S → ∀ j, Q₁ j →
      D₂.vertexRel regrowV (π j) (τ e (ψ.edgePerm e j))) :
    ∃ φ : D₁.Iso D₂, (∀ e, φ.tree.edgeEquiv e = e) ∧
      ∀ (s : E(T)) (hs : some s.val ∈ E(T.regrow w S)) (k : Fin d),
        ¬ M₂.graph.IsDanglingEdge ⟨s, Quotient.mk _ (ψ.edgePerm s k)⟩ →
          φ.edgePerm ⟨some s.val, hs⟩ k = ψ.edgePerm s k := by
  classical
  set W : V(T) := ⟨w, hw⟩
  set πw := ψ.vertexPerm W
  have hψw : ∀ i j, M₁.vertexRel W i j ↔ M₂.vertexRel W (πw i) (πw j) := fun i j ↦ by
    have := ψ.vertexRel_iff W i j
    rwa [hψv] at this
  have hinc : ∀ (e : E(T)), T.Inc e.val w → ∀ j, M₂.vertexRel W (πw j) (ψ.edgePerm e j) :=
    fun e he j ↦ ψ.vertexRel_vertexPerm_edgePerm hψv hψe W e he j
  -- the sheets off `Q₁` go off `Q₂` along every `ψ_e`, and along `σ₀`
  have hoff : ∀ (e : E(T)), T.Inc e.val w → ∀ j, ¬ Q₁ j → ¬ Q₂ (ψ.edgePerm e j) :=
    fun e he j hj h ↦ hj ((hQ j).mpr ((hQ₂ _ _ (hinc e he j)).mpr h))
  have hoff₀ : ∀ j, ¬ Q₁ j → ¬ Q₂ (σ₀ j) := fun j hj h ↦
    hj ((hQ j).mpr ((hQ₂ _ _ (hσ₀w j)).mpr h))
  -- the permutation: `π` on `Q₁`, `σ₀` off it
  let σ : Fin d → Equiv.Perm (Fin d) := fun j ↦ if Q₁ j then π else σ₀
  have hσ : ∀ j k, M₂.vertexRel W (πw j) (πw k) → σ j = σ k := fun j k h ↦ by
    have hjk := (hψw j k).mpr h
    simp only [σ, show Q₁ j ↔ Q₁ k from hQ₁ j k hjk]
  have hcl : ∀ j, M₂.vertexRel W (πw j) (σ j j) := fun j ↦ by
    by_cases hj : Q₁ j
    · simp only [σ, hj, ↓reduceIte]
      exact hπw j hj
    · simp only [σ, hj, ↓reduceIte]
      exact hσ₀w j
  set ρ := gluePerm (M₂.vertexRel W) πw σ hσ hcl
  have hρin : ∀ j, Q₁ j → ρ j = π j := fun j hj ↦ by
    rw [gluePerm_apply]; simp only [σ, hj, ↓reduceIte]
  have hρout : ∀ j, ¬ Q₁ j → ρ j = σ₀ j := fun j hj ↦ by
    rw [gluePerm_apply]; simp only [σ, hj, ↓reduceIte]
  have hρQ : ∀ j, Q₁ j ↔ Q₂ (ρ j) := fun j ↦ by
    by_cases hj : Q₁ j
    · refine ⟨fun _ ↦ ?_, fun _ ↦ hj⟩
      rw [hρin j hj]
      exact (hQ₂ _ _ (hπw j hj)).mp ((hQ j).mp hj)
    · exact ⟨fun h ↦ absurd h hj, fun h ↦ absurd (by rw [hρout j hj] at h; exact h) (hoff₀ j hj)⟩
  have hρu : ∀ i j, D₁.vertexRel (regrowU hw) i j ↔ D₂.vertexRel (regrowU hw) (ρ i) (ρ j) :=
    W3.iff_of_split ρ hρQ hD₁uw hD₂uw hQ₁ hQ₂ (fun j k hj hk ↦ by
      rw [hρin j hj, hρin k hk]; exact hπu j k hj hk) fun j k hj hk ↦ by
      rw [hρout j hj, hρout k hk]; exact hσ₀u j k hj hk
  have hρv : ∀ i j, D₁.vertexRel regrowV i j ↔ D₂.vertexRel regrowV (ρ i) (ρ j) :=
    W3.iff_of_split ρ hρQ hD₁vw hD₂vw hQ₁ hQ₂ (fun j k hj hk ↦ by
      rw [hρin j hj, hρin k hk]; exact hπv j k hj hk) fun j k hj hk ↦ by
      rw [hρout j hj, hρout k hk]; exact hσ₀v j k hj hk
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
    by_cases hj : Q₁ j
    · rw [hρin j hj]; exact hSu e he heS j hj
    · rw [hρout j hj, hτ₀ e _ (hoff e he j hj)]
      exact hS₀u e he heS j hj
  · intro e he heS j
    by_cases hj : Q₁ j
    · rw [hρin j hj]; exact hSv e he heS j hj
    · rw [hρout j hj, hτ₀ e _ (hoff e he j hj)]
      exact hS₀v e he heS j hj

end Sat

section Match

open W3

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

/-- DV19, §6.7, Case {w2}, the comparison of two members on one tree: side `X` at the ends `x`,
`x'` (`X = {a}` for `T₂`, `X = ∅` for `T_∅`), with pictures at the classes with `r₀ ≥ 1`. Their
normal forms (`W4.exists_normalForm_raw`) carry the slot relations on the classes with `r₀ = 0`
(`∼x = ∼a`, `∼y = ∼w₀` on `T₂`; `∼x` trivial, `∼y = ∼w₀` on `T_∅`), so a matching permutation `π`
on the sheets `Q₁` of the classes with `r₀ ≥ 1`, with moves `τ` fixing the sheets off them (in
the coordinates of the limits pulled back to `T₀`, `ψ = f'⁻¹ ∘ f`), gives an isomorphism
(`exists_iso_sat`, with `σ₀ = ψ_a` or `ψ_w₀` off `Q₁`). -/
theorem members_unique_of_match (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    {L : M.Labelling m m}
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {x' y' : V(N'.tree)}
    (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val) {X : Set E(T.contract {t.val})}
    (hα : N.side f x ∩ W4.edgesAt t u = X) (hα' : N'.side f' x' ∩ W4.edgesAt t u = X)
    {a : E(T.contract {t.val})}
    (haW : (T.contract {t.val}).Inc a.val (contractVertex {t.val} u).val)
    (hX : X = {a} ∨ X = ∅)
    (hpic : ∀ i : Fin d, 1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ →
      (∃ P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ m, N.HasPictureVia f _ P) ∧
      ∃ P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ m, N'.HasPictureVia f' _ P) :
    ∀ (π : Equiv.Perm (Fin d)) (τ : E(T.contract {t.val}) → Equiv.Perm (Fin d)),
    (∀ j, 1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩ →
      (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u) j) (π j)) →
    (∀ j k, 1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩ →
      1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm k)⟩,
        M₀.mem_vertexSet_graph _⟩ →
      (N.datum.vertexRel x j k ↔ N'.datum.vertexRel x' (π j) (π k))) →
    (∀ j k, 1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩ →
      1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm k)⟩,
        M₀.mem_vertexSet_graph _⟩ →
      (N.datum.vertexRel y j k ↔ N'.datum.vertexRel y' (π j) (π k))) →
    (∀ (e : E(T.contract {t.val})) z, (T.contract {t.val}).IsLink e.val
        (contractVertex {t.val} u).val z → ∀ z' : V(T.contract {t.val}),
      Beyond (T.contract {t.val}) e.val z z'.val →
      ((N'.limit.comap f'.tree M₀.isTree).vertexRel z').comap (τ e) =
        (N'.limit.comap f'.tree M₀.isTree).vertexRel z') →
    (∀ (e : E(T.contract {t.val})) z, (T.contract {t.val}).IsLink e.val
        (contractVertex {t.val} u).val z → ∀ (s : E(T.contract {t.val}))
        (z' : V(T.contract {t.val})), (T.contract {t.val}).Inc s.val z'.val →
      Beyond (T.contract {t.val}) e.val z z'.val →
      ((N'.limit.comap f'.tree M₀.isTree).edgeRel s).comap (τ e) =
        (N'.limit.comap f'.tree M₀.isTree).edgeRel s) →
    (∀ e j, ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f'.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩ → τ e j = j) →
    (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val
        (contractVertex {t.val} u).val → e ∈ X → ∀ j, 1 ≤ M₀.toDTMorphism.r
          ⟨⟨contractVertex {t.val} u,
          Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
          M₀.mem_vertexSet_graph _⟩ →
      N'.datum.vertexRel x' (π j) (τ e ((f.toComap.symm.trans f'.toComap).edgePerm e j))) →
    (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val
        (contractVertex {t.val} u).val → e ∉ X → ∀ j, 1 ≤ M₀.toDTMorphism.r
          ⟨⟨contractVertex {t.val} u,
          Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
          M₀.mem_vertexSet_graph _⟩ →
      N'.datum.vertexRel y' (π j) (τ e ((f.toComap.symm.trans f'.toComap).edgePerm e j))) →
    (∀ (e : E(T.contract {t.val})) k, τ e k ≠ k →
      (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ ∧
        ¬ (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingVertex
          ⟨contractVertex {t.val} u, Quotient.mk _ k⟩) →
    N.SameBranchVia f N' f' := by
  classical
  intro π τ hπw hπu hπv hτv hτe hτ₀ hSu hSv hmv
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hT : (T.contract {t.val}).IsForest := M₀.isTree.isForest
  set W := contractVertex {t.val} u with hWdef
  -- the normal forms, on `T₀` regrown at `w₀` with the side `X`
  set Sr : Set β := Subtype.val '' X
  have hSr : ∀ (N₁ : CompatibleMember L M₀) (f₁ : M₀.Iso N₁.limit) (x₁ : V(N₁.tree)),
      N₁.side f₁ x₁ ∩ W4.edgesAt t u = X → ∀ s : E(T.contract {t.val}),
      (T.contract {t.val}).Inc s.val W.val → (s.val ∈ Sr ↔ s ∈ N₁.side f₁ x₁) := by
    intro N₁ f₁ x₁ h₁ s hs
    constructor
    · rintro ⟨s', hs', hss⟩
      obtain rfl : s' = s := Subtype.ext hss
      rw [← h₁] at hs'
      exact hs'.1
    · intro h'
      refine ⟨s, ?_, rfl⟩
      rw [← h₁]
      exact ⟨h', hs⟩
  obtain ⟨D₁, i₁, hi₁t, hi₁s, hi₁p, hD₁v, hD₁e, hD₁u, hD₁n, hD₁t⟩ :=
    W4.exists_normalForm_raw h huv hM hg N hN f hxy Sr (hSr N f x hα)
  obtain ⟨D₂, i₂, hi₂t, hi₂s, hi₂p, hD₂v, hD₂e, hD₂u, hD₂n, hD₂t⟩ :=
    W4.exists_normalForm_raw h huv hM hg N' hN' f' hxy' Sr (hSr N' f' x' hα')
  have hSX : ∀ e : E(T.contract {t.val}), e.val ∈ Sr ↔ e ∈ X := fun e ↦
    ⟨fun ⟨e', he', hee⟩ ↦ (Subtype.ext hee : e' = e) ▸ he', fun he ↦ ⟨e, he, rfl⟩⟩
  -- the isomorphism of the pulled-back limits, over the identity of `T₀`
  obtain ⟨hψv, hψe, hψvp, -⟩ := psi_facts f f'
  set ψ := f.toComap.symm.trans f'.toComap
  have hψw : ∀ i j, (N.limit.comap f.tree M₀.isTree).vertexRel W i j ↔
      (N'.limit.comap f'.tree M₀.isTree).vertexRel W (ψ.vertexPerm W i) (ψ.vertexPerm W j) :=
    fun i j ↦ by
      have := ψ.vertexRel_iff W i j
      rwa [hψv] at this
  have hψed : ∀ e i j, (N.limit.comap f.tree M₀.isTree).edgeRel e i j ↔
      (N'.limit.comap f'.tree M₀.isTree).edgeRel e (ψ.edgePerm e i) (ψ.edgePerm e j) :=
    fun e i j ↦ by
      have := ψ.edgeRel_iff e i j
      rwa [hψe] at this
  have hinc : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val W.val → ∀ j,
      (N'.limit.comap f'.tree M₀.isTree).vertexRel W (ψ.vertexPerm W j) (ψ.edgePerm e j) :=
    fun e he j ↦ ψ.vertexRel_vertexPerm_edgePerm hψv hψe W e he j
  have e₂ := ((N'.limit.comap f'.tree M₀.isTree).vertexRel W).iseqv
  -- the relations of the members lie below `∼w₀` of their limits
  have hsup : ∀ (N₁ : CompatibleMember L M₀) (hN₁ : N₁.datum.InPStar g M₀)
      (f₁ : M₀.Iso N₁.limit) {x₁ y₁ : V(N₁.tree)},
      N₁.tree.IsLink N₁.edge.val x₁.val y₁.val →
      N₁.limit.vertexRel (f₁.tree.vertexEquiv W) =
        N₁.datum.vertexRel x₁ ⊔ N₁.datum.vertexRel y₁ := fun N₁ hN₁ f₁ x₁ y₁ hl ↦ by
    rw [N₁.vertexEquiv_eq_contractVertex h huv hg hcmM hN₁.1.2.2.1 f₁ hl, N₁.isLimit.vertexRel_eq,
      iSup_contractVertex_eq_sup _ hl]
  have hle : ∀ (N₁ : CompatibleMember L M₀) (hN₁ : N₁.datum.InPStar g M₀)
      (f₁ : M₀.Iso N₁.limit) {x₁ y₁ : V(N₁.tree)},
      N₁.tree.IsLink N₁.edge.val x₁.val y₁.val →
      N₁.datum.vertexRel x₁ ≤ (N₁.limit.comap f₁.tree M₀.isTree).vertexRel W ∧
      N₁.datum.vertexRel y₁ ≤ (N₁.limit.comap f₁.tree M₀.isTree).vertexRel W :=
    fun N₁ hN₁ f₁ x₁ y₁ hl ↦ by
      refine ⟨fun j k h' ↦ ?_, fun j k h' ↦ ?_⟩ <;>
      · change N₁.limit.vertexRel (f₁.tree.vertexEquiv W) j k
        rw [hsup N₁ hN₁ f₁ hl]
        first
          | exact le_sup_left (a := N₁.datum.vertexRel x₁) h'
          | exact le_sup_right (b := N₁.datum.vertexRel y₁) h'
  -- the pictures above `w₀`
  have hpicall : ∀ (N₁ : CompatibleMember L M₀) (hN₁ : N₁.datum.InPStar g M₀)
      (f₁ : M₀.Iso N₁.limit), (∀ i : Fin d, 1 ≤ M₀.toDTMorphism.r
        ⟨⟨W, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ →
        ∃ P : LocalPicture M₀ ⟨⟨W, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ m,
          N₁.HasPictureVia f₁ _ P) → ∀ i : Fin d, ¬ M₀.graph.IsDanglingVertex
        (⟨W, Quotient.mk _ i⟩ : Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) →
      ∃ P : LocalPicture M₀ ⟨⟨W, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ m,
        N₁.HasPictureVia f₁ _ P := fun N₁ hN₁ f₁ hQ i hndi ↦ by
    by_cases hi : 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩
    · exact hQ i hi
    · have hr0 : M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ = 0 := by
        have := M₀.toDTMorphism.r_nonneg ⟨⟨W, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩
        omega
      have hnd3 : M₀.graph.ndDegree (⟨W, Quotient.mk _ i⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) ≤ 3 := by
        have := h.ndDegree_mem hM hg hH ⟨⟨W, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        omega
      exact IsLimit.exists_hasPictureVia_of_r_eq_zero h huv hM hg _ rfl hr0 hndi hnd3 N₁ hN₁ f₁
  have hD₁t' : D₁.edgeRel (regrowT W.prop) =
      D₁.vertexRel (regrowU W.prop) ⊓ D₁.vertexRel regrowV := by
    rw [hD₁t, hD₁u, hD₁n]
    exact W4.edgeRel_edge_eq_inf h huv hM hg N hN f
      (hpicall N hN f fun i hi ↦ (hpic i hi).1) hxy
  have hD₂t' : D₂.edgeRel (regrowT W.prop) =
      D₂.vertexRel (regrowU W.prop) ⊓ D₂.vertexRel regrowV := by
    rw [hD₂t, hD₂u, hD₂n]
    exact W4.edgeRel_edge_eq_inf h huv hM hg N' hN' f'
      (hpicall N' hN' f' fun i hi ↦ (hpic i hi).2) hxy'
  -- the sheets of the classes with `r₀ ≥ 1`
  have hcls : ∀ (N₁ : CompatibleMember L M₀) (f₁ : M₀.Iso N₁.limit) (j k : Fin d),
      (N₁.limit.comap f₁.tree M₀.isTree).vertexRel W j k →
      (Quotient.mk (M₀.vertexRel W) ((f₁.vertexPerm W).symm j) =
        Quotient.mk _ ((f₁.vertexPerm W).symm k)) := fun N₁ f₁ j k hjk ↦
    Quotient.sound ((f₁.vertexRel_iff W _ _).mpr (by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hjk))
  have hsat : ∀ (N₁ : CompatibleMember L M₀) (f₁ : M₀.Iso N₁.limit) (j k : Fin d),
      (N₁.limit.comap f₁.tree M₀.isTree).vertexRel W j k →
      (1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f₁.vertexPerm W).symm j)⟩,
          M₀.mem_vertexSet_graph _⟩ ↔
        1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f₁.vertexPerm W).symm k)⟩,
          M₀.mem_vertexSet_graph _⟩) := fun N₁ f₁ j k hjk ↦ by
    rw [hcls N₁ f₁ j k hjk]
  have hψf : ∀ j, (f'.vertexPerm W).symm (ψ.vertexPerm W j) = (f.vertexPerm W).symm j := by
    intro j
    have := hψvp W ((f.vertexPerm W).symm j)
    rw [Equiv.apply_symm_apply] at this
    rw [this, Equiv.symm_apply_apply]
  have hQ : ∀ j, 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩ ↔
      1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f'.vertexPerm W).symm
        (ψ.vertexPerm W j))⟩, M₀.mem_vertexSet_graph _⟩ := fun j ↦ by rw [hψf]
  have hr0 : ∀ (N₁ : CompatibleMember L M₀) (f₁ : M₀.Iso N₁.limit) (j : Fin d),
      ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f₁.vertexPerm W).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩ →
      M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f₁.vertexPerm W).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩ = 0 := fun N₁ f₁ j hj ↦ by
    have := M₀.toDTMorphism.r_nonneg ⟨⟨W, Quotient.mk _ ((f₁.vertexPerm W).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩
    omega
  -- off `Q₁`, the images under `ψ_w` and under `ψ_e` are off `Q₂`
  have hoffw : ∀ j k, (N'.limit.comap f'.tree M₀.isTree).vertexRel W (ψ.vertexPerm W j) k →
      ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩ →
      ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f'.vertexPerm W).symm k)⟩,
        M₀.mem_vertexSet_graph _⟩ := fun j k hk hj h' ↦
    hj ((hQ j).mpr ((hsat N' f' _ _ hk).mpr h'))
  -- the ends: every edge at `w₀` off `X` is on the side of `y`
  have hnotX : ∀ s : E(T.contract {t.val}), s ≠ a → s ∉ X := fun s hs hsX ↦ by
    rcases hX with rfl | rfl
    · exact hs hsX
    · exact hsX
  have hyside : ∀ (N₁ : CompatibleMember L M₀) (hN₁ : N₁.datum.InPStar g M₀)
      (f₁ : M₀.Iso N₁.limit) {x₁ y₁ : V(N₁.tree)},
      N₁.tree.IsLink N₁.edge.val x₁.val y₁.val → N₁.side f₁ x₁ ∩ W4.edgesAt t u = X →
      ∀ s ∈ W4.edgesAt t u, s ≠ a → s ∈ N₁.side f₁ y₁ := fun N₁ hN₁ f₁ x₁ y₁ hl h₁ s hs hsa ↦
    (N₁.mem_side_iff_not_mem_side h huv hg hcmM hN₁.1.2.2.1 f₁ hl hs).mpr fun hsx ↦
      hnotX s hsa (by rw [← h₁]; exact ⟨hsx, hs⟩)
  have hyrel : ∀ (N₁ : CompatibleMember L M₀) (hN₁ : N₁.datum.InPStar g M₀)
      (f₁ : M₀.Iso N₁.limit) (hf₁ : CompatibleVia L N₁.labelling f₁) {x₁ y₁ : V(N₁.tree)},
      N₁.tree.IsLink N₁.edge.val x₁.val y₁.val → N₁.side f₁ x₁ ∩ W4.edgesAt t u = X →
      ∀ j k, ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f₁.vertexPerm W).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩ →
      (N₁.datum.vertexRel y₁ j k ↔ (N₁.limit.comap f₁.tree M₀.isTree).vertexRel W j k) :=
    fun N₁ hN₁ f₁ hf₁ x₁ y₁ hl h₁ j k hj ↦
      vertexRel_y_iff_of_r_eq_zero h huv hM hg hH N₁ hN₁ f₁ hf₁ hl (a := a)
        (hyside N₁ hN₁ f₁ hl h₁) j k (hr0 N₁ f₁ j hj)
  -- the permutation `σ₀` off `Q₁`: `ψ_a` on `T₂`, `ψ_w₀` on `T_∅`
  obtain ⟨σ₀, hσ₀w, hσ₀u, hσ₀v, hS₀u, hS₀v⟩ : ∃ σ₀ : Equiv.Perm (Fin d),
      (∀ j, (N'.limit.comap f'.tree M₀.isTree).vertexRel W (ψ.vertexPerm W j) (σ₀ j)) ∧
      (∀ j k, ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm j)⟩,
          M₀.mem_vertexSet_graph _⟩ →
        ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm k)⟩,
          M₀.mem_vertexSet_graph _⟩ →
        (N.datum.vertexRel x j k ↔ N'.datum.vertexRel x' (σ₀ j) (σ₀ k))) ∧
      (∀ j k, ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm j)⟩,
          M₀.mem_vertexSet_graph _⟩ →
        ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm k)⟩,
          M₀.mem_vertexSet_graph _⟩ →
        (N.datum.vertexRel y j k ↔ N'.datum.vertexRel y' (σ₀ j) (σ₀ k))) ∧
      (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val W.val → e.val ∈ Sr →
        ∀ j, ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm j)⟩,
          M₀.mem_vertexSet_graph _⟩ →
        N'.datum.vertexRel x' (σ₀ j) (ψ.edgePerm e j)) ∧
      (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val W.val → e.val ∉ Sr →
        ∀ j, ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm j)⟩,
          M₀.mem_vertexSet_graph _⟩ →
        N'.datum.vertexRel y' (σ₀ j) (ψ.edgePerm e j)) := by
    -- the relation over `y` off `Q`, through `∼w₀`
    have hyy : ∀ (σ : Equiv.Perm (Fin d)),
        (∀ j, (N'.limit.comap f'.tree M₀.isTree).vertexRel W (ψ.vertexPerm W j) (σ j)) →
        ∀ j k, ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm j)⟩,
          M₀.mem_vertexSet_graph _⟩ →
        (N'.datum.vertexRel y' (σ j) k ↔
          (N'.limit.comap f'.tree M₀.isTree).vertexRel W (ψ.vertexPerm W j) k) := by
      intro σ hσ j k hj
      rw [hyrel N' hN' f' hf' hxy' hα' (σ j) k (hoffw j _ (hσ j) hj)]
      exact ⟨fun h' ↦ e₂.trans (hσ j) h',
        fun h' ↦ e₂.trans (e₂.symm (hσ j)) h'⟩
    have hyN : ∀ (σ : Equiv.Perm (Fin d)),
        (∀ j, (N'.limit.comap f'.tree M₀.isTree).vertexRel W (ψ.vertexPerm W j) (σ j)) →
        ∀ j k, ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm j)⟩,
          M₀.mem_vertexSet_graph _⟩ →
        (N.datum.vertexRel y j k ↔ N'.datum.vertexRel y' (σ j) (σ k)) := by
      intro σ hσ j k hj
      rw [hyrel N hN f hf hxy hα j k hj, hyy σ hσ j (σ k) hj, hψw]
      exact ⟨fun h' ↦ e₂.trans h' (hσ k),
        fun h' ↦ e₂.trans h' (e₂.symm (hσ k))⟩
    rcases hX with rfl | rfl
    · -- `T₂`: `σ₀ = ψ_a`
      have hσ : ∀ j, (N'.limit.comap f'.tree M₀.isTree).vertexRel W (ψ.vertexPerm W j)
          (ψ.edgePerm a j) := hinc a haW
      refine ⟨ψ.edgePerm a, hσ, fun j k hj hk ↦ ?_, fun j k hj _ ↦ hyN _ hσ j k hj,
        fun e he heS j _ ↦ ?_, fun e he heS j hj ↦ ?_⟩
      · rw [vertexRel_x_iff_of_r_eq_zero h huv hM hg hH N hN f hf hxy hα j k (hr0 N f j hj),
          vertexRel_x_iff_of_r_eq_zero h huv hM hg hH N' hN' f' hf' hxy' hα' _ _
            (hr0 N' f' _ (hoffw j _ (hσ j) hj))]
        exact hψed a j k
      · obtain rfl : e = a := (hSX e).mp heS
        exact (N'.datum.vertexRel x').iseqv.refl _
      · exact (hyy _ hσ j _ hj).mpr (hinc e he j)
    · -- `T_∅`: `σ₀ = ψ_w₀`, the end `x` a leaf
      have hσ : ∀ j, (N'.limit.comap f'.tree M₀.isTree).vertexRel W (ψ.vertexPerm W j)
          (ψ.vertexPerm W j) :=
        fun j ↦ e₂.refl _
      refine ⟨ψ.vertexPerm W, hσ, fun j k hj hk ↦ ?_, fun j k hj _ ↦ hyN _ hσ j k hj,
        fun e he heS ↦ absurd ((hSX e).mp heS) (Set.notMem_empty e), fun e he heS j hj ↦ ?_⟩
      · rw [vertexRel_x_iff_eq_of_r_eq_zero h huv hM hg hH N hN f hf hxy hα j k (hr0 N f j hj),
          vertexRel_x_iff_eq_of_r_eq_zero h huv hM hg hH N' hN' f' hf' hxy' hα' _ _
            (hr0 N' f' _ (hoffw j _ (hσ j) hj))]
        exact (ψ.vertexPerm W).injective.eq_iff.symm
      · exact (hyy _ hσ j _ hj).mpr (hinc e he j)
  obtain ⟨iD, hiDt, hiDe⟩ := exists_iso_sat W.prop hT ψ hψv hψe hD₁v hD₂v hD₁e hD₂e
    (by rw [hD₁u]; exact (hle N hN f hxy).1) (by rw [hD₂u]; exact (hle N' hN' f' hxy').1)
    (by rw [hD₁n]; exact (hle N hN f hxy).2) (by rw [hD₂n]; exact (hle N' hN' f' hxy').2)
    hD₁t' hD₂t'
    (fun j ↦ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩)
    (fun j ↦ 1 ≤ M₀.toDTMorphism.r ⟨⟨W, Quotient.mk _ ((f'.vertexPerm W).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩)
    (hsat N f) (hsat N' f') hQ σ₀ hσ₀w
    (fun j k hj hk ↦ by rw [hD₁u, hD₂u]; exact hσ₀u j k hj hk)
    (fun j k hj hk ↦ by rw [hD₁n, hD₂n]; exact hσ₀v j k hj hk)
    (fun e he heS j hj ↦ by rw [hD₂u]; exact hS₀u e he heS j hj)
    (fun e he heS j hj ↦ by rw [hD₂n]; exact hS₀v e he heS j hj)
    π hπw (fun j k hj hk ↦ by rw [hD₁u, hD₂u]; exact hπu j k hj hk)
    (fun j k hj hk ↦ by rw [hD₁n, hD₂n]; exact hπv j k hj hk) τ hτv hτe hτ₀ hmv
    (fun e he heS j hj ↦ by rw [hD₂u]; exact hSu e he ((hSX e).mp heS) j hj)
    (fun e he heS j hj ↦ by rw [hD₂n]; exact hSv e he (fun h' ↦ heS ((hSX e).mpr h')) j hj)
  exact CompatibleMember.sameBranchVia_of_normalForm hM hg hN f f' i₁ hi₁t hi₁s hi₁p i₂ hi₂t hi₂s
    hi₂p iD hiDt hiDe

end Match

section Abstract

variable {α β : Type*} {T : Graph α β} {d : ℕ}

/-- DV19, §6.7, Case {w2}: two shapes on a class `C₁ = [W, c]` and its image `C₂`, where each
relation `R` is `j ∼ k ↔ (G j ↔ G k)` for a predicate `G` carried by `ψ_p`, match by `π = ψ_p`
with no moves, once at each end the predicate is constant on `C₂` for the other edges there. -/
theorem match_psi {M₁ M₂ : GluingDatum T d} (ψ : M₁.Iso M₂)
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e)
    (W : V(T)) (c : Fin d) {Rx₁ Ry₁ Rx₂ Ry₂ : Setoid (Fin d)} (X : Set E(T)) (p : E(T))
    (hp : T.Inc p.val W.val) {Gx₁ Gy₁ Gx₂ Gy₂ : Fin d → Prop}
    (hx₁ : ∀ j k, M₁.vertexRel W c j → M₁.vertexRel W c k → (Rx₁ j k ↔ (Gx₁ j ↔ Gx₁ k)))
    (hy₁ : ∀ j k, M₁.vertexRel W c j → M₁.vertexRel W c k → (Ry₁ j k ↔ (Gy₁ j ↔ Gy₁ k)))
    (hx₂ : ∀ j k, M₂.vertexRel W (ψ.vertexPerm W c) j → M₂.vertexRel W (ψ.vertexPerm W c) k →
      (Rx₂ j k ↔ (Gx₂ j ↔ Gx₂ k)))
    (hy₂ : ∀ j k, M₂.vertexRel W (ψ.vertexPerm W c) j → M₂.vertexRel W (ψ.vertexPerm W c) k →
      (Ry₂ j k ↔ (Gy₂ j ↔ Gy₂ k)))
    (hGx : ∀ j, M₁.vertexRel W c j → (Gx₁ j ↔ Gx₂ (ψ.edgePerm p j)))
    (hGy : ∀ j, M₁.vertexRel W c j → (Gy₁ j ↔ Gy₂ (ψ.edgePerm p j)))
    (hXx : ∀ e : E(T), T.Inc e.val W.val → e ≠ p → e ∈ X → ∀ j k,
      M₂.vertexRel W (ψ.vertexPerm W c) j → M₂.vertexRel W (ψ.vertexPerm W c) k →
        (Gx₂ j ↔ Gx₂ k))
    (hXy : ∀ e : E(T), T.Inc e.val W.val → e ≠ p → e ∉ X → ∀ j k,
      M₂.vertexRel W (ψ.vertexPerm W c) j → M₂.vertexRel W (ψ.vertexPerm W c) k →
        (Gy₂ j ↔ Gy₂ k)) :
    ∃ π : Equiv.Perm (Fin d),
      (∀ j, M₁.vertexRel W c j → M₂.vertexRel W (ψ.vertexPerm W c) (π j)) ∧
      (∀ j k, M₁.vertexRel W c j → M₁.vertexRel W c k → (Rx₁ j k ↔ Rx₂ (π j) (π k))) ∧
      (∀ j k, M₁.vertexRel W c j → M₁.vertexRel W c k → (Ry₁ j k ↔ Ry₂ (π j) (π k))) ∧
      (∀ e : E(T), T.Inc e.val W.val → e ∈ X → ∀ j, M₁.vertexRel W c j →
        Rx₂ (π j) (ψ.edgePerm e j)) ∧
      (∀ e : E(T), T.Inc e.val W.val → e ∉ X → ∀ j, M₁.vertexRel W c j →
        Ry₂ (π j) (ψ.edgePerm e j)) := by
  have hψw : ∀ i j, M₁.vertexRel W i j ↔ M₂.vertexRel W (ψ.vertexPerm W i) (ψ.vertexPerm W j) :=
    fun i j ↦ by
      have := ψ.vertexRel_iff W i j
      rwa [hψv] at this
  have hinc : ∀ (e : E(T)), T.Inc e.val W.val → ∀ j,
      M₂.vertexRel W (ψ.vertexPerm W j) (ψ.edgePerm e j) :=
    fun e he j ↦ ψ.vertexRel_vertexPerm_edgePerm hψv hψe W e he j
  have hA : ∀ (e : E(T)), T.Inc e.val W.val → ∀ j, M₁.vertexRel W c j →
      M₂.vertexRel W (ψ.vertexPerm W c) (ψ.edgePerm e j) := fun e he j hj ↦
    (M₂.vertexRel W).iseqv.trans ((hψw c j).mp hj) (hinc e he j)
  refine ⟨ψ.edgePerm p, fun j hj ↦ hA p hp j hj, fun j k hj hk ↦ ?_, fun j k hj hk ↦ ?_,
    fun e he heX j hj ↦ ?_, fun e he heX j hj ↦ ?_⟩
  · rw [hx₁ j k hj hk, hx₂ _ _ (hA p hp j hj) (hA p hp k hk), hGx j hj, hGx k hk]
  · rw [hy₁ j k hj hk, hy₂ _ _ (hA p hp j hj) (hA p hp k hk), hGy j hj, hGy k hk]
  · by_cases hep : e = p
    · subst hep
      exact Rx₂.iseqv.refl _
    · exact (hx₂ _ _ (hA p hp j hj) (hA e he j hj)).mpr
        (hXx e he hep heX _ _ (hA p hp j hj) (hA e he j hj))
  · by_cases hep : e = p
    · subst hep
      exact Ry₂.iseqv.refl _
    · exact (hy₂ _ _ (hA p hp j hj) (hA e he j hj)).mpr
        (hXy e he hep heX _ _ (hA p hp j hj) (hA e he j hj))

end Abstract

section Classes

open W3

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

/-- DV19, §6.7, Case {w2}, the comparison of two members class by class: as
`members_unique_of_match`, with no moves, given for each class `[w₀, c]` with `r₀ ≥ 1` a
permutation `π_c` onto its image that carries the relations over the ends on it and keeps each
sheet with its image along the edges `e` at `w₀` over the end of `e`. The `π_c` are glued to one
permutation (`gluePerm`). -/
theorem members_unique_of_classes (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    {L : M.Labelling m m}
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {x' y' : V(N'.tree)}
    (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val) {X : Set E(T.contract {t.val})}
    (hα : N.side f x ∩ W4.edgesAt t u = X) (hα' : N'.side f' x' ∩ W4.edgesAt t u = X)
    {a : E(T.contract {t.val})}
    (haW : (T.contract {t.val}).Inc a.val (contractVertex {t.val} u).val)
    (hX : X = {a} ∨ X = ∅)
    (hpic : ∀ i : Fin d, 1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ →
      (∃ P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ m, N.HasPictureVia f _ P) ∧
      ∃ P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ m, N'.HasPictureVia f' _ P)
    (hcls : ∀ c, 1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm c)⟩,
        M₀.mem_vertexSet_graph _⟩ →
      ∃ π : Equiv.Perm (Fin d),
        (∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) c j →
          (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
            ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u) c) (π j)) ∧
        (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) c j →
          (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) c k →
          (N.datum.vertexRel x j k ↔ N'.datum.vertexRel x' (π j) (π k))) ∧
        (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) c j →
          (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) c k →
          (N.datum.vertexRel y j k ↔ N'.datum.vertexRel y' (π j) (π k))) ∧
        (∀ e : E(T.contract {t.val}),
          (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val → e ∈ X →
          ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) c j →
          N'.datum.vertexRel x' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j)) ∧
        (∀ e : E(T.contract {t.val}),
          (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val → e ∉ X →
          ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) c j →
          N'.datum.vertexRel y' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j))) :
    N.SameBranchVia f N' f' := by
  classical
  set W := contractVertex {t.val} u with hW
  set M₁ := N.limit.comap f.tree M₀.isTree with hM₁
  set M₂ := N'.limit.comap f'.tree M₀.isTree with hM₂
  obtain ⟨hψv, hψe, -, -⟩ := psi_facts f f'
  set ψ := f.toComap.symm.trans f'.toComap with hψ
  set Q₁ : Fin d → Prop := fun j ↦ 1 ≤ M₀.toDTMorphism.r ⟨⟨W,
        Quotient.mk _ ((f.vertexPerm W).symm j)⟩, M₀.mem_vertexSet_graph _⟩ with hQ₁
  have hψw : ∀ i j, M₁.vertexRel W i j ↔ M₂.vertexRel W (ψ.vertexPerm W i) (ψ.vertexPerm W j) :=
    fun i j ↦ by
      have := ψ.vertexRel_iff W i j
      rwa [hψv] at this
  -- `Q₁` is a union of classes
  have hQ : ∀ j k, M₁.vertexRel W j k → (Q₁ j ↔ Q₁ k) := fun j k hjk ↦ by
    have h0 : M₀.vertexRel W ((f.vertexPerm W).symm j) ((f.vertexPerm W).symm k) := by
      rw [f.vertexRel_iff W, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hjk
    have hv : (⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm j)⟩, M₀.mem_vertexSet_graph _⟩ :
        V(M₀.graph)) = ⟨⟨W, Quotient.mk _ ((f.vertexPerm W).symm k)⟩, M₀.mem_vertexSet_graph _⟩ :=
      Subtype.ext (congrArg (Sigma.mk W) (Quotient.sound h0))
    change 1 ≤ M₀.toDTMorphism.r _ ↔ 1 ≤ M₀.toDTMorphism.r _
    rw [hv]
  -- the relations over the ends lie below `∼w₀`
  have hle₁ : ∀ {z}, (z = x ∨ z = y) → ∀ {j k}, N.datum.vertexRel z j k → M₁.vertexRel W j k :=
    fun hz _ _ hjk ↦ vertexRel_le_of_end h huv hM hg N hN f hxy hz hjk
  have hle₂ : ∀ {z}, (z = x' ∨ z = y') → ∀ {j k}, N'.datum.vertexRel z j k →
      M₂.vertexRel W j k :=
    fun hz _ _ hjk ↦ vertexRel_le_of_end h huv hM hg N' hN' f' hxy' hz hjk
  -- the class representatives and their permutations
  set rep : Fin d → Fin d := fun j ↦ Quotient.out (Quotient.mk (M₁.vertexRel W) j)
  have hrep : ∀ j, M₁.vertexRel W (rep j) j := fun j ↦ Quotient.mk_out (s := M₁.vertexRel W) j
  have hrepeq : ∀ j k, M₁.vertexRel W j k → rep j = rep k := fun j k hjk ↦ by
    simp only [rep, Quotient.sound hjk]
  let σ : Fin d → Equiv.Perm (Fin d) := fun j ↦
    if hj : Q₁ (rep j) then Classical.choose (hcls (rep j) hj) else ψ.vertexPerm W
  have hσin : ∀ j (hj : Q₁ (rep j)), σ j = Classical.choose (hcls (rep j) hj) := fun j hj ↦ by
    simp only [σ, hj, ↓reduceDIte]
  have hσ : ∀ j k, M₂.vertexRel W (ψ.vertexPerm W j) (ψ.vertexPerm W k) → σ j = σ k :=
    fun j k hjk ↦ by
      simp only [σ, hrepeq j k ((hψw j k).mpr hjk)]
  have hcl : ∀ j, M₂.vertexRel W (ψ.vertexPerm W j) (σ j j) := fun j ↦ by
    by_cases hj : Q₁ (rep j)
    · rw [hσin j hj]
      exact (M₂.vertexRel W).iseqv.trans ((hψw _ _).mp ((M₁.vertexRel W).iseqv.symm (hrep j)))
        ((Classical.choose_spec (hcls (rep j) hj)).1 j (hrep j))
    · simp only [σ, hj, ↓reduceDIte]
      exact (M₂.vertexRel W).iseqv.refl _
  set π := gluePerm (M₂.vertexRel W) (ψ.vertexPerm W) σ hσ hcl
  have hπ : ∀ j (hj : Q₁ (rep j)), π j = Classical.choose (hcls (rep j) hj) j := fun j hj ↦ by
    rw [gluePerm_apply, hσin j hj]
  have hππ : ∀ j k (hj : Q₁ (rep j)), M₁.vertexRel W j k →
      π k = Classical.choose (hcls (rep j) hj) k := fun j k hj hjk ↦ by
    have hk : Q₁ (rep k) := hrepeq j k hjk ▸ hj
    rw [hπ k hk]
    have key : ∀ c c' (hc : Q₁ c) (hc' : Q₁ c'), c = c' →
        Classical.choose (hcls c hc) = Classical.choose (hcls c' hc') := by
      rintro c c' hc hc' rfl
      rfl
    rw [key _ _ hk hj (hrepeq j k hjk).symm]
  -- different classes stay apart on both sides
  have hsep : ∀ {R₁ : Setoid (Fin d)} {R₂ : Setoid (Fin d)},
      (∀ {j k}, R₁ j k → M₁.vertexRel W j k) →
      (∀ {j k}, R₂ j k → M₂.vertexRel W j k) → ∀ j k, ¬ M₁.vertexRel W j k →
        (R₁ j k ↔ R₂ (π j) (π k)) := fun h₁ h₂ j k hjk ↦
    iff_of_false (fun h' ↦ hjk (h₁ h')) fun h' ↦ hjk ((hψw j k).mpr
      ((M₂.vertexRel W).iseqv.trans (gluePerm_apply _ _ _ hσ hcl j ▸ hcl j)
        ((M₂.vertexRel W).iseqv.trans (h₂ h')
          ((M₂.vertexRel W).iseqv.symm (gluePerm_apply _ _ _ hσ hcl k ▸ hcl k)))))
  have hQrep : ∀ j, Q₁ j → Q₁ (rep j) := fun j hj ↦ (hQ _ _ (hrep j)).mpr hj
  refine members_unique_of_match h huv hM hg hH N N' hN hN' f hf f' hf' hxy hxy' hα hα' haW hX
    hpic π (fun _ ↦ 1) (fun j hj ↦ ?_) (fun j k hj hk ↦ ?_) (fun j k hj hk ↦ ?_)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun e he heX j hj ↦ ?_)
    (fun e he heX j hj ↦ ?_) (fun _ _ h ↦ absurd rfl h)
  · exact gluePerm_apply _ _ _ hσ hcl j ▸ hcl j
  · by_cases hjk : M₁.vertexRel W j k
    · have hj' := hQrep j hj
      rw [hπ j hj', hππ j k hj' hjk]
      exact (Classical.choose_spec (hcls (rep j) hj')).2.1 j k (hrep j)
        ((M₁.vertexRel W).iseqv.trans (hrep j) hjk)
    · exact hsep (hle₁ (.inl rfl)) (hle₂ (.inl rfl)) j k hjk
  · by_cases hjk : M₁.vertexRel W j k
    · have hj' := hQrep j hj
      rw [hπ j hj', hππ j k hj' hjk]
      exact (Classical.choose_spec (hcls (rep j) hj')).2.2.1 j k (hrep j)
        ((M₁.vertexRel W).iseqv.trans (hrep j) hjk)
    · exact hsep (hle₁ (.inr rfl)) (hle₂ (.inr rfl)) j k hjk
  · have hj' := hQrep j hj
    rw [hπ j hj', Equiv.Perm.one_apply]
    exact (Classical.choose_spec (hcls (rep j) hj')).2.2.2.1 e he heX j (hrep j)
  · have hj' := hQrep j hj
    rw [hπ j hj', Equiv.Perm.one_apply]
    exact (Classical.choose_spec (hcls (rep j) hj')).2.2.2.2 e he heX j (hrep j)

end Classes

section Abstract2

variable {α' β' : Type*} {T' : Graph α' β'} {d : ℕ}

/-- DV19, §6.7, Case {w2}: a permutation `π` from a class `C₁ = [W, c]` onto its image `C₂`
matches two shapes in which each relation is `j ∼ k ↔ (G j ↔ G k) ∧ (H j ↔ H k)`, once `π`
carries the predicates and keeps each sheet with its images `ψ_e(j)` over the end of `e`. -/
theorem match_of_iff {M₁ M₂ : GluingDatum T' d} (ψ : M₁.Iso M₂)
    (hψv : ∀ v, ψ.tree.vertexEquiv v = v) (hψe : ∀ e, ψ.tree.edgeEquiv e = e)
    (W : V(T')) (c : Fin d) {Rx₁ Ry₁ Rx₂ Ry₂ : Setoid (Fin d)} (X : Set E(T'))
    {Gx₁ Hx₁ Gy₁ Hy₁ Gx₂ Hx₂ Gy₂ Hy₂ : Fin d → Prop} (π : Equiv.Perm (Fin d))
    (hπ : ∀ j, M₁.vertexRel W c j → M₂.vertexRel W (ψ.vertexPerm W c) (π j))
    (hx₁ : ∀ j k, M₁.vertexRel W c j → M₁.vertexRel W c k →
      (Rx₁ j k ↔ (Gx₁ j ↔ Gx₁ k) ∧ (Hx₁ j ↔ Hx₁ k)))
    (hy₁ : ∀ j k, M₁.vertexRel W c j → M₁.vertexRel W c k →
      (Ry₁ j k ↔ (Gy₁ j ↔ Gy₁ k) ∧ (Hy₁ j ↔ Hy₁ k)))
    (hx₂ : ∀ j k, M₂.vertexRel W (ψ.vertexPerm W c) j → M₂.vertexRel W (ψ.vertexPerm W c) k →
      (Rx₂ j k ↔ (Gx₂ j ↔ Gx₂ k) ∧ (Hx₂ j ↔ Hx₂ k)))
    (hy₂ : ∀ j k, M₂.vertexRel W (ψ.vertexPerm W c) j → M₂.vertexRel W (ψ.vertexPerm W c) k →
      (Ry₂ j k ↔ (Gy₂ j ↔ Gy₂ k) ∧ (Hy₂ j ↔ Hy₂ k)))
    (hGx : ∀ j, M₁.vertexRel W c j → (Gx₁ j ↔ Gx₂ (π j)))
    (hHx : ∀ j, M₁.vertexRel W c j → (Hx₁ j ↔ Hx₂ (π j)))
    (hGy : ∀ j, M₁.vertexRel W c j → (Gy₁ j ↔ Gy₂ (π j)))
    (hHy : ∀ j, M₁.vertexRel W c j → (Hy₁ j ↔ Hy₂ (π j)))
    (hSx : ∀ e : E(T'), T'.Inc e.val W.val → e ∈ X → ∀ j, M₁.vertexRel W c j →
      (Gx₂ (π j) ↔ Gx₂ (ψ.edgePerm e j)) ∧ (Hx₂ (π j) ↔ Hx₂ (ψ.edgePerm e j)))
    (hSy : ∀ e : E(T'), T'.Inc e.val W.val → e ∉ X → ∀ j, M₁.vertexRel W c j →
      (Gy₂ (π j) ↔ Gy₂ (ψ.edgePerm e j)) ∧ (Hy₂ (π j) ↔ Hy₂ (ψ.edgePerm e j))) :
    (∀ j, M₁.vertexRel W c j → M₂.vertexRel W (ψ.vertexPerm W c) (π j)) ∧
      (∀ j k, M₁.vertexRel W c j → M₁.vertexRel W c k → (Rx₁ j k ↔ Rx₂ (π j) (π k))) ∧
      (∀ j k, M₁.vertexRel W c j → M₁.vertexRel W c k → (Ry₁ j k ↔ Ry₂ (π j) (π k))) ∧
      (∀ e : E(T'), T'.Inc e.val W.val → e ∈ X → ∀ j, M₁.vertexRel W c j →
        Rx₂ (π j) (ψ.edgePerm e j)) ∧
      (∀ e : E(T'), T'.Inc e.val W.val → e ∉ X → ∀ j, M₁.vertexRel W c j →
        Ry₂ (π j) (ψ.edgePerm e j)) := by
  have hψw : ∀ i j, M₁.vertexRel W i j ↔ M₂.vertexRel W (ψ.vertexPerm W i) (ψ.vertexPerm W j) :=
    fun i j ↦ by
      have := ψ.vertexRel_iff W i j
      rwa [hψv] at this
  have hA : ∀ (e : E(T')), T'.Inc e.val W.val → ∀ j, M₁.vertexRel W c j →
      M₂.vertexRel W (ψ.vertexPerm W c) (ψ.edgePerm e j) := fun e he j hj ↦
    (M₂.vertexRel W).iseqv.trans ((hψw c j).mp hj)
      (ψ.vertexRel_vertexPerm_edgePerm hψv hψe W e he j)
  refine ⟨hπ, fun j k hj hk ↦ ?_, fun j k hj hk ↦ ?_, fun e he heX j hj ↦ ?_,
    fun e he heX j hj ↦ ?_⟩
  · rw [hx₁ j k hj hk, hx₂ _ _ (hπ j hj) (hπ k hk), hGx j hj, hGx k hk, hHx j hj, hHx k hk]
  · rw [hy₁ j k hj hk, hy₂ _ _ (hπ j hj) (hπ k hk), hGy j hj, hGy k hk, hHy j hj, hHy k hk]
  · exact (hx₂ _ _ (hπ j hj) (hA e he j hj)).mpr (hSx e he heX j hj)
  · exact (hy₂ _ _ (hπ j hj) (hA e he j hj)).mpr (hSy e he heX j hj)

/-- A swap of two sheets that agree on a predicate keeps it. -/
theorem swap_apply_iff {P : Fin d → Prop} {a b : Fin d} (hab : P a ↔ P b) (j : Fin d) :
    P (Equiv.swap a b j) ↔ P j := by
  rcases eq_or_ne j a with rfl | h1
  · rw [Equiv.swap_apply_left]; exact hab.symm
  rcases eq_or_ne j b with rfl | h2
  · rw [Equiv.swap_apply_right]; exact hab
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

end Abstract2

section R1

open W3

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Distinct non-dangling edges `[p, j₁]`, `[p, j₂]` at `A₀`. -/
theorem ndEdges_ne_of_not_edgeRel {A₀ : Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)}
    {p : E(T.contract {t.val})} {j₁ j₂ : Fin d}
    {he₁ : (⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈ M₀.graph.ndEdges A₀}
    {he₂ : (⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈ M₀.graph.ndEdges A₀}
    (h12 : ¬ M₀.edgeRel p j₁ j₂) :
    (⟨_, he₁⟩ : M₀.graph.ndEdges A₀) ≠ ⟨_, he₂⟩ := fun h' ↦ h12 (by
  exact Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg (fun e : M₀.graph.ndEdges A₀ ↦
    e.val.val) h')).2))

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Non-dangling edges above distinct edges of `T₀`. -/
theorem ndEdges_ne_of_ne {A₀ : Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)}
    {p q : E(T.contract {t.val})} {j₁ j₃ : Fin d}
    {he₁ : (⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈ M₀.graph.ndEdges A₀}
    {he₃ : (⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈ M₀.graph.ndEdges A₀}
    (hpq : p ≠ q) : (⟨_, he₁⟩ : M₀.graph.ndEdges A₀) ≠ ⟨_, he₃⟩ := fun h' ↦
  hpq (congrArg (fun e : M₀.graph.ndEdges A₀ ↦ e.val.val.1) h')

/-- DV19, §6.7, Case {w2-r1-nd3} (L4087–4155), the relations of a member on the class `A` of
`f(A₀)`, `r₀(A₀) = 1`, `Neigh_nd(A₀) = {[p, j₁], [p, j₂], [q, j₃]}`: with one picture edge both
are whole; with two, the relation over the end with `p` has the classes `E₁`, `E₂` and the other is
whole. -/
theorem R1.Nd3.rel (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (i₀ : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩
      = 1)
    (hnd : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)), ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    {p q : E(T.contract {t.val})} {j₁ j₂ j₃ : Fin d}
    (he₁ : (⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (he₂ : (⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (he₃ : (⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (h12 : ¬ M₀.edgeRel p j₁ j₂) (hpq : p ≠ q)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val)
    {P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ m}
      (hP : N.HasPictureVia f _ P) :
    (P.length = 1 ∧ ∀ z, (z = x ∨ z = y) →
      ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k → N.datum.vertexRel z j k) ∨
    (P.length = 2 ∧ ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel x j k ↔ (p ∈ N.side f x →
        (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) j ↔
        N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) k))) ∧
      (N.datum.vertexRel y j k ↔ (p ∉ N.side f x →
        (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) j ↔
        N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) k)))) := by
  classical
  have h12' := ndEdges_ne_of_not_edgeRel (he₁ := he₁) (he₂ := he₂) h12
  have h13' := ndEdges_ne_of_ne (he₁ := he₁) (he₃ := he₃) hpq
  have h23' := ndEdges_ne_of_ne (he₁ := he₂) (he₃ := he₃) hpq
  obtain ⟨y', B, e₀, gl, hxy', hgdef, hatt, -, -, hends, hBr, -, hside, -, hcase⟩ :=
    R1.Nd3.struct h huv hM hg hw _ rfl hr hnd ℓ hℓ ⟨_, he₁⟩ ⟨_, he₂⟩ ⟨_, he₃⟩
      ⟨h12', h13', h23'⟩ ⟨rfl, hpq⟩ N hN f hf x hxy.inc_left hP
  have hyy : y' = y := Subtype.ext (hxy'.right_unique hxy)
  rw [hyy] at hends
  have hsizes := R1.nd3_sizes h hM hg _ hr hnd ⟨_, he₁⟩ ⟨_, he₂⟩ ⟨_, he₃⟩ ⟨h12', h13', h23'⟩
    ⟨rfl, hpq⟩
  have hgl : ∀ (ε : M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))) (s : E(T.contract {t.val})) (js :
          Fin d),
      ε.val.val = ⟨s, Quotient.mk _ js⟩ → N.datum.graph.Inc
        ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s js)⟩
        (B (P.attach ε)).val := fun ε s js hε ↦ by
    have := hatt ε
    rw [hgdef, Iso.toGraphIso_edgeEquiv_apply, hε] at this
    exact this
  have hxney : x ≠ y := fun h' ↦ hxy.ne (congrArg Subtype.val h')
  have hsx : p ∈ N.side f x ↔ (B (P.attach ⟨_, he₁⟩)).val.1 = x := hside ⟨_, he₁⟩
  have hsy : p ∉ N.side f x ↔ (B (P.attach ⟨_, he₁⟩)).val.1 = y := by
    rw [hsx]
    exact ⟨fun h' ↦ (hends _).resolve_left h', fun h' h'' ↦ hxney (h''.symm.trans h')⟩
  rcases hcase with ⟨hl1, h12a, -, hz13, -, -, hk3, -⟩ |
    ⟨hl2, -, h12a, h13a, h23a, hz12, hz13, -, -, -, hk3, hk1, hk2, -⟩
  · refine .inl ⟨hl1, fun z hz j k hjA hkA ↦ ?_⟩
    have hi₂ := hgl ⟨_, he₂⟩ p j₂ rfl
    rw [← h12a] at hi₂
    exact R1.Nd3.shape_a h huv hM hg N hN f hxy i₀ hBr hends (M₀.mem_edgeSet_graph' _)
      (M₀.mem_edgeSet_graph' _) h12 (hgl ⟨_, he₁⟩ p j₁ rfl) hi₂ hz13 (hk3.trans hsizes.2.symm)
      hsizes.1 hz hjA hkA
  · have hv : ∀ a b : Fin (P.length + 1), a ≠ b → a.val ≠ b.val := fun a b hab h' ↦
      hab (Fin.ext h')
    have hcov : ∀ κ : Fin (P.length + 1), κ = P.attach ⟨_, he₁⟩ ∨ κ = P.attach ⟨_, he₂⟩ ∨
        κ = P.attach ⟨_, he₃⟩ := fun κ ↦ by
      have h1 := hv _ _ h12a
      have h2 := hv _ _ h13a
      have h3 := hv _ _ h23a
      have h4 := κ.isLt
      have h5 := (P.attach ⟨_, he₁⟩).isLt
      have h6 := (P.attach ⟨_, he₂⟩).isLt
      have h7 := (P.attach ⟨_, he₃⟩).isLt
      rcases (by omega : κ.val = (P.attach ⟨_, he₁⟩).val ∨ κ.val = (P.attach ⟨_, he₂⟩).val ∨
        κ.val = (P.attach ⟨_, he₃⟩).val) with h' | h' | h'
      exacts [.inl (Fin.ext h'), .inr (.inl (Fin.ext h')), .inr (.inr (Fin.ext h'))]
    refine .inr ⟨hl2, fun j k hjA hkA ↦ ⟨?_, ?_⟩⟩
    · rw [R1.Nd3.shape_b h huv hM hg N hN f hxy i₀ hBr hends (M₀.mem_edgeSet_graph' _)
        (M₀.mem_edgeSet_graph' _) h12 hcov (hgl ⟨_, he₁⟩ p j₁ rfl) (hgl ⟨_, he₂⟩ p j₂ rfl) hz12
        hz13 hk1 hk2 (hk3.trans hsizes.2.symm) hsizes.1 (.inl rfl) hjA hkA, hsx]
    · rw [R1.Nd3.shape_b h huv hM hg N hN f hxy i₀ hBr hends (M₀.mem_edgeSet_graph' _)
        (M₀.mem_edgeSet_graph' _) h12 hcov (hgl ⟨_, he₁⟩ p j₁ rfl) (hgl ⟨_, he₂⟩ p j₂ rfl) hz12
        hz13 hk1 hk2 (hk3.trans hsizes.2.symm) hsizes.1 (.inr rfl) hjA hkA, hsy]

/-- DV19, §6.7, Case {w2-r1-nd2} (L4159–4226), the relations of a member on the class `A` of
`f(A₀)`, `r₀(A₀) = 1`, `Neigh_nd(A₀) = {[p, j₂], [q, j₃]}`, `k₃ = k₂ + 1`: with the picture edge of
size `k₂` the relation over the end with `p` has the classes `E₂` and `A ∖ E₂` and the other is
whole; with the edge of size `k₂ + 1` both are whole. -/
theorem R1.Nd2.rel (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (i₀ : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩
      = 1)
    (hnd : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 2)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)), ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    {p q : E(T.contract {t.val})} {j₂ j₃ : Fin d}
    (he₂ : (⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (he₃ : (⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (hpq : p ≠ q)
    (hk : M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ =
      M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ + 1)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val)
    {P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ m}
      (hP : N.HasPictureVia f _ P) :
    (P.edgeData = {(M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩,
        ℓ ⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩)} ∧
      ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel x j k ↔ (p ∈ N.side f x →
        (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j ↔
        N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k))) ∧
      (N.datum.vertexRel y j k ↔ (p ∉ N.side f x →
        (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j ↔
        N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k)))) ∨
    (P.edgeData = {(M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ + 1,
        ℓ ⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩)} ∧
      ∀ z, (z = x ∨ z = y) →
        ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k → N.datum.vertexRel z j k) := by
  classical
  obtain ⟨y', B, e₀, gl, hxy', hgdef, hatt, -, -, hends, hBr, -, hside, -, hl1, h23a, hz23,
      hcase⟩ :=
    R1.Nd2.struct h huv hM hg hw _ rfl hr hnd ℓ hℓ ⟨_, he₂⟩ ⟨_, he₃⟩ hpq hk N hN f hf x
      hxy.inc_left hP
  have hyy : y' = y := Subtype.ext (hxy'.right_unique hxy)
  rw [hyy] at hends
  obtain ⟨-, hA3, -⟩ := R1.nd2_sizes h hM hg _ hr hnd ⟨_, he₂⟩ ⟨_, he₃⟩
    (ndEdges_ne_of_ne (he₁ := he₂) (he₃ := he₃) hpq) (by dsimp only; rw [hk]; omega)
  have hgl : ∀ (ε : M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))) (s : E(T.contract {t.val})) (js :
          Fin d),
      ε.val.val = ⟨s, Quotient.mk _ js⟩ → N.datum.graph.Inc
        ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s js)⟩
        (B (P.attach ε)).val := fun ε s js hε ↦ by
    have := hatt ε
    rw [hgdef, Iso.toGraphIso_edgeEquiv_apply, hε] at this
    exact this
  have hxney : x ≠ y := fun h' ↦ hxy.ne (congrArg Subtype.val h')
  have hsx : p ∈ N.side f x ↔ (B (P.attach ⟨_, he₂⟩)).val.1 = x := hside ⟨_, he₂⟩
  have hsy : p ∉ N.side f x ↔ (B (P.attach ⟨_, he₂⟩)).val.1 = y := by
    rw [hsx]
    exact ⟨fun h' ↦ (hends _).resolve_left h', fun h' h'' ↦ hxney (h''.symm.trans h')⟩
  have hcov : ∀ κ : Fin (P.length + 1), κ = P.attach ⟨_, he₂⟩ ∨ κ = P.attach ⟨_, he₃⟩ :=
    fun κ ↦ by
      have h1 : (P.attach ⟨_, he₂⟩).val ≠ (P.attach ⟨_, he₃⟩).val := fun h' ↦ h23a (Fin.ext h')
      have h4 := κ.isLt
      have h5 := (P.attach ⟨_, he₂⟩).isLt
      have h6 := (P.attach ⟨_, he₃⟩).isLt
      rcases (by omega : κ.val = (P.attach ⟨_, he₂⟩).val ∨ κ.val = (P.attach ⟨_, he₃⟩).val)
        with h' | h'
      exacts [.inl (Fin.ext h'), .inr (Fin.ext h')]
  rcases hcase with ⟨-, -, -, hk2, hk3, -, hD⟩ | ⟨-, -, -, hk2, hk3, -, hD⟩
  · refine .inl ⟨hD, fun j k hjA hkA ↦ ⟨?_, ?_⟩⟩
    · rw [R1.Nd2.shape_i h huv hM hg N hN f hxy i₀ hBr hends (M₀.mem_edgeSet_graph' _) hcov
        (hgl ⟨_, he₂⟩ p j₂ rfl) hz23 hk2 (hk3.trans hA3.symm) (by rw [hA3, hk]) (.inl rfl) hjA hkA,
        hsx]
    · rw [R1.Nd2.shape_i h huv hM hg N hN f hxy i₀ hBr hends (M₀.mem_edgeSet_graph' _) hcov
        (hgl ⟨_, he₂⟩ p j₂ rfl) hz23 hk2 (hk3.trans hA3.symm) (by rw [hA3, hk]) (.inr rfl) hjA hkA,
        hsy]
  · refine .inr ⟨hD, fun z hz j k hjA hkA ↦ ?_⟩
    exact vertexRel_of_index_eq_of_index_eq h huv hM hg N hN f hxy i₀ hBr hends hz23
      (by rw [hk2, hA3, hk]) (hk3.trans hA3.symm) hz hjA hkA


omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- `(c → (a ↔ b)) ↔ ((c → a) ↔ (c → b))`. -/
theorem imp_iff_iff_imp {a b c : Prop} : (c → (a ↔ b)) ↔ ((c → a) ↔ (c → b)) := by
  by_cases hc : c <;> simp [hc]

omit [T.Loopless] [Fintype E(T)] in
/-- A side `X` with one of the two edges `p ≠ e` at `w₀`: if `e ∉ X` then `p ∈ X`, and if
`e ∈ X` then `p ∉ X`. -/
theorem mem_iff_not_mem_of_ncard [Finite E(T)] {X : Set E(T.contract {t.val})}
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (hX : X ⊆ W4.edgesAt t u)
    (h1 : X.ncard = 1) {p e : E(T.contract {t.val})} (hp : p ∈ W4.edgesAt t u)
    (he : e ∈ W4.edgesAt t u) (hpe : e ≠ p) : p ∈ X ↔ e ∉ X := by
  obtain ⟨r, rfl⟩ := Set.ncard_eq_one.mp h1
  have hE : W4.edgesAt t u = {p, e} := (Set.eq_of_subset_of_ncard_le
    (by rintro _ (rfl | rfl); exacts [hp, he])
    (by rw [Set.ncard_pair hpe.symm, W3.ncard_edgesAt, hw]) (Set.toFinite _)).symm
  have hr : r = p ∨ r = e := by
    have := hX (Set.mem_singleton r)
    rwa [hE] at this
  simp only [Set.mem_singleton_iff]
  rcases hr with rfl | rfl
  · exact ⟨fun _ h' ↦ hpe h', fun _ ↦ rfl⟩
  · exact ⟨fun h' ↦ absurd h'.symm hpe, fun h' ↦ absurd rfl h'⟩

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- DV19, §6.7, Case {w2}: on the class of `A₀ = [w₀, i₀]`, two shapes whose relations over both
ends are whole match by `ψ_p` for any edge `p` at `w₀` (`match_psi`). -/
theorem class_match_whole {L : M.Labelling m m} {N N' : CompatibleMember L M₀} (f : M₀.Iso N.limit)
    (f' : M₀.Iso N'.limit) (i₀ : Fin d) {x y : V(N.tree)} {x' y' : V(N'.tree)}
    {X : Set E(T.contract {t.val})} {p : E(T.contract {t.val})} (hp : p ∈ W4.edgesAt t u)
    (h₁ : ∀ z, (z = x ∨ z = y) →
      ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) k → N.datum.vertexRel z j k)
    (h₂ : ∀ z, (z = x' ∨ z = y') →
      ∀ j k, N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) j →
      N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) k → N'.datum.vertexRel z j k) :
    ∃ π : Equiv.Perm (Fin d),
      (∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u) (f.vertexPerm
            (contractVertex {t.val} u) i₀)) (π j)) ∧
      (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
          (contractVertex {t.val} u) i₀) k →
        (N.datum.vertexRel x j k ↔ N'.datum.vertexRel x' (π j) (π k))) ∧
      (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
          (contractVertex {t.val} u) i₀) k →
        (N.datum.vertexRel y j k ↔ N'.datum.vertexRel y' (π j) (π k))) ∧
      (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val →
        e ∈ X → ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
        N'.datum.vertexRel x' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j)) ∧
      (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val →
        e ∉ X → ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
        N'.datum.vertexRel y' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j)) := by
  obtain ⟨hψv, hψe, hψvp, -⟩ := psi_facts f f'
  have hc₂ := hψvp (contractVertex {t.val} u) i₀
  refine match_psi (f.toComap.symm.trans f'.toComap) hψv hψe (contractVertex {t.val} u)
    (f.vertexPerm (contractVertex {t.val} u) i₀) X p hp
    (Gx₁ := fun _ ↦ True) (Gy₁ := fun _ ↦ True) (Gx₂ := fun _ ↦ True) (Gy₂ := fun _ ↦ True)
    (fun j k hj hk ↦ iff_of_true (h₁ x (.inl rfl) j k hj hk) Iff.rfl)
    (fun j k hj hk ↦ iff_of_true (h₁ y (.inr rfl) j k hj hk) Iff.rfl)
    (fun j k hj hk ↦ by
      rw [hc₂] at hj hk
      exact iff_of_true (h₂ x' (.inl rfl) j k hj hk) Iff.rfl)
    (fun j k hj hk ↦ by
      rw [hc₂] at hj hk
      exact iff_of_true (h₂ y' (.inr rfl) j k hj hk) Iff.rfl)
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ _ _ _ _ _ _ ↦ Iff.rfl)
    (fun _ _ _ _ _ _ _ _ ↦ Iff.rfl)

omit [T.Loopless] [Fintype E(T)] in
/-- DV19, §6.7, Case {w2} (`T₂`, one edge of the two at `w₀` on each side): on the class of
`A₀ = [w₀, i₀]`, two shapes `j ∼ k ↔ (E j ↔ E k)` over the end with `p`, whole over the other,
with `E`, `E'` carried by `ψ_p`, match by `ψ_p` (`match_psi`). -/
theorem class_match_S2 [Finite E(T)]
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {L : M.Labelling m m} {N N' : CompatibleMember L M₀} (f : M₀.Iso N.limit)
    (f' : M₀.Iso N'.limit) (i₀ : Fin d) {x y : V(N.tree)} {x' y' : V(N'.tree)}
    {X : Set E(T.contract {t.val})}
    (hα : N.side f x ∩ W4.edgesAt t u = X) (hα' : N'.side f' x' ∩ W4.edgesAt t u = X)
    (hX1 : X.ncard = 1) {p : E(T.contract {t.val})} (hp : p ∈ W4.edgesAt t u)
    {E₁ E₂ : Fin d → Prop} (hE : ∀ j, E₁ j ↔ E₂ ((f.toComap.symm.trans f'.toComap).edgePerm p j))
    (h₁ : ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
            N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel x j k ↔ (p ∈ N.side f x → (E₁ j ↔ E₁ k))) ∧
      (N.datum.vertexRel y j k ↔ (p ∉ N.side f x → (E₁ j ↔ E₁ k))))
    (h₂ : ∀ j k, N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) j →
            N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N'.datum.vertexRel x' j k ↔ (p ∈ N'.side f' x' → (E₂ j ↔ E₂ k))) ∧
      (N'.datum.vertexRel y' j k ↔ (p ∉ N'.side f' x' → (E₂ j ↔ E₂ k)))) :
    ∃ π : Equiv.Perm (Fin d),
      (∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u) (f.vertexPerm
            (contractVertex {t.val} u) i₀)) (π j)) ∧
      (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
          (contractVertex {t.val} u) i₀) k →
        (N.datum.vertexRel x j k ↔ N'.datum.vertexRel x' (π j) (π k))) ∧
      (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
          (contractVertex {t.val} u) i₀) k →
        (N.datum.vertexRel y j k ↔ N'.datum.vertexRel y' (π j) (π k))) ∧
      (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val →
        e ∈ X → ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
        N'.datum.vertexRel x' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j)) ∧
      (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val →
        e ∉ X → ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
        N'.datum.vertexRel y' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j)) := by
  obtain ⟨hψv, hψe, hψvp, -⟩ := psi_facts f f'
  have hc₂ := hψvp (contractVertex {t.val} u) i₀
  have hXW : X ⊆ W4.edgesAt t u := hα ▸ Set.inter_subset_right
  have hsd : p ∈ N.side f x ↔ p ∈ X := by
    rw [← hα]; exact ⟨fun h' ↦ ⟨h', hp⟩, fun h' ↦ h'.1⟩
  have hsd' : p ∈ N'.side f' x' ↔ p ∈ X := by
    rw [← hα']; exact ⟨fun h' ↦ ⟨h', hp⟩, fun h' ↦ h'.1⟩
  refine match_psi (f.toComap.symm.trans f'.toComap) hψv hψe (contractVertex {t.val} u)
    (f.vertexPerm (contractVertex {t.val} u) i₀) X p hp
    (Gx₁ := fun j ↦ p ∈ X → E₁ j) (Gy₁ := fun j ↦ p ∉ X → E₁ j)
    (Gx₂ := fun j ↦ p ∈ X → E₂ j) (Gy₂ := fun j ↦ p ∉ X → E₂ j)
    (fun j k hj hk ↦ by rw [(h₁ j k hj hk).1, hsd]; exact imp_iff_iff_imp)
    (fun j k hj hk ↦ by rw [(h₁ j k hj hk).2, hsd]; exact imp_iff_iff_imp)
    (fun j k hj hk ↦ by
      rw [hc₂] at hj hk
      rw [(h₂ j k hj hk).1, hsd']; exact imp_iff_iff_imp)
    (fun j k hj hk ↦ by
      rw [hc₂] at hj hk
      rw [(h₂ j k hj hk).2, hsd']; exact imp_iff_iff_imp)
    (fun j _ ↦ imp_congr_right fun _ ↦ hE j) (fun j _ ↦ imp_congr_right fun _ ↦ hE j)
    (fun e he hep heX j k _ _ ↦ ?_) (fun e he hep heX j k _ _ ↦ ?_)
  · have : p ∉ X := fun hpX ↦ (mem_iff_not_mem_of_ncard hw hXW hX1 hp he hep).mp hpX heX
    simp only [this, IsEmpty.forall_iff]
  · have : p ∈ X := (mem_iff_not_mem_of_ncard hw hXW hX1 hp he hep).mpr heX
    simp only [this, not_true_eq_false, IsEmpty.forall_iff]

/-- DV19, §6.7, Case {w2-r1} (U, L4085–4238): two members with the same side `X` at the ends
`x`, `x'`, whose pictures at a vertex `A₀ = [w₀, i₀]` with `r₀(A₀) = 1` have the same `edgeData`,
match on the class of `A₀` by `π = ψ_p`, with no moves (`match_psi`; `R1.Nd3.rel`,
`R1.Nd2.rel`). -/
theorem R1.class_match (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (i₀ : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩
      = 1)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)), ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {x' y' : V(N'.tree)}
    (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val) {X : Set E(T.contract {t.val})}
    (hα : N.side f x ∩ W4.edgesAt t u = X) (hα' : N'.side f' x' ∩ W4.edgesAt t u = X)
    {P P' : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩
      m} (hP : N.HasPictureVia f _ P)
    (hP' : N'.HasPictureVia f' _ P') (hD : P.edgeData = P'.edgeData) :
    ∃ π : Equiv.Perm (Fin d),
      (∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u) (f.vertexPerm
            (contractVertex {t.val} u) i₀)) (π j)) ∧
      (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
          (contractVertex {t.val} u) i₀) k →
        (N.datum.vertexRel x j k ↔ N'.datum.vertexRel x' (π j) (π k))) ∧
      (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
          (contractVertex {t.val} u) i₀) k →
        (N.datum.vertexRel y j k ↔ N'.datum.vertexRel y' (π j) (π k))) ∧
      (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val →
        e ∈ X →
        ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
          (contractVertex {t.val} u) i₀) j →
        N'.datum.vertexRel x' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j)) ∧
      (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val →
        e ∉ X →
        ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
          (contractVertex {t.val} u) i₀) j →
        N'.datum.vertexRel y' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j)) := by
  classical
  obtain ⟨-, hψe, -, hψep⟩ := psi_facts f f'
  have hX1 : X.ncard = 1 := hα ▸
    R1.ncard_side_eq_one h huv hM hg hH hw _ rfl hr ℓ hℓ N hN f hf x hxy.inc_left hP
  -- the transport of an edge class by `ψ_p`
  have hEψ : ∀ (s : E(T.contract {t.val})) (js j : Fin d),
      N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) j ↔
        N'.limit.edgeRel (f'.tree.edgeEquiv s) (f'.edgePerm s js)
          ((f.toComap.symm.trans f'.toComap).edgePerm s j) := fun s js j ↦ by
    have := (f.toComap.symm.trans f'.toComap).edgeRel_iff s (f.edgePerm s js) j
    rw [hψe, hψep] at this
    exact this
  have hgW : ∀ {s : E(T.contract {t.val})} {js : Fin d}
      (hs : (⟨⟨s, Quotient.mk _ js⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
        M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))), s ∈ W4.edgesAt t u :=
    fun hs ↦ (M₀.graph_inc.mp hs.1).1
  have hlen : P.length = P'.length := by
    have := congrArg Multiset.card hD
    simpa [LocalPicture.edgeData] using this
  rcases R1.exists_edges h huv hM hg hH hw _ rfl hr with ⟨hnd, e₁, e₂, e₃, he, hφ⟩ |
    ⟨hnd, e₂, e₃, hφ, hk⟩
  · -- Case {w2-r1-nd3}
    obtain ⟨⟨⟨p, c₁⟩, hm₁⟩, he₁⟩ := e₁
    obtain ⟨j₁, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨⟨⟨p₂, c₂⟩, hm₂⟩, he₂⟩ := e₂
    obtain ⟨j₂, rfl⟩ := Quotient.exists_rep c₂
    obtain ⟨⟨⟨q, c₃⟩, hm₃⟩, he₃⟩ := e₃
    obtain ⟨j₃, rfl⟩ := Quotient.exists_rep c₃
    obtain ⟨h12, -, -⟩ := he
    obtain ⟨hp12, hpq⟩ := hφ
    change p = p₂ at hp12
    subst hp12
    change p ≠ q at hpq
    have h12' : ¬ M₀.edgeRel p j₁ j₂ := fun h' ↦ h12 (Subtype.ext (Subtype.ext
      (congrArg (Sigma.mk p) (Quotient.sound h'))))
    rcases R1.Nd3.rel h huv hM hg hw i₀ hr hnd ℓ hℓ he₁ he₂ he₃ h12' hpq N hN f hf hxy hP with
      ⟨hl, hW₁⟩ | ⟨hl, hS₁⟩ <;>
    rcases R1.Nd3.rel h huv hM hg hw i₀ hr hnd ℓ hℓ he₁ he₂ he₃ h12' hpq N' hN' f' hf' hxy'
      hP' with ⟨hl', hW₂⟩ | ⟨hl', hS₂⟩
    · exact class_match_whole f f' i₀ (hgW he₁) hW₁ hW₂
    · omega
    · omega
    · exact class_match_S2 hw f f' i₀ hα hα' hX1 (hgW he₁) (hEψ p j₁) hS₁ hS₂
  · -- Case {w2-r1-nd2}
    obtain ⟨⟨⟨p, c₂⟩, hm₂⟩, he₂⟩ := e₂
    obtain ⟨j₂, rfl⟩ := Quotient.exists_rep c₂
    obtain ⟨⟨⟨q, c₃⟩, hm₃⟩, he₃⟩ := e₃
    obtain ⟨j₃, rfl⟩ := Quotient.exists_rep c₃
    change p ≠ q at hφ
    have hne : ∀ {a : ℕ} {l : Fin m}, ({(a + 1, l)} : Multiset (ℕ × Fin m)) ≠ {(a, l)} :=
      fun h' ↦ by
        have := (Prod.mk.inj (Multiset.singleton_inj.mp h')).1
        omega
    rcases R1.Nd2.rel h huv hM hg hw i₀ hr hnd ℓ hℓ he₂ he₃ hφ hk N hN f hf hxy hP with
      ⟨hD₁, hS₁⟩ | ⟨hD₁, hW₁⟩ <;>
    rcases R1.Nd2.rel h huv hM hg hw i₀ hr hnd ℓ hℓ he₂ he₃ hφ hk N' hN' f' hf' hxy' hP' with
      ⟨hD₂, hS₂⟩ | ⟨hD₂, hW₂⟩
    · exact class_match_S2 hw f f' i₀ hα hα' hX1 (hgW he₂) (hEψ p j₂) hS₁ hS₂
    · exact absurd (hD₂.symm.trans (hD.symm.trans hD₁)) hne
    · exact absurd (hD₁.symm.trans (hD.trans hD₂)) hne
    · exact class_match_whole f f' i₀ (hgW he₂) hW₁ hW₂

omit [T.Loopless] [Fintype E(T)] in
/-- On `T₂`, a vertex `V₁` of a member met by the edge above `p` lies over `x` iff `p` is on the
side of `x`, given a vertex `V₃` met by the edge above the other edge `q` at `w₀` over the other
end. -/
theorem fst_eq_iff_mem_side [Finite E(T)]
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {L : M.Labelling m m} {N : CompatibleMember L M₀} (f : M₀.Iso N.limit) {x y : V(N.tree)}
    {p q : E(T.contract {t.val})} (hp : p ∈ W4.edgesAt t u) (hq : q ∈ W4.edgesAt t u)
    (hpq : q ≠ p) (hX1 : (N.side f x ∩ W4.edgesAt t u).ncard = 1) {V₁ V₃ : V(N.datum.graph)}
    (h₁ : V₁.val.1 = x ∨ V₁.val.1 = y) (h₃ : V₃.val.1 = x ∨ V₃.val.1 = y)
    (h₁₃ : V₁.val.1 ≠ V₃.val.1)
    {c₁ : Quotient (N.datum.edgeRel (ofContractEdge (f.tree.edgeEquiv p)))}
    {c₃' : Quotient (N.datum.edgeRel (ofContractEdge (f.tree.edgeEquiv q)))}
    (hi₁ : N.datum.graph.Inc ⟨ofContractEdge (f.tree.edgeEquiv p), c₁⟩ V₁.val)
    (hi₃ : N.datum.graph.Inc ⟨ofContractEdge (f.tree.edgeEquiv q), c₃'⟩ V₃.val) :
    V₁.val.1 = x ↔ p ∈ N.side f x := by
  have hside : ∀ {s : E(T.contract {t.val})} {c} {V : V(N.datum.graph)},
      N.datum.graph.Inc ⟨ofContractEdge (f.tree.edgeEquiv s), c⟩ V.val → s ∈ N.side f V.val.1 :=
    fun hi ↦ (N.datum.graph_inc.mp hi).1
  have hm := mem_iff_not_mem_of_ncard hw Set.inter_subset_right hX1 hp hq hpq
  constructor
  · intro h'
    have := hside hi₁
    rwa [h'] at this
  · intro hpS
    rcases h₁ with h' | h'
    · exact h'
    · have h3x : V₃.val.1 = x := h₃.resolve_right fun h'' ↦ h₁₃ (h'.trans h''.symm)
      have := hside hi₃
      rw [h3x] at this
      exact absurd ⟨this, hq⟩ (hm.mp ⟨hpS, hp⟩)

/-- DV19, §6.7, Case {w2-r2-nd3} (L3599–3760), the relations of a member on the class `A` of
`f(A₀)`, `r₀(A₀) = 2`, `Neigh_nd(A₀) = {[p, j₁], [p, j₂], [q, j₃]}`, in one of the positions
Base I (with `ε = e₁` or `e₂`), II.1, II.2, II.2' (`R2.nd3_struct`, `R2.baseI_rel`, `R2.ii1_rel`,
`R2.ii2_rel`), with the parts of the position (attach partition, length, `edgesAt`) that tell them
apart. -/
theorem R2.Nd3.rel (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (i₀ : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩
      = 2)
    (hnd : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)), ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    {p q : E(T.contract {t.val})} {j₁ j₂ j₃ : Fin d}
    (he₁ : (⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (he₂ : (⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (he₃ : (⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (h12 : ¬ M₀.edgeRel p j₁ j₂) (hpq : p ≠ q)
    (hcard : (M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ + 1 =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ ∧
        M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ =
          M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ + M₀.edgeIndex ⟨⟨p,
            Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩) ∨
      (M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ =
        M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ ∧
          M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ =
            M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ + M₀.edgeIndex ⟨⟨p,
              Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ + 1))
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val)
    {P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ m}
      (hP : N.HasPictureVia f _ P) :
    -- Base I, `ε = e₁`
    (P.attach ⟨_, he₂⟩ = P.attach ⟨_, he₃⟩ ∧ P.attach ⟨_, he₁⟩ ≠ P.attach ⟨_, he₃⟩ ∧
      (N.side f x ∩ W4.edgesAt t u = ∅ ∨ N.side f x ∩ W4.edgesAt t u = W4.edgesAt t u) ∧
        (∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) l →
          (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) l ↔
            ¬ N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l)) ∧
        ∃ zℓ zo : V(N.tree), ((N.side f x ∩ W4.edgesAt t u = ∅ ∧ zℓ = x ∧ zo = y) ∨
          (N.side f x ∩ W4.edgesAt t u = W4.edgesAt t u ∧ zℓ = y ∧ zo = x)) ∧
        (∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
          N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
          (N.datum.vertexRel zo j k ↔ (N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j ↔
            N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) k))) ∧
        ∃ α, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) α ∧
          N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) α ∧
            ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
          N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
          (N.datum.vertexRel zℓ j k ↔ j = k ∨
            ((N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) j ∨ j = α) ∧
              (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) k ∨ k = α)))) ∨
    -- Base I, `ε = e₂`
    (P.attach ⟨_, he₁⟩ = P.attach ⟨_, he₃⟩ ∧ P.attach ⟨_, he₂⟩ ≠ P.attach ⟨_, he₃⟩ ∧
      (N.side f x ∩ W4.edgesAt t u = ∅ ∨ N.side f x ∩ W4.edgesAt t u = W4.edgesAt t u) ∧
        (∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) l →
          (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l ↔
            ¬ N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l)) ∧
        ∃ zℓ zo : V(N.tree), ((N.side f x ∩ W4.edgesAt t u = ∅ ∧ zℓ = x ∧ zo = y) ∨
          (N.side f x ∩ W4.edgesAt t u = W4.edgesAt t u ∧ zℓ = y ∧ zo = x)) ∧
        (∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
          N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
          (N.datum.vertexRel zo j k ↔ (N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j ↔
            N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) k))) ∧
        ∃ α, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) α ∧
          N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) α ∧
            ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
          N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
          (N.datum.vertexRel zℓ j k ↔ j = k ∨
            ((N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j ∨ j = α) ∧
              (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k ∨ k = α)))) ∨
    -- II.1
    ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧ P.length = 1 ∧
      (M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ + 1 =
        M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ →
          (∀ z, (z = x ∨ z = y) →
            ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
          N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
          N.datum.vertexRel z j k)) ∧
      (M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ =
        M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ →
          (∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
          N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
          (N.datum.vertexRel x j k ↔ (p ∈ N.side f x →
            ((N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) j ∨
              N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j) ↔
                (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) k ∨
                  N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k)))) ∧
          (N.datum.vertexRel y j k ↔ (p ∉ N.side f x →
            ((N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) j ∨
              N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j) ↔
                (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) k ∨
                  N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k))))))) ∨
    -- II.2
    ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧ P.length = 2 ∧
      P.edgesAt (P.attach ⟨_, he₁⟩) ≠ {(M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph'
        _⟩, ℓ ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩)} ∧
      (M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ + 1 =
        M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ →
          ((∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
          N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
          (N.datum.vertexRel x j k ↔ (p ∈ N.side f x →
            (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) j ↔
              N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) k)) ∧
            (p ∉ N.side f x → (N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j ↔
              N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) k))) ∧
          (N.datum.vertexRel y j k ↔ (p ∉ N.side f x →
            (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) j ↔
              N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) k)) ∧
            (p ∈ N.side f x → (N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j ↔
              N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) k)))) ∧
        ∃ j', N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j' ∧
          ¬ N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j' ∧
            N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) j' ∧
              ∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) l →
          ¬ N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l → l = j')) ∧
      (M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ =
        M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ →
          (∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
          N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
          (N.datum.vertexRel x j k ↔ (p ∈ N.side f x →
            (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j ↔
              N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k))) ∧
          (N.datum.vertexRel y j k ↔ (p ∉ N.side f x →
            (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j ↔
              N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k)))))) ∨
    -- II.2'
    ((N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧ P.length = 2 ∧
      P.edgesAt (P.attach ⟨_, he₁⟩) =
        {(M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩, ℓ ⟨⟨p, Quotient.mk _ j₁⟩,
          M₀.mem_edgeSet_graph' _⟩)} ∧
      (M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ + 1 =
        M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ →
          ((∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
          N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
          (N.datum.vertexRel x j k ↔ (p ∈ N.side f x →
            (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j ↔
              N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k)) ∧
            (p ∉ N.side f x → (N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j ↔
              N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) k))) ∧
          (N.datum.vertexRel y j k ↔ (p ∉ N.side f x →
            (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j ↔
              N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k)) ∧
            (p ∈ N.side f x → (N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j ↔
              N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) k)))) ∧
        ∃ j', N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j' ∧
          ¬ N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j' ∧
            N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j' ∧
              ∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) l →
          ¬ N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l → l = j')) ∧
      (M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ =
        M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ →
          (∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
          N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
          (N.datum.vertexRel x j k ↔ (p ∈ N.side f x →
            (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) j ↔
              N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) k))) ∧
          (N.datum.vertexRel y j k ↔ (p ∉ N.side f x →
            (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) j ↔
              N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₁) k)))))) := by
  classical
  have h12' := ndEdges_ne_of_not_edgeRel (he₁ := he₁) (he₂ := he₂) h12
  have h13' := ndEdges_ne_of_ne (he₁ := he₁) (he₃ := he₃) hpq
  have h23' := ndEdges_ne_of_ne (he₁ := he₂) (he₃ := he₃) hpq
  obtain ⟨y', B, e₀, gl, hxy', hgdef, hatt, hlink, -, hends, hBr, hBi, hcase⟩ :=
    R2.nd3_struct h huv hM hg hw _ rfl hr hnd ℓ hℓ ⟨_, he₁⟩ ⟨_, he₂⟩ ⟨_, he₃⟩
      ⟨h12', h13', h23'⟩ ⟨rfl, hpq⟩ N hN f hf x hxy.inc_left hP
  have hyy : y' = y := Subtype.ext (hxy'.right_unique hxy)
  subst hyy
  have hgl : ∀ (ε : M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))) (s : E(T.contract {t.val})) (js :
          Fin d),
      ε.val.val = ⟨s, Quotient.mk _ js⟩ → N.datum.graph.Inc
        ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s js)⟩
        (B (P.attach ε)).val := fun ε s js hε ↦ by
    have := hatt ε
    rw [hgdef, Iso.toGraphIso_edgeEquiv_apply, hε] at this
    exact this
  have hpW : p ∈ W4.edgesAt t u := (M₀.graph_inc.mp he₁.1).1
  have hqW : q ∈ W4.edgesAt t u := (M₀.graph_inc.mp he₃.1).1
  have hxney : x ≠ y' := fun h' ↦ hxy.ne (congrArg Subtype.val h')
  have hother : ∀ {a b : V(N.tree)}, (a = x ∨ a = y') → (b = x ∨ b = y') → a ≠ b →
      (b = x ↔ ¬ a = x) := fun ha hb hab ↦ by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨fun h' ↦ absurd h' (Ne.symm hxney), fun h' ↦ absurd rfl h'⟩
    · exact ⟨fun _ h' ↦ hxney h'.symm, fun _ ↦ rfl⟩
    · exact absurd rfl hab
  have hother' : ∀ {a : V(N.tree)}, (a = x ∨ a = y') → (a = y' ↔ ¬ a = x) := fun ha ↦
    ⟨fun h' h'' ↦ hxney (h''.symm.trans h'), fun h' ↦ ha.resolve_left h'⟩
  have hcov3 : ∀ {a b c : Fin (P.length + 1)}, P.length = 2 → a ≠ b → a ≠ c → b ≠ c →
      ∀ κ, κ = a ∨ κ = b ∨ κ = c := fun {a b c} hl hab hac hbc κ ↦ by
    have h1 : a.val ≠ b.val := fun h' ↦ hab (Fin.ext h')
    have h2 : a.val ≠ c.val := fun h' ↦ hac (Fin.ext h')
    have h3 : b.val ≠ c.val := fun h' ↦ hbc (Fin.ext h')
    have := κ.isLt; have := a.isLt; have := b.isLt; have := c.isLt
    rcases (by omega : κ.val = a.val ∨ κ.val = b.val ∨ κ.val = c.val) with h' | h' | h'
    exacts [.inl (Fin.ext h'), .inr (.inl (Fin.ext h')), .inr (.inr (Fin.ext h'))]
  have hcov2 : ∀ {a b : Fin (P.length + 1)}, P.length = 1 → a ≠ b → ∀ κ, κ = a ∨ κ = b :=
    fun {a b} hl hab κ ↦ by
      have h1 : a.val ≠ b.val := fun h' ↦ hab (Fin.ext h')
      have := κ.isLt; have := a.isLt; have := b.isLt
      rcases (by omega : κ.val = a.val ∨ κ.val = b.val) with h' | h'
      exacts [.inl (Fin.ext h'), .inr (Fin.ext h')]
  have hA₀ : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u)) (f.vertexPerm
    (contractVertex {t.val} u) i₀)
      (f.vertexPerm (contractVertex {t.val} u) i₀) := (N.limit.vertexRel _).iseqv.refl _
  rcases hcase with ⟨ε, ε', km, hεε, hl2, hkm, hside, hεkm, h3km, hε3, hε'3, hzo, hzℓ, hkm2, -,
      hkε, hk3, hkε1, hkε', -, -⟩ |
    ⟨hnc, hl1, ha12, ha13, hz13, hk1, -, hk3alt, -, -⟩ |
    ⟨hnc, hl2, ha3, ha12, ha13, ha23, hz12, hz13, hk3, s, i₁, i₂, -, hs, -, -, hinc2, -, hes2,
      hk2, hk1alt, hedg1, -, -, -⟩ |
    ⟨hnc, hl2, ha3, ha12, ha13, ha23, hz12, hz13, hk3, s, i₁, i₂, -, hs, -, hinc1, -, hes1, -,
      hk1, hk2alt, hedg1, -, -, -⟩
  · -- Base I
    have key : ∀ (jε : Fin d) (hε : (⟨⟨p, Quotient.mk _ jε⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph))
      ∈
        M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))),
        P.attach ⟨_, hε⟩ ≠ km → P.attach ⟨_, hε⟩ ≠ P.attach ⟨_, he₃⟩ →
        (B (P.attach ⟨_, hε⟩)).val.1 = (B (P.attach ⟨_, he₃⟩)).val.1 →
        N.datum.vertexIndex (B (P.attach ⟨_, hε⟩)) = 1 →
        M₀.edgeIndex ⟨⟨p, Quotient.mk _ jε⟩, M₀.mem_edgeSet_graph' _⟩ = 1 →
          M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ + 1 =
            M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩
              →
        ((N.side f x ∩ W4.edgesAt t u = ∅ ∨ N.side f x ∩ W4.edgesAt t u = W4.edgesAt t u) ∧
          (∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) l →
            (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jε) l ↔
              ¬ N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) l)) ∧
          ∃ zℓ zo : V(N.tree), ((N.side f x ∩ W4.edgesAt t u = ∅ ∧ zℓ = x ∧ zo = y') ∨
            (N.side f x ∩ W4.edgesAt t u = W4.edgesAt t u ∧ zℓ = y' ∧ zo = x)) ∧
          (∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
            N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) k →
            (N.datum.vertexRel zo j k ↔
              (N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) j ↔
                N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) k))) ∧
          ∃ α, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) α ∧
            N.limit.edgeRel (f.tree.edgeEquiv q) (f.edgePerm q j₃) α ∧
              ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
            N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) k →
            (N.datum.vertexRel zℓ j k ↔ j = k ∨
              ((N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jε) j ∨ j = α) ∧
                (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p jε) k ∨ k = α)))) := by
      intro jε hε hεkm' hε3' hzo' hkε' hkε1' hA
      obtain ⟨hε', ho, α, hαA, hα3, hℓ'⟩ := R2.baseI_rel h huv hM hg N hN f hxy i₀ hBr hBi hends
        hlink hl2 (M₀.mem_edgeSet_graph' _) (M₀.mem_edgeSet_graph' _) hkm hεkm' h3km hε3' (hgl ⟨_,
          hε⟩ p jε rfl)
        (hgl ⟨_, he₃⟩ q j₃ rfl) hzo' hzℓ hkm2 (hkε'.trans hkε1'.symm) hk3 hkε1' hA
      refine ⟨?_, hε', (B km).val.1, (B (P.attach ⟨_, he₃⟩)).val.1, ?_, ho, α, hαA, hα3, hℓ'⟩
      · rcases hside with ⟨h', -⟩ | ⟨h', -⟩
        exacts [.inl h', .inr h']
      · rcases hside with ⟨h', h''⟩ | ⟨h', h''⟩
        · exact .inl ⟨h', h'', (hends _).resolve_left fun h3 ↦ hzℓ (h''.trans h3.symm)⟩
        · exact .inr ⟨h', h'', (hends _).resolve_right fun h3 ↦ hzℓ (h''.trans h3.symm)⟩
    rcases hεε with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e1 : M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ = 1 := hkε1
      have e2 : M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ =
        M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ := hkε'
      exact .inl ⟨hε'3, hε3, key j₁ he₁ hεkm hε3 hzo hkε hkε1 (by omega)⟩
    · have e2 : M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ = 1 := hkε1
      have e1 : M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ =
        M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ := hkε'
      exact .inr (.inl ⟨hε'3, hε3, key j₂ he₂ hεkm hε3 hzo hkε hkε1 (by omega)⟩)
  · -- II.1
    have hsx := fst_eq_iff_mem_side hw f hpW hqW (Ne.symm hpq) hnc (hends _) (hends _) hz13
      (hgl ⟨_, he₁⟩ p j₁ rfl) (hgl ⟨_, he₃⟩ q j₃ rfl)
    have hsy : (B (P.attach ⟨_, he₁⟩)).val.1 = y' ↔ p ∉ N.side f x := by
      rw [hother' (hends _), hsx]
    have hi₂ := hgl ⟨_, he₂⟩ p j₂ rfl
    rw [← ha12] at hi₂
    have hA3 : N.datum.vertexIndex (B (P.attach ⟨_, he₃⟩)) =
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ := by
      rcases hk3alt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h2' : M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ =
        M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ + M₀.edgeIndex ⟨⟨p,
          Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ + 1 := h2
        rw [h1]
        change M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ = _
        omega
      · have h2' : M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ + 1 =
        M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ + M₀.edgeIndex ⟨⟨p,
          Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ := h2
        rw [h1]
        change M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ + M₀.edgeIndex ⟨⟨p,
          Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ = _
        omega
    have key := fun (z : V(N.tree)) (hz : z = x ∨ z = y') (j k : Fin d) hj hk ↦
      R2.ii1_rel h huv hM hg N hN f hxy i₀ hBr hends (M₀.mem_edgeSet_graph' _)
        (M₀.mem_edgeSet_graph' _) h12 (hcov2 hl1 ha13)
        (hgl ⟨_, he₁⟩ p j₁ rfl) hi₂ hz13 hk1 hA3 (z := z) hz (j := j) (k := k) hj hk
    refine .inr (.inr (.inl ⟨hnc, hl1, fun hM₃ z hz j k hj hk ↦
      (key z hz j k hj hk).1 (by omega), fun hP₃ j k hj hk ↦ ⟨?_, ?_⟩⟩))
    · rw [(key x (.inl rfl) j k hj hk).2 (by omega), hsx]
    · rw [(key y' (.inr rfl) j k hj hk).2 (by omega), hsy]
  · -- II.2 (the leaf at `e₂` in case (r0-nd2))
    have hsx := fst_eq_iff_mem_side hw f hpW hqW (Ne.symm hpq) hnc (hends _) (hends _) hz13
      (hgl ⟨_, he₁⟩ p j₁ rfl) (hgl ⟨_, he₃⟩ q j₃ rfl)
    have hsy : (B (P.attach ⟨_, he₁⟩)).val.1 = y' ↔ p ∉ N.side f x := by
      rw [hother' (hends _), hsx]
    have hs3x : (B (P.attach ⟨_, he₃⟩)).val.1 = x ↔ p ∉ N.side f x := by
      rw [hother (hends _) (hends _) hz13, hsx]
    have hs3y : (B (P.attach ⟨_, he₃⟩)).val.1 = y' ↔ p ∈ N.side f x := by
      rw [hother' (hends _), hs3x, not_not]
    have hs2x : (B (P.attach ⟨_, he₂⟩)).val.1 = x ↔ p ∈ N.side f x := by rw [← hz12]; exact hsx
    have hs2y : (B (P.attach ⟨_, he₂⟩)).val.1 = y' ↔ p ∉ N.side f x := by
      rw [← hz12]; exact hsy
    have key := fun (z : V(N.tree)) (hz : z = x ∨ z = y') (j k : Fin d) hj hk ↦
      R2.ii2_rel h huv hM hg N hN f hxy i₀ hBr hBi hends hlink hl2 (M₀.mem_edgeSet_graph' _)
        (M₀.mem_edgeSet_graph' _) (M₀.mem_edgeSet_graph' _) h12
        ha3 ha12 ha23 (hgl ⟨_, he₁⟩ p j₁ rfl) (hgl ⟨_, he₂⟩ p j₂ rfl) (hgl ⟨_, he₃⟩ q j₃ rfl)
        (hcov3 hl2 ha12 ha13 ha23) hz12 hz13 hk3 hinc2 hes2 hk2 hk1alt hs (z := z) hz
        (j := j) (k := k) hj hk
    have hs' : s + M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ =
      M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ := hs
    refine .inr (.inr (.inr (.inl ⟨hnc, hl2, ?_, fun hM₃ ↦ ⟨fun j k hj hk ↦ ⟨?_, ?_⟩,
      ((key x (.inl rfl) _ _ hA₀ hA₀).1 hM₃ (by omega)).2⟩, fun hP₃ j k hj hk ↦ ⟨?_, ?_⟩⟩)))
    · rw [hedg1]
      intro h'
      have := (Prod.mk.inj (Multiset.singleton_inj.mp h')).1
      omega
    · rw [((key x (.inl rfl) j k hj hk).1 hM₃ (by omega)).1, hsx, hs3x]
    · rw [((key y' (.inr rfl) j k hj hk).1 hM₃ (by omega)).1, hsy, hs3y]
    · rw [(key x (.inl rfl) j k hj hk).2 hP₃ (by omega), hs2x]
    · rw [(key y' (.inr rfl) j k hj hk).2 hP₃ (by omega), hs2y]
  · -- II.2' (the leaf at `e₁` in case (r0-nd2))
    have hsx := fst_eq_iff_mem_side hw f hpW hqW (Ne.symm hpq) hnc (hends _) (hends _) hz13
      (hgl ⟨_, he₁⟩ p j₁ rfl) (hgl ⟨_, he₃⟩ q j₃ rfl)
    have hsy : (B (P.attach ⟨_, he₁⟩)).val.1 = y' ↔ p ∉ N.side f x := by
      rw [hother' (hends _), hsx]
    have hs3x : (B (P.attach ⟨_, he₃⟩)).val.1 = x ↔ p ∉ N.side f x := by
      rw [hother (hends _) (hends _) hz13, hsx]
    have hs3y : (B (P.attach ⟨_, he₃⟩)).val.1 = y' ↔ p ∈ N.side f x := by
      rw [hother' (hends _), hs3x, not_not]
    have hs2x : (B (P.attach ⟨_, he₂⟩)).val.1 = x ↔ p ∈ N.side f x := by rw [← hz12]; exact hsx
    have hs2y : (B (P.attach ⟨_, he₂⟩)).val.1 = y' ↔ p ∉ N.side f x := by
      rw [← hz12]; exact hsy
    have hs' : s + M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ =
      M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ := by
      have : M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ + s =
        M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ := hs
      omega
    have key := fun (z : V(N.tree)) (hz : z = x ∨ z = y') (j k : Fin d) hj hk ↦
      R2.ii2_rel h huv hM hg N hN f hxy i₀ hBr hBi hends hlink hl2 (M₀.mem_edgeSet_graph' _)
        (M₀.mem_edgeSet_graph' _) (M₀.mem_edgeSet_graph' _)
        (fun h' ↦ h12 ((M₀.edgeRel p).iseqv.symm h')) ha3 (Ne.symm ha12) ha13
        (hgl ⟨_, he₂⟩ p j₂ rfl) (hgl ⟨_, he₁⟩ p j₁ rfl) (hgl ⟨_, he₃⟩ q j₃ rfl)
        (hcov3 hl2 (Ne.symm ha12) ha23 ha13) hz12.symm (fun h' ↦ hz13 (hz12.trans h')) hk3
        hinc1 hes1 hk1 hk2alt hs' (z := z) hz (j := j) (k := k) hj hk
    refine .inr (.inr (.inr (.inr ⟨hnc, hl2, hedg1, fun hM₃ ↦ ⟨fun j k hj hk ↦ ⟨?_, ?_⟩,
      ((key x (.inl rfl) _ _ hA₀ hA₀).1 hM₃ (by omega)).2⟩, fun hP₃ j k hj hk ↦ ⟨?_, ?_⟩⟩)))
    · rw [((key x (.inl rfl) j k hj hk).1 hM₃ (by omega)).1, hs2x, hs3x]
    · rw [((key y' (.inr rfl) j k hj hk).1 hM₃ (by omega)).1, hs2y, hs3y]
    · rw [(key x (.inl rfl) j k hj hk).2 hP₃ (by omega), hsx]
    · rw [(key y' (.inr rfl) j k hj hk).2 hP₃ (by omega), hsy]

omit [T.Loopless] [Fintype E(T)] in
/-- DV19, §6.7, Case {w2-r2-nd3}, Position II.2 with Cardinality M: two shapes with the classes
`E`, `A ∖ E` over the end with `p` and `E₃`, `{j'}` over the other (`j' ∈ E`) match by
`π = (ψ_p j'₁ j'₂) ∘ ψ_p`, with no moves (`match_of_iff`). -/
theorem R2.class_match_two [Finite E(T)]
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val =
      2) {L : M.Labelling m m} {N N' : CompatibleMember L M₀} (f : M₀.Iso N.limit)
    (f' : M₀.Iso N'.limit) (i₀ : Fin d) {x y : V(N.tree)} {x' y' : V(N'.tree)}
    {X : Set E(T.contract {t.val})}
    (hα : N.side f x ∩ W4.edgesAt t u = X) (hα' : N'.side f' x' ∩ W4.edgesAt t u = X)
    (hX1 : X.ncard = 1) {p q : E(T.contract {t.val})} (hp : p ∈ W4.edgesAt t u)
    (hq : q ∈ W4.edgesAt t u) (hqp : q ≠ p)
    (hedges : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val}
      u).val →
      e = p ∨ e = q)
    {E₁ E₂ F₁ F₂ : Fin d → Prop} (hE : ∀ j, E₁ j ↔
      E₂ ((f.toComap.symm.trans f'.toComap).edgePerm p j))
    (hF : ∀ j, F₁ j ↔ F₂ ((f.toComap.symm.trans f'.toComap).edgePerm q j))
    (h₁ : ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
            N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel x j k ↔ (p ∈ N.side f x → (E₁ j ↔ E₁ k)) ∧
        (p ∉ N.side f x → (F₁ j ↔ F₁ k))) ∧
      (N.datum.vertexRel y j k ↔ (p ∉ N.side f x → (E₁ j ↔ E₁ k)) ∧
        (p ∈ N.side f x → (F₁ j ↔ F₁ k))))
    (h₂ : ∀ j k, N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) j →
            N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N'.datum.vertexRel x' j k ↔ (p ∈ N'.side f' x' → (E₂ j ↔ E₂ k)) ∧
        (p ∉ N'.side f' x' → (F₂ j ↔ F₂ k))) ∧
      (N'.datum.vertexRel y' j k ↔ (p ∉ N'.side f' x' → (E₂ j ↔ E₂ k)) ∧
        (p ∈ N'.side f' x' → (F₂ j ↔ F₂ k))))
    {a₁ a₂ : Fin d} (ha₁ : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) a₁ ∧ ¬ F₁ a₁ ∧ E₁ a₁ ∧
      ∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) l → ¬ F₁ l → l = a₁)
    (ha₂ : N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) a₂ ∧ ¬ F₂ a₂ ∧ E₂ a₂ ∧
      ∀ l, N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) l → ¬ F₂ l → l = a₂) :
    ∃ π : Equiv.Perm (Fin d),
      (∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u) (f.vertexPerm
            (contractVertex {t.val} u) i₀)) (π j)) ∧
      (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
          (contractVertex {t.val} u) i₀) k →
        (N.datum.vertexRel x j k ↔ N'.datum.vertexRel x' (π j) (π k))) ∧
      (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
          (contractVertex {t.val} u) i₀) k →
        (N.datum.vertexRel y j k ↔ N'.datum.vertexRel y' (π j) (π k))) ∧
      (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val →
        e ∈ X → ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
        N'.datum.vertexRel x' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j)) ∧
      (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val →
        e ∉ X → ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
        N'.datum.vertexRel y' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j)) := by
  obtain ⟨hψv, hψe, hψvp, -⟩ := psi_facts f f'
  have hc₂ := hψvp (contractVertex {t.val} u) i₀
  have hψw : ∀ i j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) i j ↔
      (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u) ((f.toComap.symm.trans
        f'.toComap).vertexPerm (contractVertex {t.val} u) i)
        ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u) j) := fun i j ↦ by
    have := (f.toComap.symm.trans f'.toComap).vertexRel_iff (contractVertex {t.val} u) i j
    rwa [hψv] at this
  have hA : ∀ (e : E(T.contract {t.val})), (T.contract {t.val}).Inc e.val (contractVertex {t.val}
    u).val → ∀ j,
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
            N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) ((f.toComap.symm.trans f'.toComap).edgePerm
            e j) := fun e he j hj ↦ by
    have := ((N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)).iseqv.trans
      ((hψw _ j).mp hj)
      ((f.toComap.symm.trans f'.toComap).vertexRel_vertexPerm_edgePerm hψv hψe (contractVertex
        {t.val} u) e he j)
    rwa [hc₂] at this
  have hsd : p ∈ N.side f x ↔ p ∈ X := by
    rw [← hα]; exact ⟨fun h' ↦ ⟨h', hp⟩, fun h' ↦ h'.1⟩
  have hsd' : p ∈ N'.side f' x' ↔ p ∈ X := by
    rw [← hα']; exact ⟨fun h' ↦ ⟨h', hp⟩, fun h' ↦ h'.1⟩
  have hXW : X ⊆ W4.edgesAt t u := hα ▸ Set.inter_subset_right
  have hpq := mem_iff_not_mem_of_ncard hw hXW hX1 hp hq hqp
  set ψp := (f.toComap.symm.trans f'.toComap).edgePerm p
  set π := Equiv.swap (ψp a₁) a₂ * ψp with hπdef
  have hπ : ∀ j, π j = Equiv.swap (ψp a₁) a₂ (ψp j) := fun j ↦ rfl
  have hpa₁ : N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) (ψp a₁) := hA p hp a₁ ha₁.1
  have hπA : ∀ j, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
            N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) (π j) := fun j hj ↦ by
    rw [hπ, swap_apply_iff ⟨fun _ ↦ ha₂.1, fun _ ↦ hpa₁⟩]
    exact hA p hp j hj
  have hπE : ∀ j, E₂ (π j) ↔ E₁ j := fun j ↦ by
    rw [hπ, swap_apply_iff (iff_of_true ((hE a₁).mp ha₁.2.2.1) ha₂.2.2.1), ← hE]
  have hπa : π a₁ = a₂ := by rw [hπ, Equiv.swap_apply_left]
  have hπF : ∀ j, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) j → (F₂ (π j) ↔ F₁ j) := fun j hj ↦ by
    by_cases hja : j = a₁
    · subst hja
      rw [hπa]
      exact iff_of_false ha₂.2.1 ha₁.2.1
    · have hne : π j ≠ a₂ := fun h' ↦ hja (π.injective (h'.trans hπa.symm))
      exact iff_of_true (by_contra fun h' ↦ hne (ha₂.2.2.2 _ (hπA j hj) h'))
        (by_contra fun h' ↦ hja (ha₁.2.2.2 j hj h'))
  refine ⟨π, match_of_iff (f.toComap.symm.trans f'.toComap) hψv hψe (contractVertex {t.val} u)
    (f.vertexPerm (contractVertex {t.val} u) i₀) X π
    (Gx₁ := fun j ↦ p ∈ X → E₁ j) (Hx₁ := fun j ↦ p ∉ X → F₁ j)
    (Gy₁ := fun j ↦ p ∉ X → E₁ j) (Hy₁ := fun j ↦ p ∈ X → F₁ j)
    (Gx₂ := fun j ↦ p ∈ X → E₂ j) (Hx₂ := fun j ↦ p ∉ X → F₂ j)
    (Gy₂ := fun j ↦ p ∉ X → E₂ j) (Hy₂ := fun j ↦ p ∈ X → F₂ j)
    (fun j hj ↦ by rw [hc₂]; exact hπA j hj)
    (fun j k hj hk ↦ by
      rw [(h₁ j k hj hk).1, hsd]; exact and_congr imp_iff_iff_imp imp_iff_iff_imp)
    (fun j k hj hk ↦ by
      rw [(h₁ j k hj hk).2, hsd]; exact and_congr imp_iff_iff_imp imp_iff_iff_imp)
    (fun j k hj hk ↦ by
      rw [hc₂] at hj hk
      rw [(h₂ j k hj hk).1, hsd']; exact and_congr imp_iff_iff_imp imp_iff_iff_imp)
    (fun j k hj hk ↦ by
      rw [hc₂] at hj hk
      rw [(h₂ j k hj hk).2, hsd']; exact and_congr imp_iff_iff_imp imp_iff_iff_imp)
    (fun j _ ↦ imp_congr_right fun _ ↦ (hπE j).symm)
    (fun j hj ↦ imp_congr_right fun _ ↦ (hπF j hj).symm)
    (fun j _ ↦ imp_congr_right fun _ ↦ (hπE j).symm)
    (fun j hj ↦ imp_congr_right fun _ ↦ (hπF j hj).symm)
    (fun e he heX j hj ↦ ?_) (fun e he heX j hj ↦ ?_)⟩
  · rcases hedges e he with rfl | rfl
    · simp only [heX, not_true_eq_false, IsEmpty.forall_iff, iff_self, and_true, forall_const]
      rw [hπE, hE]
    · have hpX : p ∉ X := fun h' ↦ (hpq.mp h') heX
      simp only [hpX, IsEmpty.forall_iff, not_false_eq_true, forall_const, true_and]
      rw [hπF j hj, hF]
  · rcases hedges e he with rfl | rfl
    · simp only [heX, not_false_eq_true, forall_const, IsEmpty.forall_iff, and_true]
      rw [hπE, hE]
    · have hpX : p ∈ X := hpq.mpr heX
      simp only [hpX, not_true_eq_false, IsEmpty.forall_iff, forall_const, true_and]
      rw [hπF j hj, hF]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- DV19, §6.7, Case {w2-r2-nd3}, Base I: two shapes with, over the leaf end `zℓ` (no edge at
`w₀`), the one class `E_ε ∪ {α}` and, over the other end, the classes `E₃`, `A ∖ E₃ = E_ε`, match by
`π = (ψ_q α₁ α₂) ∘ ψ_q`, with no moves. -/
theorem R2.class_match_baseI {L : M.Labelling m m} {N N' : CompatibleMember L M₀} (f : M₀.Iso
  N.limit)
    (f' : M₀.Iso N'.limit) (i₀ : Fin d) {x y : V(N.tree)} {x' y' : V(N'.tree)}
    {X : Set E(T.contract {t.val})}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val)
    (hα : N.side f x ∩ W4.edgesAt t u = X) (hα' : N'.side f' x' ∩ W4.edgesAt t u = X)
    {p q : E(T.contract {t.val})} (hp : p ∈ W4.edgesAt t u) (hq : q ∈ W4.edgesAt t u)
    (hedges : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val}
      u).val →
      e = p ∨ e = q)
    {E₁ E₂ F₁ F₂ : Fin d → Prop} (hE : ∀ j, E₁ j ↔
      E₂ ((f.toComap.symm.trans f'.toComap).edgePerm p j))
    (hF : ∀ j, F₁ j ↔ F₂ ((f.toComap.symm.trans f'.toComap).edgePerm q j))
    (hEF₁ : ∀ l, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) l → (E₁ l ↔ ¬ F₁ l))
    (hEF₂ : ∀ l, N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) l → (E₂ l ↔ ¬ F₂ l))
    {zℓ zo : V(N.tree)} (hz : (X = ∅ ∧ zℓ = x ∧ zo = y) ∨ (X = W4.edgesAt t u ∧ zℓ = y ∧ zo = x))
    {zℓ' zo' : V(N'.tree)}
    (hz' : (X = ∅ ∧ zℓ' = x' ∧ zo' = y') ∨ (X = W4.edgesAt t u ∧ zℓ' = y' ∧ zo' = x'))
    (ho₁ : ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
            N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) k → (N.datum.vertexRel zo j k ↔ (F₁ j ↔
            F₁ k)))
    (ho₂ : ∀ j k, N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) j →
            N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) k → (N'.datum.vertexRel zo' j k ↔ (F₂ j ↔
            F₂ k)))
    {a₁ a₂ : Fin d} (ha₁ : N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) a₁) (hFa₁ : F₁ a₁) (ha₂ : N'.limit.vertexRel
            (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) a₂) (hFa₂ : F₂ a₂)
    (hℓ₁ : ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
            N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel zℓ j k ↔ j = k ∨ ((E₁ j ∨ j = a₁) ∧ (E₁ k ∨ k = a₁))))
    (hℓ₂ : ∀ j k, N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) j →
            N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N'.datum.vertexRel zℓ' j k ↔ j = k ∨ ((E₂ j ∨ j = a₂) ∧ (E₂ k ∨ k = a₂)))) :
    ∃ π : Equiv.Perm (Fin d),
      (∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u) (f.vertexPerm
            (contractVertex {t.val} u) i₀)) (π j)) ∧
      (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
          (contractVertex {t.val} u) i₀) k →
        (N.datum.vertexRel x j k ↔ N'.datum.vertexRel x' (π j) (π k))) ∧
      (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
        (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
          (contractVertex {t.val} u) i₀) k →
        (N.datum.vertexRel y j k ↔ N'.datum.vertexRel y' (π j) (π k))) ∧
      (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val →
        e ∈ X → ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
        N'.datum.vertexRel x' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j)) ∧
      (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val →
        e ∉ X → ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
        N'.datum.vertexRel y' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j)) := by
  obtain ⟨hψv, hψe, hψvp, -⟩ := psi_facts f f'
  have hc₂ := hψvp (contractVertex {t.val} u) i₀
  have hψw : ∀ i j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) i j ↔
      (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u) ((f.toComap.symm.trans
        f'.toComap).vertexPerm (contractVertex {t.val} u) i)
        ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u) j) := fun i j ↦ by
    have := (f.toComap.symm.trans f'.toComap).vertexRel_iff (contractVertex {t.val} u) i j
    rwa [hψv] at this
  have hA : ∀ (e : E(T.contract {t.val})), (T.contract {t.val}).Inc e.val (contractVertex {t.val}
    u).val → ∀ j,
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
            N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
          (f'.vertexPerm (contractVertex {t.val} u) i₀) ((f.toComap.symm.trans f'.toComap).edgePerm
            e j) := fun e he j hj ↦ by
    have := ((N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)).iseqv.trans
      ((hψw _ j).mp hj)
      ((f.toComap.symm.trans f'.toComap).vertexRel_vertexPerm_edgePerm hψv hψe (contractVertex
        {t.val} u) e he j)
    rwa [hc₂] at this
  set ψq := (f.toComap.symm.trans f'.toComap).edgePerm q
  set π := Equiv.swap (ψq a₁) a₂ * ψq with hπdef
  have hπ : ∀ j, π j = Equiv.swap (ψq a₁) a₂ (ψq j) := fun j ↦ rfl
  have hqa₁ := hA q hq a₁ ha₁
  have hπA : ∀ j, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N'.limit.vertexRel (f'.tree.vertexEquiv (contractVertex {t.val} u))
        (f'.vertexPerm (contractVertex {t.val} u) i₀) (π j) := fun j hj ↦ by
    rw [hπ, swap_apply_iff ⟨fun _ ↦ ha₂, fun _ ↦ hqa₁⟩]
    exact hA q hq j hj
  have hπF : ∀ j, F₂ (π j) ↔ F₁ j := fun j ↦ by
    rw [hπ, swap_apply_iff (iff_of_true ((hF a₁).mp hFa₁) hFa₂), ← hF]
  have hπa : π a₁ = a₂ := by rw [hπ, Equiv.swap_apply_left]
  have hπE : ∀ j, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j → (E₂ (π j) ↔ E₁ j) := fun j hj ↦ by
    rw [hEF₂ _ (hπA j hj), hEF₁ j hj, hπF]
  have hπeq : ∀ j, π j = a₂ ↔ j = a₁ := fun j ↦
    ⟨fun h' ↦ π.injective (h'.trans hπa.symm), fun h' ↦ h' ▸ hπa⟩
  have hℓ : ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel zℓ j k ↔ N'.datum.vertexRel zℓ' (π j) (π k)) := fun j k hj hk ↦ by
    rw [hℓ₁ j k hj hk, hℓ₂ _ _ (hπA j hj) (hπA k hk), π.injective.eq_iff, hπE j hj, hπE k hk,
      hπeq, hπeq]
  have ho : ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
      (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel zo j k ↔ N'.datum.vertexRel zo' (π j) (π k)) := fun j k hj hk ↦ by
    rw [ho₁ j k hj hk, ho₂ _ _ (hπA j hj) (hπA k hk), hπF, hπF]
  have hS : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val
      (contractVertex {t.val} u).val → ∀ j, N.limit.vertexRel (f.tree.vertexEquiv
        (contractVertex {t.val} u)) (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N'.datum.vertexRel zo' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j) :=
    fun e he j hj ↦ by
      rw [ho₂ _ _ (hπA j hj) (hA e he j hj), hπF]
      rcases hedges e he with rfl | rfl
      · have h1 := hEF₂ _ (hA e hp j hj)
        have h2 := hEF₁ j hj
        have h3 := hE j
        tauto
      · exact hF j
  rcases hz with ⟨hX, rfl, rfl⟩ | ⟨hX, rfl, rfl⟩ <;>
    rcases hz' with ⟨hX', rfl, rfl⟩ | ⟨hX', rfl, rfl⟩
  · exact ⟨π, fun j hj ↦ by rw [hc₂]; exact hπA j hj, hℓ, ho,
      fun e _ heX ↦ absurd (hX ▸ heX) (Set.notMem_empty e), fun e he _ j hj ↦ hS e he j hj⟩
  · exact absurd (hX ▸ (hX' ▸ hp : p ∈ X)) (Set.notMem_empty p)
  · exact absurd (hX' ▸ (hX ▸ hp : p ∈ X)) (Set.notMem_empty p)
  · exact ⟨π, fun j hj ↦ by rw [hc₂]; exact hπA j hj, ho, hℓ, fun e he _ j hj ↦ hS e he j hj,
      fun e he heX ↦ absurd (show e ∈ X from hX ▸ he) heX⟩

/-- DV19, §6.7, Case {w2-r2-nd3} (U, L3599–3760): two members with the same side `X` and the same
position (`edgeData`, attach partition, `edgesAt`) at the vertex `A₀ = [w₀, i₀]` with `r₀ = 2` and
`nd = 3` match on its class, with no moves: the position fixes Base I (and `ε`), II.1, II.2 or
II.2' (`R2.Nd3.rel`), and two members in one position match (`class_match_whole`,
`class_match_S2`, `R2.class_match_two`, `R2.class_match_baseI`). -/
theorem R2.Nd3.class_match (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (i₀ : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩
      = 2)
    (hnd : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 3)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)), ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {x' y' : V(N'.tree)}
    (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val) {X : Set E(T.contract {t.val})}
    (hα : N.side f x ∩ W4.edgesAt t u = X) (hα' : N'.side f' x' ∩ W4.edgesAt t u = X)
    {P P' : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩
      m} (hP : N.HasPictureVia f _ P)
    (hP' : N'.HasPictureVia f' _ P') (hD : P.edgeData = P'.edgeData)
    (hpart : ∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε')
    (hedg : ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε)) :
    ∃ π : Equiv.Perm (Fin d),
    (∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
      (contractVertex {t.val} u) i₀) j →
      (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u) (f.vertexPerm
          (contractVertex {t.val} u) i₀)) (π j)) ∧
    (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
      (contractVertex {t.val} u) i₀) j →
      (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel x j k ↔ N'.datum.vertexRel x' (π j) (π k))) ∧
    (∀ j k, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
      (contractVertex {t.val} u) i₀) j →
      (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) (f.vertexPerm
        (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel y j k ↔ N'.datum.vertexRel y' (π j) (π k))) ∧
    (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val →
      e ∈ X → ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N'.datum.vertexRel x' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j)) ∧
    (∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val} u).val →
      e ∉ X → ∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N'.datum.vertexRel y' (π j) ((f.toComap.symm.trans f'.toComap).edgePerm e j)) := by
  classical
  obtain ⟨-, hψe, -, hψep⟩ := psi_facts f f'
  have hEψ : ∀ (s : E(T.contract {t.val})) (js j : Fin d),
      N.limit.edgeRel (f.tree.edgeEquiv s) (f.edgePerm s js) j ↔
        N'.limit.edgeRel (f'.tree.edgeEquiv s) (f'.edgePerm s js)
          ((f.toComap.symm.trans f'.toComap).edgePerm s j) := fun s js j ↦ by
    have := (f.toComap.symm.trans f'.toComap).edgeRel_iff s (f.edgePerm s js) j
    rw [hψe, hψep] at this
    exact this
  have hlen : P.length = P'.length := by
    have := congrArg Multiset.card hD
    simpa [LocalPicture.edgeData] using this
  obtain ⟨e₁, e₂, e₃, he, hφ, hcard⟩ := R2.nd3_cardinality h hM hg hw _ rfl hr hnd
  obtain ⟨⟨⟨p, c₁⟩, hm₁⟩, he₁⟩ := e₁
  obtain ⟨j₁, rfl⟩ := Quotient.exists_rep c₁
  obtain ⟨⟨⟨p₂, c₂⟩, hm₂⟩, he₂⟩ := e₂
  obtain ⟨j₂, rfl⟩ := Quotient.exists_rep c₂
  obtain ⟨⟨⟨q, c₃⟩, hm₃⟩, he₃⟩ := e₃
  obtain ⟨j₃, rfl⟩ := Quotient.exists_rep c₃
  obtain ⟨h12, -, -⟩ := he
  obtain ⟨hp12, hpq⟩ := hφ
  change p = p₂ at hp12
  subst hp12
  change p ≠ q at hpq
  have h12' : ¬ M₀.edgeRel p j₁ j₂ := fun h' ↦ h12 (Subtype.ext (Subtype.ext
    (congrArg (Sigma.mk p) (Quotient.sound h'))))
  have hcard' : (M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ + 1 =
    M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ ∧
      M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ =
        M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ + M₀.edgeIndex ⟨⟨p,
          Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩) ∨
      (M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ =
        M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ ∧
          M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ =
            M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₁⟩, M₀.mem_edgeSet_graph' _⟩ + M₀.edgeIndex ⟨⟨p,
              Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ + 1) := hcard
  have hpW : p ∈ W4.edgesAt t u := (M₀.graph_inc.mp he₁.1).1
  have hqW : q ∈ W4.edgesAt t u := (M₀.graph_inc.mp he₃.1).1
  have hE2 : W4.edgesAt t u = {p, q} := (Set.eq_of_subset_of_ncard_le
    (by rintro _ (rfl | rfl); exacts [hpW, hqW])
    (by rw [Set.ncard_pair hpq, W3.ncard_edgesAt, hw]) (Set.toFinite _)).symm
  have hedges : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val (contractVertex {t.val}
    u).val →
      e = p ∨ e = q := fun e he ↦ by
    have : e ∈ W4.edgesAt t u := he
    rw [hE2] at this
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  rcases R2.Nd3.rel h huv hM hg hw i₀ hr hnd ℓ hℓ he₁ he₂ he₃ h12' hpq hcard N hN f hf hxy hP with
      ⟨hpa₁, hpb₁, hS₁, hε₁, zℓ₁, zo₁, hz₁, ho₁, α₁, hαA₁, hα3₁, hℓ₁⟩ |
      ⟨hpa₁, hpb₁, hS₁, hε₁, zℓ₁, zo₁, hz₁, ho₁, α₁, hαA₁, hα3₁, hℓ₁⟩ |
      ⟨hnc₁, hl₁, hW₁, hP₁⟩ |
      ⟨hnc₁, hl₁, hed₁, hM₁, hP₁⟩ |
      ⟨hnc₁, hl₁, hed₁, hM₁, hP₁⟩ <;>
    rcases R2.Nd3.rel h huv hM hg hw i₀ hr hnd ℓ hℓ he₁ he₂ he₃ h12' hpq hcard N' hN' f' hf' hxy'
      hP' with
      ⟨hpa₂, hpb₂, hS₂, hε₂, zℓ₂, zo₂, hz₂, ho₂, α₂, hαA₂, hα3₂, hℓ₂⟩ |
      ⟨hpa₂, hpb₂, hS₂, hε₂, zℓ₂, zo₂, hz₂, ho₂, α₂, hαA₂, hα3₂, hℓ₂⟩ |
      ⟨hnc₂, hl₂, hW₂, hP₂⟩ |
      ⟨hnc₂, hl₂, hed₂, hM₂, hP₂⟩ |
      ⟨hnc₂, hl₂, hed₂, hM₂, hP₂⟩
  · -- Base I, both
    rw [hα] at hz₁
    rw [hα'] at hz₂
    exact R2.class_match_baseI f f' i₀ hxy hxy' hα hα' hpW hqW hedges (hEψ p j₁) (hEψ q j₃) hε₁
      hε₂ hz₁ hz₂ ho₁ ho₂ hαA₁ hα3₁ hαA₂ hα3₂ hℓ₁ hℓ₂
  · exfalso
    exact hpb₂ ((hpart _ _).mp hpa₁)
  · exfalso
    have h1 : X.ncard = 1 := hα' ▸ hnc₂
    rcases hS₁ with h' | h' <;> rw [hα] at h' <;> rw [h'] at h1
    · rw [Set.ncard_empty] at h1
      omega
    · rw [W3.ncard_edgesAt, hw] at h1
      omega
  · exfalso
    have h1 : X.ncard = 1 := hα' ▸ hnc₂
    rcases hS₁ with h' | h' <;> rw [hα] at h' <;> rw [h'] at h1
    · rw [Set.ncard_empty] at h1
      omega
    · rw [W3.ncard_edgesAt, hw] at h1
      omega
  · exfalso
    have h1 : X.ncard = 1 := hα' ▸ hnc₂
    rcases hS₁ with h' | h' <;> rw [hα] at h' <;> rw [h'] at h1
    · rw [Set.ncard_empty] at h1
      omega
    · rw [W3.ncard_edgesAt, hw] at h1
      omega
  · exfalso
    exact hpb₂ ((hpart _ _).mp hpa₁)
  · -- Base I, both
    rw [hα] at hz₁
    rw [hα'] at hz₂
    exact R2.class_match_baseI f f' i₀ hxy hxy' hα hα' hpW hqW hedges (hEψ p j₂) (hEψ q j₃) hε₁
      hε₂ hz₁ hz₂ ho₁ ho₂ hαA₁ hα3₁ hαA₂ hα3₂ hℓ₁ hℓ₂
  · exfalso
    have h1 : X.ncard = 1 := hα' ▸ hnc₂
    rcases hS₁ with h' | h' <;> rw [hα] at h' <;> rw [h'] at h1
    · rw [Set.ncard_empty] at h1
      omega
    · rw [W3.ncard_edgesAt, hw] at h1
      omega
  · exfalso
    have h1 : X.ncard = 1 := hα' ▸ hnc₂
    rcases hS₁ with h' | h' <;> rw [hα] at h' <;> rw [h'] at h1
    · rw [Set.ncard_empty] at h1
      omega
    · rw [W3.ncard_edgesAt, hw] at h1
      omega
  · exfalso
    have h1 : X.ncard = 1 := hα' ▸ hnc₂
    rcases hS₁ with h' | h' <;> rw [hα] at h' <;> rw [h'] at h1
    · rw [Set.ncard_empty] at h1
      omega
    · rw [W3.ncard_edgesAt, hw] at h1
      omega
  · exfalso
    have h1 : X.ncard = 1 := hα ▸ hnc₁
    rcases hS₂ with h' | h' <;> rw [hα'] at h' <;> rw [h'] at h1
    · rw [Set.ncard_empty] at h1
      omega
    · rw [W3.ncard_edgesAt, hw] at h1
      omega
  · exfalso
    have h1 : X.ncard = 1 := hα ▸ hnc₁
    rcases hS₂ with h' | h' <;> rw [hα'] at h' <;> rw [h'] at h1
    · rw [Set.ncard_empty] at h1
      omega
    · rw [W3.ncard_edgesAt, hw] at h1
      omega
  · -- II.1, both
    have hX1 : X.ncard = 1 := hα ▸ hnc₁
    rcases hcard' with ⟨hc1, -⟩ | ⟨hc1, -⟩
    · exact class_match_whole f f' i₀ hpW (hW₁ hc1) (hW₂ hc1)
    · exact class_match_S2 hw f f' i₀ hα hα' hX1 hpW (E₁ := fun j ↦ _ ∨ _) (E₂ := fun j ↦ _ ∨ _)
        (fun j ↦ or_congr (hEψ p j₁ j) (hEψ p j₂ j)) (hP₁ hc1) (hP₂ hc1)
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    have h1 : X.ncard = 1 := hα ▸ hnc₁
    rcases hS₂ with h' | h' <;> rw [hα'] at h' <;> rw [h'] at h1
    · rw [Set.ncard_empty] at h1
      omega
    · rw [W3.ncard_edgesAt, hw] at h1
      omega
  · exfalso
    have h1 : X.ncard = 1 := hα ▸ hnc₁
    rcases hS₂ with h' | h' <;> rw [hα'] at h' <;> rw [h'] at h1
    · rw [Set.ncard_empty] at h1
      omega
    · rw [W3.ncard_edgesAt, hw] at h1
      omega
  · exfalso
    omega
  · -- II.2, both
    have hX1 : X.ncard = 1 := hα ▸ hnc₁
    rcases hcard' with ⟨hc1, -⟩ | ⟨hc1, -⟩
    · obtain ⟨hr₁, a₁, ha₁⟩ := hM₁ hc1
      obtain ⟨hr₂, a₂, ha₂⟩ := hM₂ hc1
      exact R2.class_match_two hw f f' i₀ hα hα' hX1 hpW hqW (Ne.symm hpq) hedges (hEψ p j₁)
        (hEψ q j₃) hr₁ hr₂ ha₁ ha₂
    · exact class_match_S2 hw f f' i₀ hα hα' hX1 hpW (hEψ p j₂) (hP₁ hc1) (hP₂ hc1)
  · exfalso
    exact hed₁ ((hedg _).trans hed₂)
  · exfalso
    have h1 : X.ncard = 1 := hα ▸ hnc₁
    rcases hS₂ with h' | h' <;> rw [hα'] at h' <;> rw [h'] at h1
    · rw [Set.ncard_empty] at h1
      omega
    · rw [W3.ncard_edgesAt, hw] at h1
      omega
  · exfalso
    have h1 : X.ncard = 1 := hα ▸ hnc₁
    rcases hS₂ with h' | h' <;> rw [hα'] at h' <;> rw [h'] at h1
    · rw [Set.ncard_empty] at h1
      omega
    · rw [W3.ncard_edgesAt, hw] at h1
      omega
  · exfalso
    omega
  · exfalso
    exact hed₂ ((hedg _).symm.trans hed₁)
  · -- II.2', both
    have hX1 : X.ncard = 1 := hα ▸ hnc₁
    rcases hcard' with ⟨hc1, -⟩ | ⟨hc1, -⟩
    · obtain ⟨hr₁, a₁, ha₁⟩ := hM₁ hc1
      obtain ⟨hr₂, a₂, ha₂⟩ := hM₂ hc1
      exact R2.class_match_two hw f f' i₀ hα hα' hX1 hpW hqW (Ne.symm hpq) hedges (hEψ p j₂)
        (hEψ q j₃) hr₁ hr₂ ha₁ ha₂
    · exact class_match_S2 hw f f' i₀ hα hα' hX1 hpW (hEψ p j₁) (hP₁ hc1) (hP₂ hc1)

/-- DV19, §6.7, Case {w2-r2-nd2-P} (L4026–4034): with `Neigh_nd(A₀) = {e₂, e₃}` and
`k₃ = k₂ + 2`, Lemma 54 (`2 = 2|A₀| - k₂ - k₃`) gives `|A₀| = k₃`. -/
theorem R2.nd2P_vertexIndex (h : M₀.IsLimit M) (hM : M.IsFD g)
    (hg : M₀.graph.genus = M.graph.genus) (A₀ : V(M₀.graph))
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 2)
    (e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₂ ≠ e₃)
    (hk : M₀.edgeIndex e₃.val = M₀.edgeIndex e₂.val + 2) :
    M₀.vertexIndex A₀ = M₀.edgeIndex e₃.val := by
  classical
  have hdngM₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hreq := DTMorphism.DanglingNoGlue.r_eq M₀.toDTMorphism hdngM₀ A₀
  have hne : e₂.val ≠ e₃.val := fun h' ↦ he (Subtype.ext h')
  have hN2 : M₀.graph.ndEdges A₀.val = {e₂.val, e₃.val} := by
    refine (Set.eq_of_subset_of_ncard_le (by rintro _ (rfl | rfl); exacts [e₂.prop, e₃.prop])
      ?_ (Set.toFinite _)).symm
    rw [Set.ncard_pair hne, ← ndDegree_eq_ncard_ndEdges, hnd]
  rw [hN2, finsum_mem_pair hne, hr, hnd] at hreq
  change (2 : ℤ) = ((2 : ℕ) : ℤ) - 2 + 2 * (M₀.vertexIndex A₀ : ℤ) -
    ((M₀.edgeIndex e₂.val : ℤ) + M₀.edgeIndex e₃.val) at hreq
  omega

/-- DV19, §6.7, Case {w2-r2-nd2-P} (L4026–4060), the relations of a member on the class `A` of
`f(A₀)`: one picture edge from `B κ₂ ∋ e₂` (size `k₂ + 1`, so `E₂` and one sheet `a ∉ E₂`) to
`B κ₃ = A` over the other end. Over the end with `p` the one class is `E₂ ∪ {a}`; the other
relation is whole. -/
theorem R2.Nd2P.rel (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (i₀ : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = 2)
    (hnd : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 2)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)), ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    {p q : E(T.contract {t.val})} {j₂ j₃ : Fin d}
    (he₂ : (⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (he₃ : (⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))) (hpq : p ≠ q)
    (hk : M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ =
      M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ + 2)
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    (hf : CompatibleVia L N.labelling f) {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val)
    {P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ m} (hP : N.HasPictureVia f _ P) :
    (N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
    ∃ a, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) a ∧
      ¬ N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) a ∧
      ∀ j k, N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) j →
        N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
          (f.vertexPerm (contractVertex {t.val} u) i₀) k →
        (p ∈ N.side f x → (N.datum.vertexRel x j k ↔ (j = k ∨
          ((N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j ∨ j = a) ∧
            (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k ∨ k = a)))) ∧
          N.datum.vertexRel y j k) ∧
        (p ∉ N.side f x → (N.datum.vertexRel y j k ↔ (j = k ∨
          ((N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j ∨ j = a) ∧
            (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k ∨ k = a)))) ∧
          N.datum.vertexRel x j k) := by
  classical
  have h23' := ndEdges_ne_of_ne (he₁ := he₂) (he₃ := he₃) hpq
  obtain ⟨y', B, e₀, gl, hxy', hgdef, hatt, -, -, hends, hBr, hBi, hnc, hl1, ha23, hz23, -, hk2,
      hk3, -, -⟩ :=
    R2.Nd2P.struct h huv hM hg hw _ rfl hr hnd ℓ hℓ ⟨_, he₂⟩ ⟨_, he₃⟩ hpq hk N hN f hf x
      hxy.inc_left hP
  have hyy : y' = y := Subtype.ext (hxy'.right_unique hxy)
  subst hyy
  have hgl : ∀ (ε : M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
      Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))) (s : E(T.contract {t.val}))
      (js : Fin d), ε.val.val = ⟨s, Quotient.mk _ js⟩ → N.datum.graph.Inc
        ⟨ofContractEdge (f.tree.edgeEquiv s), Quotient.mk _ (f.edgePerm s js)⟩
        (B (P.attach ε)).val := fun ε s js hε ↦ by
    have := hatt ε
    rw [hgdef, Iso.toGraphIso_edgeEquiv_apply, hε] at this
    exact this
  have hpW : p ∈ W4.edgesAt t u := (M₀.graph_inc.mp he₂.1).1
  have hqW : q ∈ W4.edgesAt t u := (M₀.graph_inc.mp he₃.1).1
  have hxney : x ≠ y' := fun h' ↦ hxy.ne (congrArg Subtype.val h')
  have hsx := fst_eq_iff_mem_side hw f hpW hqW (Ne.symm hpq) hnc (hends _) (hends _) hz23
    (hgl ⟨_, he₂⟩ p j₂ rfl) (hgl ⟨_, he₃⟩ q j₃ rfl)
  have hA := R2.nd2P_vertexIndex h hM hg _ hr hnd ⟨_, he₂⟩ ⟨_, he₃⟩ h23' hk
  have hS₃ := snd_eq_mk_iff_of_index_eq_vertexIndex h huv hM hg N hN f hxy i₀ hBr (hends _)
    (hk3.trans hA.symm)
  -- the sheets of `B κ₂`: `E₂` and one more sheet `a`
  have hE2S : ∀ l, N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l →
      (B (P.attach ⟨_, he₂⟩)).val.2 = Quotient.mk _ l := fun l hl ↦
    snd_eq_mk_of_inc N (hgl ⟨_, he₂⟩ p j₂ rfl) hl
  have hE : M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ =
      {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l}.ncard := by
    rw [← f.edgeIndex_toGraphIso]; exact edgeIndex_mk _ _ _
  have hk2' : N.datum.vertexIndex (B (P.attach ⟨_, he₂⟩)) =
      M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ + 1 := hk2
  have hdiff : ({l | (B (P.attach ⟨_, he₂⟩)).val.2 = Quotient.mk _ l} \
      {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l}).ncard = 1 := by
    rw [Set.ncard_sdiff (s := {l | N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l})
      (t := {l | (B (P.attach ⟨_, he₂⟩)).val.2 = Quotient.mk _ l}) (fun l hl ↦ hE2S l hl)
      (Set.toFinite _), ncard_snd_eq_mk, hk2', ← hE]
    omega
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hdiff
  have haS : ∀ l, (B (P.attach ⟨_, he₂⟩)).val.2 = Quotient.mk _ l ↔
      N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l ∨ l = a := fun l ↦ by
    have := Set.ext_iff.mp ha l
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff] at this
    by_cases hl : N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) l
    · exact iff_of_true (hE2S l hl) (.inl hl)
    · rw [← this]
      exact ⟨fun h' ↦ .inr ⟨h', hl⟩, fun h' ↦ h'.elim (fun h'' ↦ absurd h'' hl) (·.1)⟩
  have hSa := (Set.ext_iff.mp ha a).mpr rfl
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hSa
  have hcov : ∀ κ, κ = P.attach ⟨_, he₂⟩ ∨ κ = P.attach ⟨_, he₃⟩ ∨ κ = P.attach ⟨_, he₃⟩ :=
    fun κ ↦ by
      have h1 : (P.attach ⟨_, he₂⟩).val ≠ (P.attach ⟨_, he₃⟩).val := fun h' ↦ ha23 (Fin.ext h')
      have := κ.isLt; have := (P.attach ⟨_, he₂⟩).isLt; have := (P.attach ⟨_, he₃⟩).isLt
      rcases (by omega : κ.val = (P.attach ⟨_, he₂⟩).val ∨
        κ.val = (P.attach ⟨_, he₃⟩).val) with h' | h'
      exacts [.inl (Fin.ext h'), .inr (.inl (Fin.ext h'))]
  have key : ∀ z, (z = x ∨ z = y') → ∀ j k,
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j →
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) k →
      (N.datum.vertexRel z j k ↔ ((B (P.attach ⟨_, he₂⟩)).val.1 = z → (j = k ∨
        ((N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) j ∨ j = a) ∧
          (N.limit.edgeRel (f.tree.edgeEquiv p) (f.edgePerm p j₂) k ∨ k = a))))) := by
    intro z hz j k hj hk
    rw [vertexRel_iff_of_cover3 h huv hM hg N hN f hxy i₀ hBr hcov hz hj]
    simp only [haS, hS₃]
    by_cases hzz : (B (P.attach ⟨_, he₂⟩)).val.1 = z
    · have h3 : (B (P.attach ⟨_, he₃⟩)).val.1 ≠ z := fun h' ↦ hz23 (hzz.trans h'.symm)
      simp only [hzz, h3, true_and, false_and, or_false, forall_const]
    · have h3 : (B (P.attach ⟨_, he₃⟩)).val.1 = z := by
        rcases hz with rfl | rfl <;> rcases hends (P.attach ⟨_, he₂⟩) with h1 | h1 <;>
          rcases hends (P.attach ⟨_, he₃⟩) with h2 | h2 <;>
          first | exact h2 | exact absurd h1 hzz | exact absurd (h1.trans h2.symm) hz23
      exact iff_of_true (.inr (.inr (.inl ⟨h3, hj, hk⟩))) fun h' ↦ absurd h' hzz
  refine ⟨hnc, a, vertexRel_of_snd_eq_mk h huv hM hg N hN f hxy i₀ hBr (hends _)
    ((haS a).mpr (.inr rfl)), hSa.2, fun j k hj hk ↦ ⟨fun hp ↦ ⟨?_, ?_⟩, fun hp ↦ ⟨?_, ?_⟩⟩⟩
  · rw [key x (.inl rfl) j k hj hk, hsx]
    exact ⟨fun h' ↦ h' hp, fun h' _ ↦ h'⟩
  · exact (key y' (.inr rfl) j k hj hk).mpr fun h' ↦
      absurd ((hsx.mpr hp).symm.trans h') hxney
  · have hy2 : (B (P.attach ⟨_, he₂⟩)).val.1 = y' :=
      (hends _).resolve_left fun h' ↦ hp (hsx.mp h')
    rw [key y' (.inr rfl) j k hj hk]
    exact ⟨fun h' ↦ h' hy2, fun h' _ ↦ h'⟩
  · exact (key x (.inl rfl) j k hj hk).mpr fun h' ↦ absurd (hsx.mp h') hp

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- The vertices `[w₀, i]` of `G₀`: `[w₀, a] = [w₀, b]` iff `a ∼ b`. -/
theorem mk_eq_mk_iff_vertexRel (w : V(T.contract {t.val})) (a b : Fin d) :
    ((⟨⟨w, Quotient.mk _ a⟩, M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)) =
      ⟨⟨w, Quotient.mk _ b⟩, M₀.mem_vertexSet_graph _⟩) ↔ M₀.vertexRel w a b := by
  constructor
  · intro h'
    have := congrArg Subtype.val h'
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
    exact Quotient.exact this
  · intro h'
    exact Subtype.ext (congrArg (Sigma.mk w) (Quotient.sound h'))

/-- DV19, §6.7, Case {w2-r2}: the sheets `j` of the limit with `r₀ ≥ 1` at `[w₀, f⁻¹(j)]` are
those of the class of `f(A₀)`, `A₀ = [w₀, i₀]` the vertex with `r₀ = 2` (`R2.r_eq_zero_of_ne`). -/
theorem R2.one_le_r_iff (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (i₀ : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ = 2) {L : M.Labelling m m} (N : CompatibleMember L M₀)
    (f : M₀.Iso N.limit) (j : Fin d) :
    1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
      Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
      M₀.mem_vertexSet_graph _⟩ ↔
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j := by
  have hiff : M₀.vertexRel (contractVertex {t.val} u) i₀
      ((f.vertexPerm (contractVertex {t.val} u)).symm j) ↔
      N.limit.vertexRel (f.tree.vertexEquiv (contractVertex {t.val} u))
        (f.vertexPerm (contractVertex {t.val} u) i₀) j := by
    rw [f.vertexRel_iff, Equiv.apply_symm_apply]
  constructor
  · intro h1
    by_contra hne
    have hv : (⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)) ≠
        ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ := fun h' ↦
      hne (hiff.mp ((M₀.vertexRel _).iseqv.symm ((mk_eq_mk_iff_vertexRel _ _ _).mp h')))
    have := R2.r_eq_zero_of_ne h huv hM.isChangeMinimal hg hw rfl hr rfl hv
    omega
  · intro hj
    rw [show (⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩,
        M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)) =
        ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ from
      (mk_eq_mk_iff_vertexRel _ _ _).mpr ((M₀.vertexRel _).iseqv.symm (hiff.mpr hj)), hr]
    norm_num

/-- DV19, §6.7, Case {w2-r2-nd2-P} (U, L4026–4060): two members with the same side `X` (one edge
at `w₀`), with pictures at the vertex `A₀ = [w₀, i₀]` with `r₀ = 2`, `Neigh_nd(A₀) = {[p, j₂],
[q, j₃]}`, `k₃ = k₂ + 2`, are isomorphic. Over the end with `p` each has the one class
`E₂ ∪ {a}` with `a` on a dangling edge above `p` (`R2.Nd2P.rel`); they match by
`π = (ψ_p a₁ a₂) ∘ ψ_p` and the same swap beyond `p` (`W3.match_IIa`, `members_unique_of_match`). -/
theorem R2.Nd2P.members_unique (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) (i₀ : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩
      = 2)
    (hnd : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 2)
    {L : M.Labelling m m} (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)), ∀ j : Fin d,
      Quotient.mk _ j = e.val.2 → ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e)
    {p q : E(T.contract {t.val})} {j₂ j₃ : Fin d}
    (he₂ : (⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
    (he₃ : (⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
      M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))) (hpq : p ≠ q)
    (hk : M₀.edgeIndex ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ =
      M₀.edgeIndex ⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ + 2)
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') {x y : V(N.tree)}
    (hxy : N.tree.IsLink N.edge.val x.val y.val) {x' y' : V(N'.tree)}
    (hxy' : N'.tree.IsLink N'.edge.val x'.val y'.val) {X : Set E(T.contract {t.val})}
    (hα : N.side f x ∩ W4.edgesAt t u = X) (hα' : N'.side f' x' ∩ W4.edgesAt t u = X)
    {a : E(T.contract {t.val})} (haW : (T.contract {t.val}).Inc a.val (contractVertex {t.val}
      u).val)
    (hX : X = {a} ∨ X = ∅)
    (hpic : ∀ i : Fin d, 1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ →
      (∃ P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ m, N.HasPictureVia f _ P) ∧
      ∃ P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ m, N'.HasPictureVia f' _ P)
    {P P' : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩
      m} (hP : N.HasPictureVia f _ P)
    (hP' : N'.HasPictureVia f' _ P') :
    N.SameBranchVia f N' f' := by
  classical
  obtain ⟨hψv, hψe, hψvp, hψep⟩ := psi_facts f f'
  obtain ⟨hnc, a₁, ha₁A, ha₁E, hrel₁⟩ :=
    R2.Nd2P.rel h huv hM hg hw i₀ hr hnd ℓ hℓ he₂ he₃ hpq hk N hN f hf hxy hP
  obtain ⟨-, a₂, ha₂A, ha₂E, hrel₂⟩ :=
    R2.Nd2P.rel h huv hM hg hw i₀ hr hnd ℓ hℓ he₂ he₃ hpq hk N' hN' f' hf' hxy' hP'
  have hX1 : X.ncard = 1 := hα ▸ hnc
  have hXW : X ⊆ W4.edgesAt t u := hα ▸ Set.inter_subset_right
  have hpW : p ∈ W4.edgesAt t u := (M₀.graph_inc.mp he₂.1).1
  have hsd : p ∈ N.side f x ↔ p ∈ X := by
    rw [← hα]; exact ⟨fun h' ↦ ⟨h', hpW⟩, fun h' ↦ h'.1⟩
  have hsd' : p ∈ N'.side f' x' ↔ p ∈ X := by
    rw [← hα']; exact ⟨fun h' ↦ ⟨h', hpW⟩, fun h' ↦ h'.1⟩
  have hψw : ∀ i j, (N.limit.comap f.tree M₀.isTree).vertexRel (contractVertex {t.val} u) i j ↔
      (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u) i)
          ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u) j) := fun i j ↦
            by
    have := (f.toComap.symm.trans f'.toComap).vertexRel_iff (contractVertex {t.val} u) i j
    rwa [hψv] at this
  have hc₂ := hψvp (contractVertex {t.val} u) i₀
  -- the facts of `M₂` for the moves beyond `p`
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue :=
    h.danglingNoGlue hg (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.2.1
  have hdng₂ : (N'.limit.comap f'.tree M₀.isTree).toDTMorphism.DanglingNoGlue :=
    Iso.danglingNoGlue f'.toComap hdng₀
  have hndA₂ : ¬ (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingVertex
      ⟨⟨(contractVertex {t.val} u).val, (contractVertex {t.val} u).prop⟩,
        Quotient.mk _ ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u)
          (f.vertexPerm (contractVertex {t.val} u) i₀))⟩ := by
    rw [hc₂, ← Iso.toComap_vertexPerm,
      ← isDanglingVertex_iff_of_iso f'.toComap f'.toComap_tree_vertexEquiv]
    intro hd
    have h0 : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) =
          0 := ndDegree_eq_zero_of_isDanglingVertex hd
    omega
  have huniq : ∀ k, M₀.vertexRel (contractVertex {t.val} u) i₀ k →
      ¬ M₀.graph.IsDanglingEdge ⟨p, Quotient.mk _ k⟩ → M₀.edgeRel p j₂ k := by
    intro k hk hnd'
    have hmem : (⟨⟨p, Quotient.mk _ k⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
        M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) :=
      ⟨M₀.graph_inc.mpr ⟨hpW, k, rfl, Quotient.sound ((M₀.vertexRel _).iseqv.symm hk)⟩, hnd'⟩
    have hne : (⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ≠
        ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩ := fun h' ↦
      hpq (congrArg (fun e : E(M₀.graph) ↦ e.val.1) h')
    have hsub : ({⟨⟨p, Quotient.mk _ j₂⟩, M₀.mem_edgeSet_graph' _⟩,
        ⟨⟨q, Quotient.mk _ j₃⟩, M₀.mem_edgeSet_graph' _⟩} : Set E(M₀.graph)) ⊆
        M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) := by
      rintro _ (rfl | rfl)
      exacts [he₂, he₃]
    have heq := Set.eq_of_subset_of_ncard_le hsub (by
      rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_pair hne]) (Set.toFinite _)
    rw [← heq] at hmem
    rcases hmem with h' | h'
    · have h'' := congrArg Subtype.val h'
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h''
      exact (M₀.edgeRel p).iseqv.symm (Quotient.exact h'')
    · exact absurd (congrArg (fun e : E(M₀.graph) ↦ e.val.1) h') hpq
  have hdir₂ : ∀ k, (N'.limit.comap f'.tree M₀.isTree).vertexRel
      ⟨(contractVertex {t.val} u).val, (contractVertex {t.val} u).prop⟩ (f'.vertexPerm
        (contractVertex {t.val} u) i₀) k →
      ¬ (N'.limit.comap f'.tree M₀.isTree).graph.IsDanglingEdge ⟨p, Quotient.mk _ k⟩ →
      (N'.limit.comap f'.tree M₀.isTree).edgeRel p (f'.edgePerm p j₂) k := by
    intro k hk hnd'
    have := edgeRel_of_not_isDanglingEdge f'.toComap f'.toComap_tree_vertexEquiv
      f'.toComap_tree_edgeEquiv (contractVertex {t.val} u).prop i₀ hpW huniq k
      (by rw [Iso.toComap_vertexPerm]; exact hk) hnd'
    rwa [Iso.toComap_edgePerm] at this
  have hQ₁ := R2.one_le_r_iff h huv hM hg hw i₀ hr N f
  have hQ₂ := R2.one_le_r_iff h huv hM hg hw i₀ hr N' f'
  have hπw : ∀ (π : Equiv.Perm (Fin d)), (∀ j, (N.limit.comap f.tree M₀.isTree).vertexRel
      ⟨(contractVertex {t.val} u).val, (contractVertex {t.val} u).prop⟩ (f.vertexPerm
        (contractVertex {t.val} u) i₀) j →
      (N'.limit.comap f'.tree M₀.isTree).vertexRel ⟨(contractVertex {t.val} u).val, (contractVertex
        {t.val} u).prop⟩
        ((f.toComap.symm.trans f'.toComap).vertexPerm ⟨(contractVertex {t.val} u).val,
          (contractVertex {t.val} u).prop⟩ (f.vertexPerm (contractVertex {t.val} u) i₀)) (π j)) →
      ∀ j, 1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm j)⟩, M₀.mem_vertexSet_graph _⟩
          →
      (N'.limit.comap f'.tree M₀.isTree).vertexRel (contractVertex {t.val} u)
        ((f.toComap.symm.trans f'.toComap).vertexPerm (contractVertex {t.val} u) j) (π j) := fun π
          h1 j hj ↦
    ((N'.limit.comap f'.tree M₀.isTree).vertexRel _).iseqv.trans
      ((hψw _ _).mp ((N.limit.vertexRel _).iseqv.symm ((hQ₁ j).mp hj))) (h1 j ((hQ₁ j).mp hj))
  have hτ₀ : ∀ (τ : E(T.contract {t.val}) → Equiv.Perm (Fin d)),
      (∀ e j, ¬ (N'.limit.comap f'.tree M₀.isTree).vertexRel ⟨(contractVertex {t.val} u).val,
        (contractVertex {t.val} u).prop⟩
        ((f.toComap.symm.trans f'.toComap).vertexPerm ⟨(contractVertex {t.val} u).val,
          (contractVertex {t.val} u).prop⟩ (f.vertexPerm (contractVertex {t.val} u) i₀)) j →
            τ e j = j) →
      ∀ e j, ¬ 1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u,
        Quotient.mk _ ((f'.vertexPerm (contractVertex {t.val} u)).symm j)⟩, M₀.mem_vertexSet_graph
          _⟩ →
      τ e j = j := fun τ h6 e j hj ↦
    h6 e j fun h' ↦ hj ((hQ₂ j).mpr (by rw [← hc₂]; exact h'))
  by_cases hpX : p ∈ X
  · obtain ⟨π, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := match_IIa (contractVertex {t.val} u).prop
      (f.toComap.symm.trans f'.toComap) hψv hψe hdng₂ p
      hpW _ hndA₂ (Ru₁ := N.datum.vertexRel x) (Rv₁ := N.datum.vertexRel y)
      (Ru₂ := N'.datum.vertexRel x') (Rv₂ := N'.datum.vertexRel y') hc₂.symm (hψep p j₂).symm
      hdir₂ ha₁A ha₁E ha₂A ha₂E
      (fun j k hj hk ↦ ((hrel₁ j k hj hk).1 (hsd.mpr hpX)).2)
      (fun j k hj hk ↦ ((hrel₂ j k hj hk).1 (hsd'.mpr hpX)).2)
      (fun j k hj hk ↦ ((hrel₁ j k hj hk).1 (hsd.mpr hpX)).1)
      (fun j k hj hk ↦ ((hrel₂ j k hj hk).1 (hsd'.mpr hpX)).1)
    refine members_unique_of_match h huv hM hg hH N N' hN hN' f hf f' hf' hxy hxy' hα hα' haW hX
      hpic π τ (hπw π h1) (fun j k hj hk ↦ h2 j k ((hQ₁ j).mp hj) ((hQ₁ k).mp hk))
      (fun j k hj hk ↦ h3 j k ((hQ₁ j).mp hj) ((hQ₁ k).mp hk)) h4 h5 (hτ₀ τ h6)
      (fun e he heX j hj ↦ ?_) (fun e he heX j hj ↦ ?_) h9
    · by_cases hep : e = p
      · subst hep
        exact h7 j ((hQ₁ j).mp hj)
      · exact absurd heX ((mem_iff_not_mem_of_ncard hw hXW hX1 hpW he hep).mp hpX)
    · exact h8 e he (fun h' ↦ heX (h' ▸ hpX)) j ((hQ₁ j).mp hj)
  · obtain ⟨π, τ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := match_IIa (contractVertex {t.val} u).prop
      (f.toComap.symm.trans f'.toComap) hψv hψe hdng₂ p
      hpW _ hndA₂ (Ru₁ := N.datum.vertexRel y) (Rv₁ := N.datum.vertexRel x)
      (Ru₂ := N'.datum.vertexRel y') (Rv₂ := N'.datum.vertexRel x') hc₂.symm (hψep p j₂).symm
      hdir₂ ha₁A ha₁E ha₂A ha₂E
      (fun j k hj hk ↦ ((hrel₁ j k hj hk).2 (fun h' ↦ hpX (hsd.mp h'))).2)
      (fun j k hj hk ↦ ((hrel₂ j k hj hk).2 (fun h' ↦ hpX (hsd'.mp h'))).2)
      (fun j k hj hk ↦ ((hrel₁ j k hj hk).2 (fun h' ↦ hpX (hsd.mp h'))).1)
      (fun j k hj hk ↦ ((hrel₂ j k hj hk).2 (fun h' ↦ hpX (hsd'.mp h'))).1)
    refine members_unique_of_match h huv hM hg hH N N' hN hN' f hf f' hf' hxy hxy' hα hα' haW hX
      hpic π τ (hπw π h1) (fun j k hj hk ↦ h3 j k ((hQ₁ j).mp hj) ((hQ₁ k).mp hk))
      (fun j k hj hk ↦ h2 j k ((hQ₁ j).mp hj) ((hQ₁ k).mp hk)) h4 h5 (hτ₀ τ h6)
      (fun e he heX j hj ↦ ?_) (fun e he heX j hj ↦ ?_) h9
    · exact h8 e he (fun h' ↦ hpX (h' ▸ heX)) j ((hQ₁ j).mp hj)
    · by_cases hep : e = p
      · subst hep
        exact h7 j ((hQ₁ j).mp hj)
      · exact absurd ((mem_iff_not_mem_of_ncard hw hXW hX1 hpW he hep).mpr heX) hpX

end R1


section Dispatch

/-! The dispatch uses `R2.nd2_edgeMap_ne` (W2Balance), proved through the self member, so it is
stated for `α β : Type`, like the E rows and `balancing`. -/

open W3

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)} {m : ℕ}

/-- DV19, §6.7, Case {w2} (U, L3576–4238: "`T^(q)` and the position determine `M^(q)`"), the
statement of `W2.members_unique` for `α β : Type`: two members of `P*(M₀)` on the same tree (ends
`x`, `x'` with the same side) with the same position (`edgeData`, attach partition, `edgesAt`) at
every vertex above `w₀` with `r₀ ≥ 1` are isomorphic. A side with both edges at `w₀` is turned into
the empty side by exchanging the ends (`mem_side_iff_not_mem_side`). With one vertex of `r₀ = 2`:
`R2.Nd3.class_match` (nd 3) or `R2.Nd2P.members_unique` (nd 2; `R2.Nd2M.false`); with two of
`r₀ = 1`: `R1.class_match` at each (`members_unique_of_classes`). -/
theorem members_unique_of_hD (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {L : M.Labelling m m}
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') (x : V(N.tree)) (hx : N.tree.Inc N.edge.val x.val)
    (x' : V(N'.tree)) (hx' : N'.tree.Inc N'.edge.val x'.val)
    (hS : N.side f x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u)
    (hD : ∀ (A₀ : V(M₀.graph)), M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u →
      1 ≤ M₀.toDTMorphism.r A₀ → ∃ (P P' : LocalPicture M₀ A₀ m),
        N.HasPictureVia f A₀ P ∧ N'.HasPictureVia f' A₀ P' ∧ P.edgeData = P'.edgeData ∧
        (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
        ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε)) :
    N.SameBranchVia f N' f' := by
  classical
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  obtain ⟨ℓ, hℓ⟩ := exists_labels h hM hg L
  have hE2 : (W4.edgesAt t u).ncard = 2 := W3.ncard_edgesAt.trans hw
  have hpic : ∀ i : Fin d, 1 ≤ M₀.toDTMorphism.r ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ →
      (∃ P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ m, N.HasPictureVia f _ P) ∧
      ∃ P : LocalPicture M₀ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i⟩,
        M₀.mem_vertexSet_graph _⟩ m, N'.HasPictureVia f' _ P := fun i hi ↦ by
    obtain ⟨P, P', hP, hP', -⟩ := hD _ rfl hi
    exact ⟨⟨P, hP⟩, P', hP'⟩
  obtain ⟨y, hxy⟩ : ∃ y : V(N.tree), N.tree.IsLink N.edge.val x.val y.val := by
    obtain ⟨y, hy⟩ := hx
    exact ⟨⟨y, hy.right_mem⟩, hy⟩
  obtain ⟨y', hxy'⟩ : ∃ y' : V(N'.tree), N'.tree.IsLink N'.edge.val x'.val y'.val := by
    obtain ⟨y', hy⟩ := hx'
    exact ⟨⟨y', hy.right_mem⟩, hy⟩
  -- it is enough to treat a side other than all the edges at `w₀`
  suffices key : ∀ (x y : V(N.tree)) (x' y' : V(N'.tree)),
      N.tree.IsLink N.edge.val x.val y.val → N'.tree.IsLink N'.edge.val x'.val y'.val →
      N.side f x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u →
      N.side f x ∩ W4.edgesAt t u ≠ W4.edgesAt t u → N.SameBranchVia f N' f' by
    by_cases hall : N.side f x ∩ W4.edgesAt t u = W4.edgesAt t u
    · have hall' : N'.side f' x' ∩ W4.edgesAt t u = W4.edgesAt t u := hS ▸ hall
      have hy0 : ∀ (N₁ : CompatibleMember L M₀), N₁.datum.InPStar g M₀ → ∀ (f₁ : M₀.Iso N₁.limit)
          (x₁ y₁ : V(N₁.tree)), N₁.tree.IsLink N₁.edge.val x₁.val y₁.val →
          N₁.side f₁ x₁ ∩ W4.edgesAt t u = W4.edgesAt t u →
          N₁.side f₁ y₁ ∩ W4.edgesAt t u = ∅ := fun N₁ hN₁ f₁ x₁ y₁ h₁ hall₁ ↦ by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hs hsW
        rw [CompatibleMember.mem_side_iff_not_mem_side h huv hg hcmM N₁ hN₁.1.2.2.1 f₁ h₁ hsW] at hs
        exact hs (Set.inter_subset_left (hall₁.symm ▸ hsW : s ∈ N₁.side f₁ x₁ ∩ _))
      refine key y x y' x' hxy.symm hxy'.symm ?_ ?_
      · rw [hy0 N hN f x y hxy hall, hy0 N' hN' f' x' y' hxy' hall']
      · rw [hy0 N hN f x y hxy hall]
        intro h'
        rw [← h', Set.ncard_empty] at hE2
        omega
    · exact key x y x' y' hxy hxy' hS hall
  intro x y x' y' hxy hxy' hS hall
  -- the side is `{a}` or `∅`
  obtain ⟨a, haW, hXa⟩ : ∃ a : E(T.contract {t.val}),
      (T.contract {t.val}).Inc a.val (contractVertex {t.val} u).val ∧
      (N.side f x ∩ W4.edgesAt t u = {a} ∨ N.side f x ∩ W4.edgesAt t u = ∅) := by
    have hlt : (N.side f x ∩ W4.edgesAt t u).ncard < 2 := by
      rw [← hE2]
      exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_right, hall⟩)
        (Set.toFinite _)
    rcases (by omega : (N.side f x ∩ W4.edgesAt t u).ncard = 0 ∨
      (N.side f x ∩ W4.edgesAt t u).ncard = 1) with h0 | h1
    · obtain ⟨a, ha⟩ : (W4.edgesAt t u).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      exact ⟨a, ha, .inr ((Set.ncard_eq_zero (Set.toFinite _)).mp h0)⟩
    · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
      exact ⟨a, (Set.inter_subset_right (ha ▸ Set.mem_singleton a : a ∈ _)), .inl ha⟩
  have hα : N.side f x ∩ W4.edgesAt t u = N.side f x ∩ W4.edgesAt t u := rfl
  have hα' : N'.side f' x' ∩ W4.edgesAt t u = N.side f x ∩ W4.edgesAt t u := hS.symm
  rcases exists_r_cases h huv hM hg hw with ⟨A₀, hA₀, hr⟩ | ⟨A₀, B₀, hA₀, hB₀, hAB, hrA, hrB⟩
  · -- Case {w2-r2}
    obtain ⟨⟨w₁, c₀⟩, hm⟩ := A₀
    change w₁ = contractVertex {t.val} u at hA₀
    subst hA₀
    obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c₀
    have hndA := not_isDanglingVertex_of_r_ne_zero h huv hM hg (A₀ := ⟨⟨contractVertex {t.val} u,
      Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩) rfl (by rw [hr]; norm_num)
    have h1 := h.ndDegree_mem hM hg hH ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩
    have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph
      (M₀.mem_vertexSet_graph _) hndA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    obtain ⟨P, P', hP, hP', -, -, -⟩ := hD ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
      M₀.mem_vertexSet_graph _⟩ rfl (by rw [hr]; norm_num)
    -- the one vertex above `w₀` with `r₀ ≥ 1` is `A₀`
    have hVA : ∀ c, 1 ≤ M₀.toDTMorphism.r (⟨⟨contractVertex {t.val} u, Quotient.mk _ ((f.vertexPerm
      (contractVertex {t.val} u)).symm c)⟩,
          M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)) →
            (⟨⟨contractVertex {t.val} u, Quotient.mk _ ((f.vertexPerm (contractVertex {t.val}
              u)).symm c)⟩,
          M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)) =
        ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ := fun c hc ↦ by
      by_contra hne
      have := R2.r_eq_zero_of_ne h huv hcmM hg hw rfl hr rfl hne
      omega
    have h1' : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 0 ∨
          M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 2 ∨
        M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 3 := h1
    have h2' : 2 ≤ M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) := h2
    rcases (show M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 2 ∨
          M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
        Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 3 by omega) with hnd | hnd
    · -- Case {w2-r2-nd2}: only {w2-r2-nd2-P} occurs
      obtain ⟨e₂', e₃', hab, hS2⟩ := Set.ncard_eq_two.mp
        (show (M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))).ncard = 2 by
          rw [← ndDegree_eq_ncard_ndEdges, hnd])
      have ha : e₂' ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) := by
        rw [hS2]; exact Set.mem_insert _ _
      have hb : e₃' ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) := by
        rw [hS2]; exact Set.mem_insert_of_mem _ rfl
      have hne : (⟨e₂', ha⟩ : M₀.graph.ndEdges _) ≠ ⟨e₃', hb⟩ := fun h' ↦
        hab (congrArg Subtype.val h')
      have hφ := R2.nd2_edgeMap_ne h huv hM hg (hH.trans hHm) hw ⟨⟨contractVertex {t.val} u,
        Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩ rfl hr hnd L ⟨e₂', ha⟩
        ⟨e₃', hb⟩ hne
      have main : ∀ (s₂ s₃ : E(M₀.graph)) (h₂ : s₂ ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u,
        Quotient.mk _ i₀⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)))
          (h₃ : s₃ ∈ M₀.graph.ndEdges (⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x))),
          M₀.toDTMorphism.edgeMap s₂ ≠ M₀.toDTMorphism.edgeMap s₃ →
          M₀.edgeIndex s₃ = M₀.edgeIndex s₂ + 2 → N.SameBranchVia f N' f' := by
        intro s₂ s₃ h₂ h₃ hφ' hk'
        obtain ⟨⟨p, c₂⟩, hm₂⟩ := s₂
        obtain ⟨j₂, rfl⟩ := Quotient.exists_rep c₂
        obtain ⟨⟨q, c₃⟩, hm₃⟩ := s₃
        obtain ⟨j₃, rfl⟩ := Quotient.exists_rep c₃
        change p ≠ q at hφ'
        exact R2.Nd2P.members_unique h huv hM hg hH hw i₀ hr hnd ℓ
          (hℓ ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, M₀.mem_vertexSet_graph _⟩) h₂ h₃ hφ'
            hk' N N'
          hN hN' f hf f' hf' hxy hxy' hα hα' haW hXa hpic hP hP'
      rcases R2.nd2_cardinality h hM hg ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩ hr hnd ⟨e₂', ha⟩ ⟨e₃', hb⟩ hne with hk | hk | hk
      · exact (R2.Nd2M.false h huv hM hg hH hw ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩,
        M₀.mem_vertexSet_graph _⟩ rfl hr hnd _ _ hφ hne hk).elim
      · exact main e₂' e₃' ha hb hφ hk
      · exact main e₃' e₂' hb ha (Ne.symm hφ) hk
    · -- Case {w2-r2-nd3}
      refine members_unique_of_classes h huv hM hg hH N N' hN hN' f hf f' hf' hxy hxy' hα hα'
        haW hXa hpic fun c hc ↦ ?_
      have hV := hVA c hc
      have hrV : M₀.toDTMorphism.r (⟨⟨contractVertex {t.val} u, Quotient.mk _ ((f.vertexPerm
        (contractVertex {t.val} u)).symm c)⟩,
          M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)) = 2 := by rw [hV]; exact hr
      have hndV : M₀.graph.ndDegree (⟨contractVertex {t.val} u, Quotient.mk _ ((f.vertexPerm
        (contractVertex {t.val} u)).symm c)⟩ :
          Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) = 3 := by
        have hVs : (⟨contractVertex {t.val} u, Quotient.mk _ ((f.vertexPerm (contractVertex {t.val}
          u)).symm c)⟩ :
            Σ x : V(T.contract {t.val}), Quotient (M₀.vertexRel x)) =
            ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ := congrArg Subtype.val hV
        rw [hVs]; exact hnd
      obtain ⟨Q, Q', hQ, hQ', hDQ, hpartQ, hedgQ⟩ := hD _ rfl hc
      have := R2.Nd3.class_match h huv hM hg hw ((f.vertexPerm (contractVertex {t.val} u)).symm c)
        hrV hndV ℓ
        (hℓ ⟨⟨contractVertex {t.val} u, Quotient.mk _ ((f.vertexPerm (contractVertex {t.val}
          u)).symm c)⟩, M₀.mem_vertexSet_graph _⟩)
        N N' hN hN' f hf f' hf' hxy hxy' hα hα' hQ hQ' hDQ hpartQ hedgQ
      rwa [Equiv.apply_symm_apply] at this
  · -- Case {w2-r1}: the classes of `A₀` and `B₀`
    refine members_unique_of_classes h huv hM hg hH N N' hN hN' f hf f' hf' hxy hxy' hα hα'
      haW hXa hpic fun c hc ↦ ?_
    have hrV : M₀.toDTMorphism.r (⟨⟨contractVertex {t.val} u, Quotient.mk _ ((f.vertexPerm
      (contractVertex {t.val} u)).symm c)⟩,
          M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)) = 1 := by
      by_cases hVA : (⟨⟨contractVertex {t.val} u, Quotient.mk _ ((f.vertexPerm (contractVertex
        {t.val} u)).symm c)⟩,
          M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)) = A₀
      · rw [hVA]; exact hrA
      by_cases hVB : (⟨⟨contractVertex {t.val} u, Quotient.mk _ ((f.vertexPerm (contractVertex
        {t.val} u)).symm c)⟩,
          M₀.mem_vertexSet_graph _⟩ : V(M₀.graph)) = B₀
      · rw [hVB]; exact hrB
      have := r_eq_zero_of_ne_of_ne h huv hM hg hw hA₀ hB₀ rfl hAB hVA hVB hrA hrB
      omega
    obtain ⟨Q, Q', hQ, hQ', hDQ, -, -⟩ := hD _ rfl hc
    have := R1.class_match h huv hM hg hH hw ((f.vertexPerm (contractVertex {t.val} u)).symm c) hrV
      ℓ
      (hℓ ⟨⟨contractVertex {t.val} u, Quotient.mk _ ((f.vertexPerm (contractVertex {t.val} u)).symm
        c)⟩, M₀.mem_vertexSet_graph _⟩) N N' hN
      hN' f hf f' hf' hxy hxy' hα hα' hQ hQ' hDQ
    rwa [Equiv.apply_symm_apply] at this

/-- DV19, §6.7, Case {w2} ("`T^(q)` and the position determine `M^(q)`"). Two members of `P*(M₀)`
on the same tree (at ends `x`, `x'` getting the same edges at `w₀`) whose pictures at every
vertex above `w₀` with `r₀ ≥ 1` are in the same position are isomorphic: some pictures there have
the same `edgeData`, the same attach partition of the non-dangling edges at the vertex, and the
same edges at the vertex of each of them (`LocalPicture.edgesAt`). The attach data matter when
labels coincide: Base I.a and I.b of {w2-r2-nd3-M-11}, and the two alternatives of II.2, then
have the same `edgeData`. -/
theorem members_unique (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {L : M.Labelling m m}
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') (x : V(N.tree)) (hx : N.tree.Inc N.edge.val x.val)
    (x' : V(N'.tree)) (hx' : N'.tree.Inc N'.edge.val x'.val)
    (hS : N.side f x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u)
    (hD : ∀ (A₀ : V(M₀.graph)), M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u →
      1 ≤ M₀.toDTMorphism.r A₀ → ∃ (P P' : LocalPicture M₀ A₀ m),
        N.HasPictureVia f A₀ P ∧ N'.HasPictureVia f' A₀ P' ∧ P.edgeData = P'.edgeData ∧
        (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
        ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε)) :
    Nonempty (N.datum.Iso N'.datum) :=
  let ⟨ψ, _⟩ := members_unique_of_hD h huv hM hg hH hw N N' hN hN' f hf f' hf' x hx x' hx' hS hD
  ⟨ψ⟩

/-- DV19, §6.7, Case {w2}, with the identifications (Var26 Rem. 4.6): the members are the same
branch through `f` and `f'` (`SameBranchVia`). -/
theorem members_unique_sameBranchVia (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph))
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {L : M.Labelling m m}
    (N N' : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (hN' : N'.datum.InPStar g M₀)
    (f : M₀.Iso N.limit) (hf : CompatibleVia L N.labelling f) (f' : M₀.Iso N'.limit)
    (hf' : CompatibleVia L N'.labelling f') (x : V(N.tree)) (hx : N.tree.Inc N.edge.val x.val)
    (x' : V(N'.tree)) (hx' : N'.tree.Inc N'.edge.val x'.val)
    (hS : N.side f x ∩ W4.edgesAt t u = N'.side f' x' ∩ W4.edgesAt t u)
    (hD : ∀ (A₀ : V(M₀.graph)), M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u →
      1 ≤ M₀.toDTMorphism.r A₀ → ∃ (P P' : LocalPicture M₀ A₀ m),
        N.HasPictureVia f A₀ P ∧ N'.HasPictureVia f' A₀ P' ∧ P.edgeData = P'.edgeData ∧
        (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
        ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε)) :
    N.SameBranchVia f N' f' :=
  members_unique_of_hD h huv hM hg hH hw N N' hN hN' f hf f' hf' x hx x' hx' hS hD

end Dispatch

end W2

end GluingDatum

end DV19
