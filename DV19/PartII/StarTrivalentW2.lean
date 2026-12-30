/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.StarTrivalent

/-!
# The star at a trivalent limit: Case {w2} and the assembly (Var26, Prop. 4.8(1))

Var26, Prop. 4.8(1) (L1058) when `val w₀ = 2` (DV19, §6.7, Case {w2}): `Star(M₀)` has signed
multiplicities summing to `0`. The leaves are those of `DV19.GluingDatum.W2.exists_members_slots`
(Constructions/W2Self), with a member from the E row in every slot (not `M` in its own): the C rows
(`W2.R2.nd3_profile`, `W2.R1.exists_position`) give completeness through the U row
(`DV19.GluingDatum.W2.members_unique_sameBranchVia`), and the B rows of `PartII/StarMultRows` give
the sum. Two members in different slots are different branches: one branch has one side and one
picture up to reversal (`SameBranchVia.side_picture`), and the position of a picture fixes its slot.
Case {w2-r2-nd2} does not occur: there `det A_M = 0` (`W2.R2.Nd2P.det_eq_zero`).

## Main statements

* `DV19.GluingDatum.LocalPicture.edgesAt_reverse`, `.reverse_attach_eq_iff`.
* `DV19.GluingDatum.W2.R2.star_of_positions`: one leaf of Case {w2-r2}.
* `DV19.GluingDatum.W2.star`: Case {w2}.
* `DV19.GluingDatum.star_trivalent`: Var26, Prop. 4.8(1).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

section Reverse

variable {α β : Type} {T : Graph α β} {d : ℕ} {t : E(T)} {m : ℕ}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A₀ : V(M₀.graph)}

/-- A picture read backwards has, at the vertex `n - k`, the edges it had at `k`. -/
theorem LocalPicture.edgesAt_reverse (P : LocalPicture M₀ A₀ m) (k : Fin (P.length + 1)) :
    P.reverse.edgesAt k.rev = P.edgesAt k := by
  classical
  have hp : ∀ i : Fin P.length, (i.castSucc = k.rev ∨ i.succ = k.rev) ↔
      (i.rev.castSucc = k ∨ i.rev.succ = k) := fun i ↦ by
    have e : ∀ a b : Fin (P.length + 1), a = b.rev ↔ a.rev = b := fun a b ↦
      ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [← h, Fin.rev_rev]⟩
    rw [e, e, Fin.rev_castSucc, Fin.rev_succ, or_comm]
  change ((Finset.univ.filter fun i : Fin P.length ↦ i.castSucc = k.rev ∨ i.succ = k.rev).val.map
    fun i ↦ (P.edgeSize i.rev, P.edgeLabel i.rev)) =
    (Finset.univ.filter fun i : Fin P.length ↦ i.castSucc = k ∨ i.succ = k).val.map
      fun i ↦ (P.edgeSize i, P.edgeLabel i)
  simp only [hp, Finset.filter_val]
  conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.filter_map,
    Multiset.map_map]
  rfl

/-- A picture read backwards has the same edges at the direction of each edge at `A₀`. -/
theorem LocalPicture.reverse_edgesAt_attach (P : LocalPicture M₀ A₀ m)
    (ε : M₀.graph.ndEdges A₀.val) :
    P.reverse.edgesAt (P.reverse.attach ε) = P.edgesAt (P.attach ε) :=
  P.edgesAt_reverse _

/-- A picture read backwards has the same attach partition. -/
theorem LocalPicture.reverse_attach_eq_iff (P : LocalPicture M₀ A₀ m)
    (ε ε' : M₀.graph.ndEdges A₀.val) :
    P.reverse.attach ε = P.reverse.attach ε' ↔ P.attach ε = P.attach ε' :=
  Fin.rev_inj

end Reverse

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)}

namespace W2

/-- Var26, Prop. 4.8(1) in Case {w2-r2} (DV19, §6.7), the assembly of one leaf: `A₀` is the
vertex above `w₀` with `r₀(A₀) = 2`, and the slots `q ∈ Fin r` are given by the number `τ q ≤ 1`
of edges at `w₀` on the chosen side, the edge data `D q` of the picture at `A₀`, and a condition
`Dc q` on it that does not see the direction of the picture (`hrev`). The position of a picture
of a member fixes its slot (`hslot`). If every slot holds a member (E row), every member's picture
lies in a slot whose pictures have its edge data, attach partition and edges at each direction
(C row), and members with the listed pictures have signed multiplicities summing to `0` (B row),
then so has `Star(M₀)`. As `DV19.GluingDatum.W3.star_of_list`, without asking the slots to
differ in `τ` or `D` (two edges at `A₀` may carry one label). -/
theorem R2.star_of_positions (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hndA : ¬ M₀.graph.IsDanglingVertex A₀.val)
    (hnd₃ : M₀.graph.ndDegree A₀.val ≤ 3) {r : ℕ} (τ : Fin r → ℕ) (hτ : ∀ q, τ q ≤ 1)
    (D : Fin r → Multiset (ℕ × Fin m)) (Dc : Fin r → LocalPicture M₀ A₀ m → Prop)
    (hrev : ∀ q P, Dc q (LocalPicture.reverse P) → Dc q P)
    (hslot : ∀ (N : CompatibleMember L M₀), N.datum.InPStar g M₀ → ∀ (f : M₀.Iso N.limit),
      CompatibleVia L N.labelling f → ∀ (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
      N.tree.Inc N.edge.val x.val → N.HasPictureVia f A₀ P → ∃ σ, ∀ q,
        (N.side f x ∩ W4.edgesAt t u).ncard = τ q → P.edgeData = D q → Dc q P → q = σ)
    (hex : ∀ q, ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
      (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧
        N.tree.Inc N.edge.val x.val ∧ (N.side f x ∩ W4.edgesAt t u).ncard = τ q ∧
        N.HasPictureVia f A₀ P ∧ (P.edgeData = D q ∧ Dc q P))
    (hcov : ∀ (N' : CompatibleMember L M₀) (f' : M₀.Iso N'.limit) (x' : V(N'.tree))
      (P' : LocalPicture M₀ A₀ m), N'.datum.InPStar g M₀ → CompatibleVia L N'.labelling f' →
      N'.tree.Inc N'.edge.val x'.val → N'.HasPictureVia f' A₀ P' →
      ∃ q, ((N'.side f' x' ∩ W4.edgesAt t u).ncard = 1 ↔ τ q = 1) ∧
        ∀ (N : CompatibleMember L M₀), N.datum.InPStar g M₀ → ∀ (f : M₀.Iso N.limit),
          CompatibleVia L N.labelling f → ∀ (x : V(N.tree)) (P : LocalPicture M₀ A₀ m),
          N.tree.Inc N.edge.val x.val → (N.side f x ∩ W4.edgesAt t u).ncard = τ q →
          N.HasPictureVia f A₀ P → (P.edgeData = D q ∧ Dc q P) → P.edgeData = P'.edgeData ∧
            (∀ ε ε', P.attach ε = P.attach ε' ↔ P'.attach ε = P'.attach ε') ∧
            ∀ ε, P.edgesAt (P.attach ε) = P'.edgesAt (P'.attach ε))
    (hsum : ∀ (N : Fin r → CompatibleMember L M₀), (∀ q, (N q).datum.InPStar g M₀) →
      ∀ (f : ∀ q, M₀.Iso (N q).limit), (∀ q, CompatibleVia L (N q).labelling (f q)) →
      (∀ q, ∃ (x : V((N q).tree)) (P : LocalPicture M₀ A₀ m),
        (N q).tree.Inc (N q).edge.val x.val ∧ ((N q).side (f q) x ∩ W4.edgesAt t u).ncard = τ q ∧
        (N q).HasPictureVia (f q) A₀ P ∧ P.edgeData = D q) →
      ∑ q, (N q).labelling.signedMult = 0) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
  classical
  have hcm : M.toDTMorphism.IsChangeMinimal :=
    (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1.2.2.1
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  choose Nm fm x P hN hf hx hτx hP hSig using hex
  have hpic : ∀ q, ∃ (x : V((Nm q).tree)) (P : LocalPicture M₀ A₀ m),
      (Nm q).tree.Inc (Nm q).edge.val x.val ∧
      ((Nm q).side (fm q) x ∩ W4.edgesAt t u).ncard = τ q ∧
      (Nm q).HasPictureVia (fm q) A₀ P ∧ (P.edgeData = D q ∧ Dc q P) :=
    fun q ↦ ⟨x q, P q, hx q, hτx q, hP q, hSig q⟩
  refine exists_starList_of_members hM Nm hN fm hf (fun q q' hb ↦ ?_) (fun N' f' hf' hN' ↦ ?_)
    (hsum Nm hN fm hf fun q ↦ ⟨x q, P q, hx q, hτx q, hP q, (hSig q).1⟩)
  · -- Distinct slots are distinct branches: one branch has one side and one picture, whose
    -- position fixes the slot.
    obtain ⟨x', hx', hS, hpic'⟩ := hb.side_picture hM h huv hg (hN q) (hN q') (hf q) (hf q')
      (x q) (hx q)
    have hττ : τ q = τ q' := by
      have h1 : ((Nm q').side (fm q') x' ∩ W4.edgesAt t u).ncard = τ q := by rw [hS, hτx q]
      obtain ⟨y, hxy⟩ := hx q'
      rcases hx'.eq_or_eq_of_isLink hxy with h' | h'
      · rw [show x' = x q' from Subtype.ext h', hτx q'] at h1
        exact h1.symm
      · have hadd := ncard_side_add_two h huv hcm hg hw (Nm q') (hN q').1.2.2.1 (fm q')
          (y := ⟨y, hxy.right_mem⟩) hxy
        rw [hτx q', show (⟨y, hxy.right_mem⟩ : V((Nm q').tree)) = x' from Subtype.ext h'.symm,
          h1] at hadd
        have := hτ q
        have := hτ q'
        omega
    have hPq : (Nm q').HasPictureVia (fm q') A₀ (P q) := hpic' A₀ hA₀ (P q) (hP q)
    have hSq' : (P q).edgeData = D q' ∧ Dc q' (P q) := by
      rcases hPq.eq_or_eq_reverse (hP q') with h' | h'
      · rw [← h']
        exact hSig q'
      · have h2 := hSig q'
        rw [h', LocalPicture.edgeData_reverse] at h2
        exact ⟨h2.1, hrev q' _ h2.2⟩
    obtain ⟨σ, hσ⟩ := hslot (Nm q') (hN q') (fm q') (hf q') (x q') (P q) (hx q') hPq
    exact (hσ q (by rw [hτx q', hττ]) (hSig q).1 (hSig q).2).trans
      (hσ q' (hτx q') hSq'.1 hSq'.2).symm
  · -- Every full-dimensional compatible member is one of them (C and U rows).
    have hNP : N'.datum.InPStar g M₀ :=
      InCStar.inPStar ⟨hN', N'.edge, N'.limit, N'.isLimit, ⟨f'.symm⟩⟩
    obtain ⟨q, z, z', hz, hz', hS, hD⟩ := R2.cover_of_slots h huv hM hg hw A₀ hA₀ hr hndA hnd₃ τ
      hτ (fun q P ↦ P.edgeData = D q ∧ Dc q P) Nm fm hpic
      (fun N₁ f₁ x₁ P₁ hN₁ hf₁ hx₁ hP₁ ↦ by
        obtain ⟨q, hq, hall⟩ := hcov N₁ f₁ x₁ P₁ hN₁ hf₁ hx₁ hP₁
        exact ⟨q, hq, hall (Nm q) (hN q) (fm q) (hf q)⟩) N' f' hNP hf'
    exact ⟨q, members_unique_sameBranchVia h huv hM hg hH' hw (Nm q) N' (hN q) hNP (fm q) (hf q)
      f' hf' z hz z' hz' hS hD⟩

/-- Var26, Prop. 4.8(1) in Case {w2-r2-nd3-M-11} (DV19, §6.7): `k₁ = k₂ = 1`, three slots: Base I
with `e₁` or `e₂` at the leaf of size `1` (`τ = 0`), and II.1 (`τ = 1`). -/
theorem R2.M11.star (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : M₀.edgeIndex e₁.val = 1 ∧ M₀.edgeIndex e₂.val = 1) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
  classical
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val :=
    not_isDanglingVertex_of_r_ne_zero h huv hM hg hA₀ (by omega)
  have hinv := fun (q : CompatibleMember L M₀) ↦ R2.nd3_inv h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
    e₁ e₂ e₃ he hφ (.inl hM') q
  let τ : Fin 3 → ℕ := ![0, 0, 1]
  let D : Fin 3 → Multiset (ℕ × Fin m) := ![{(1, ℓ e₁.val), (1, ℓ e₁.val)},
    {(1, ℓ e₂.val), (1, ℓ e₂.val)}, {(2, ℓ e₃.val)}]
  let Dc : Fin 3 → LocalPicture M₀ A₀ m → Prop := ![fun P ↦ P.attach e₁ ≠ P.attach e₃,
    fun P ↦ P.attach e₂ ≠ P.attach e₃, fun _ ↦ True]
  have hD2 : ({(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)} :
      Multiset (ℕ × Fin m)) = D 2 := by
    change _ = {(2, ℓ e₃.val)}
    rw [hk.1, hk.2]
  refine R2.star_of_positions L huv hM h hg hH hw A₀ hA₀ hr hndA hnd.le τ
    (fun q ↦ by fin_cases q <;> simp [τ]) D Dc (fun q P hP ↦ ?_) (fun N hN f hf x P hx hP ↦ ?_)
    (fun q ↦ ?_) (fun N' f' x' P' hN' hf' hx' hP' ↦ ?_)
    (fun N hN f hf hpic ↦ R2.M11.sum_signedMult_eq_zero h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hM' hk N hN f hf hpic)
  · -- The conditions do not see the direction of the picture.
    fin_cases q
    · exact fun h' ↦ hP ((P.reverse_attach_eq_iff e₁ e₃).mpr h')
    · exact fun h' ↦ hP ((P.reverse_attach_eq_iff e₂ e₃).mpr h')
    · trivial
  · -- The position of a picture fixes its slot.
    obtain ⟨c, h0, h1, h2, h3, h4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hφ N hN f hf x hx hP
    fin_cases c
    · obtain ⟨hc, -, -, -, -, a23, -⟩ := h0 rfl
      refine ⟨0, fun q hτ _ hDc ↦ ?_⟩
      fin_cases q
      · rfl
      · exact absurd a23 hDc
      · exact absurd hτ hc
    · obtain ⟨hc, -, -, -, a13, -⟩ := h1 rfl
      refine ⟨1, fun q hτ _ hDc ↦ ?_⟩
      fin_cases q
      · exact absurd a13 hDc
      · rfl
      · exact absurd hτ hc
    · obtain ⟨hc, -⟩ := h2 rfl
      refine ⟨2, fun q hτ _ _ ↦ ?_⟩
      fin_cases q
      · exact absurd (hc.symm.trans hτ) (by simp [τ])
      · exact absurd (hc.symm.trans hτ) (by simp [τ])
      · rfl
    · exfalso
      obtain ⟨-, -, -, -, s, hs, hsk, -⟩ := h3 rfl
      clear h0 h1 h2 h4
      omega
    · exfalso
      obtain ⟨-, -, -, -, s, hs, hsk, -⟩ := h4 rfl
      clear h0 h1 h2 h3
      omega
  · -- E row.
    fin_cases q
    · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ := R2.M.exists_member_sel h
        huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 0 0 _
        (.inl ⟨rfl, rfl, hk.1, rfl⟩)
      exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h7 rfl⟩
    · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -, h8, -, -⟩ := R2.M.exists_member_sel h
        huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 1 0 _
        (.inr (.inl ⟨rfl, rfl, hk.2, rfl⟩))
      exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h8 rfl⟩
    · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.M.exists_member_sel h huv hM hg
        hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 2 1 _
        (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
      exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6.trans hD2, trivial⟩
  · -- C row: the slot of a member, by the position of its picture.
    obtain ⟨c, hb0, hb1, hb2, hb3, hb4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hφ N' hN' f' hf' x' hx' hP'
    fin_cases c
    · obtain ⟨hc, -, -, -, b13, -, -, bD⟩ := hb0 rfl
      refine ⟨0, iff_of_false hc (by simp [τ]), fun N hN f hf x P hx hτx hP hS ↦
        ⟨hS.1.trans bD.symm, hinv N N' hN hN' f hf f' hf' x hx x' hx' hP hP' ?_
          (hS.1.trans bD.symm) (fun _ ↦ .inl ⟨hS.2, b13⟩) fun h1 ↦ ?_⟩⟩
      · rw [hτx]; exact iff_of_false (by simp [τ]) hc
      · rw [hτx] at h1; simp [τ] at h1
    · obtain ⟨hc, -, -, -, -, b23, -, bD⟩ := hb1 rfl
      refine ⟨1, iff_of_false hc (by simp [τ]), fun N hN f hf x P hx hτx hP hS ↦
        ⟨hS.1.trans bD.symm, hinv N N' hN hN' f hf f' hf' x hx x' hx' hP hP' ?_
          (hS.1.trans bD.symm) (fun _ ↦ .inr ⟨hS.2, b23⟩) fun h1 ↦ ?_⟩⟩
      · rw [hτx]; exact iff_of_false (by simp [τ]) hc
      · rw [hτx] at h1; simp [τ] at h1
    · obtain ⟨hc, -, -, -, -, bD⟩ := hb2 rfl
      refine ⟨2, iff_of_true hc (by simp [τ]), fun N hN f hf x P hx hτx hP hS ↦
        ⟨hS.1.trans (bD.trans hD2).symm, hinv N N' hN hN' f hf f' hf' x hx x'
          hx' hP hP' ?_ (hS.1.trans (bD.trans hD2).symm) (fun h1 ↦ ?_)
          fun _ ↦ .inr (.inr ?_)⟩⟩
      · rw [hτx]; exact iff_of_true (by simp [τ]) hc
      · rw [hτx] at h1; simp [τ] at h1
      · rw [hS.1]; simp [D]
    · exfalso
      obtain ⟨-, -, -, -, s, hs, hsk, -⟩ := hb3 rfl
      clear hb0 hb1 hb2 hb4
      omega
    · exfalso
      obtain ⟨-, -, -, -, s, hs, hsk, -⟩ := hb4 rfl
      clear hb0 hb1 hb2 hb3
      omega

/-- Var26, Prop. 4.8(1) in Case {w2-r2-nd3-M-1k} (DV19, §6.7): `k₁ = 1 < k₂`, three slots: Base I
with `e₁` at the leaf (`τ = 0`), II.2 with the leaf at `e₂`, and II.1. -/
theorem R2.M1k.star (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : M₀.edgeIndex e₁.val = 1 ∧ 2 ≤ M₀.edgeIndex e₂.val) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
  classical
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val :=
    not_isDanglingVertex_of_r_ne_zero h huv hM hg hA₀ (by omega)
  have hinv := fun (q : CompatibleMember L M₀) ↦ R2.nd3_inv h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
    e₁ e₂ e₃ he hφ (.inl hM') q
  let τ : Fin 3 → ℕ := ![0, 1, 1]
  let D : Fin 3 → Multiset (ℕ × Fin m) := ![{(1, ℓ e₁.val), (1, ℓ e₁.val)},
    {(1, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)}, {(M₀.edgeIndex e₂.val + 1, ℓ e₃.val)}]
  let Dc : Fin 3 → LocalPicture M₀ A₀ m → Prop := ![fun P ↦ P.attach e₁ ≠ P.attach e₃,
    fun P ↦ P.edgesAt (P.attach e₁) = {(M₀.edgeIndex e₁.val, ℓ e₁.val)}, fun _ ↦ True]
  have hD1 : ∀ s : ℕ, M₀.edgeIndex e₁.val + s = M₀.edgeIndex e₃.val →
      ({(M₀.edgeIndex e₁.val, ℓ e₁.val), (s, ℓ e₂.val)} : Multiset (ℕ × Fin m)) = D 1 := by
    intro s hs
    change _ = {(1, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)}
    rw [hk.1, show s = M₀.edgeIndex e₂.val - 1 by omega]
  have hD2 : ({(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)} : Multiset (ℕ × Fin m)) =
      D 2 := by
    change _ = {(M₀.edgeIndex e₂.val + 1, ℓ e₃.val)}
    rw [hk.1, add_comm]
  refine R2.star_of_positions L huv hM h hg hH hw A₀ hA₀ hr hndA hnd.le τ
    (fun q ↦ by fin_cases q <;> simp [τ]) D Dc (fun q P hP ↦ ?_) (fun N hN f hf x P hx hP ↦ ?_)
    (fun q ↦ ?_) (fun N' f' x' P' hN' hf' hx' hP' ↦ ?_)
    (fun N hN f hf hpic ↦ R2.M1k.sum_signedMult_eq_zero h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hM' hk N hN f hf hpic)
  · -- The conditions do not see the direction of the picture.
    fin_cases q
    · exact fun h' ↦ hP ((P.reverse_attach_eq_iff e₁ e₃).mpr h')
    · exact (P.reverse_edgesAt_attach e₁).symm.trans hP
    · trivial
  · -- The position of a picture fixes its slot.
    obtain ⟨c, h0, h1, h2, h3, h4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hφ N hN f hf x hx hP
    fin_cases c
    · obtain ⟨hc, -⟩ := h0 rfl
      refine ⟨0, fun q hτ _ _ ↦ ?_⟩
      fin_cases q
      · rfl
      · exact absurd hτ hc
      · exact absurd hτ hc
    · exfalso
      obtain ⟨-, hkb, -⟩ := h1 rfl
      clear h0 h2 h3 h4
      omega
    · obtain ⟨hc, -, -, -, -, aD⟩ := h2 rfl
      refine ⟨2, fun q hτ hD _ ↦ ?_⟩
      fin_cases q
      · exact absurd (hc.symm.trans hτ) (by simp [τ])
      · exact absurd (congrArg Multiset.card (hD.symm.trans aD)) (by simp [D])
      · rfl
    · exfalso
      obtain ⟨-, -, -, -, s, hs, hsk, -⟩ := h3 rfl
      clear h0 h1 h2 h4
      omega
    · obtain ⟨hc, -, -, -, s, -, -, -, -, -, aD⟩ := h4 rfl
      refine ⟨1, fun q hτ hD _ ↦ ?_⟩
      fin_cases q
      · exact absurd (hc.symm.trans hτ) (by simp [τ])
      · rfl
      · exact absurd (congrArg Multiset.card (hD.symm.trans aD)) (by simp [D])
  · -- E row.
    fin_cases q
    · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ := R2.M.exists_member_sel h huv
        hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 0 0 _ (.inl ⟨rfl, rfl, hk.1, rfl⟩)
      exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h7 rfl⟩
    · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -, -, -, h10⟩ := R2.M.exists_member_sel h huv
        hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 4 1 _
        (.inr (.inr (.inr (.inr ⟨rfl, rfl, hk.2, rfl⟩))))
      exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6.trans (hD1 _ (by omega)), h10 rfl⟩
    · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.M.exists_member_sel h huv hM hg hH hw
        A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 2 1 _ (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
      exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6.trans hD2, trivial⟩
  · -- C row: the slot of a member, by the position of its picture.
    obtain ⟨c, hb0, hb1, hb2, hb3, hb4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hφ N' hN' f' hf' x' hx' hP'
    fin_cases c
    · obtain ⟨hc, -, -, -, b13, -, -, bD⟩ := hb0 rfl
      refine ⟨0, iff_of_false hc (by simp [τ]), fun N hN f hf x P hx hτx hP hS ↦
        ⟨hS.1.trans bD.symm, hinv N N' hN hN' f hf f' hf' x hx x' hx' hP hP' ?_
          (hS.1.trans bD.symm) (fun _ ↦ .inl ⟨hS.2, b13⟩) fun h1 ↦ ?_⟩⟩
      · rw [hτx]; exact iff_of_false (by simp [τ]) hc
      · rw [hτx] at h1; simp [τ] at h1
    · exfalso
      obtain ⟨-, hkb, -⟩ := hb1 rfl
      clear hb0 hb2 hb3 hb4
      omega
    · obtain ⟨hc, -, -, -, -, bD⟩ := hb2 rfl
      refine ⟨2, iff_of_true hc (by simp [τ]), fun N hN f hf x P hx hτx hP hS ↦
        ⟨hS.1.trans (bD.trans hD2).symm, hinv N N' hN hN' f hf f' hf' x hx x'
          hx' hP hP' ?_ (hS.1.trans (bD.trans hD2).symm) (fun h1 ↦ ?_)
          fun _ ↦ .inr (.inr ?_)⟩⟩
      · rw [hτx]; exact iff_of_true (by simp [τ]) hc
      · rw [hτx] at h1; simp [τ] at h1
      · rw [hS.1]; simp [D]
    · exfalso
      obtain ⟨-, -, -, -, s, hs, hsk, -⟩ := hb3 rfl
      clear hb0 hb1 hb2 hb4
      omega
    · obtain ⟨hc, -, -, -, s, -, hsk, bE1, -, -, bD⟩ := hb4 rfl
      refine ⟨1, iff_of_true hc (by simp [τ]), fun N hN f hf x P hx hτx hP hS ↦
        ⟨hS.1.trans (bD.trans (hD1 s hsk)).symm, hinv N N' hN hN' f hf f' hf' x hx
          x' hx' hP hP' ?_ (hS.1.trans (bD.trans (hD1 s hsk)).symm) (fun h1 ↦ ?_)
          fun _ ↦ .inr (.inl ⟨hS.2, bE1⟩)⟩⟩
      · rw [hτx]; exact iff_of_true (by simp [τ]) hc
      · rw [hτx] at h1; simp [τ] at h1

/-- Var26, Prop. 4.8(1) in Case {w2-r2-nd3-M-kk} (DV19, §6.7): `k₁, k₂ ≥ 2`, three slots: II.2
with the leaf at `e₂` or at `e₁`, and II.1, all with `τ = 1`. -/
theorem R2.Mkk.star (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val)
    (hk : 2 ≤ M₀.edgeIndex e₁.val ∧ 2 ≤ M₀.edgeIndex e₂.val) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
  classical
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val :=
    not_isDanglingVertex_of_r_ne_zero h huv hM hg hA₀ (by omega)
  have hinv := fun (q : CompatibleMember L M₀) ↦ R2.nd3_inv h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
    e₁ e₂ e₃ he hφ (.inl hM') q
  let τ : Fin 3 → ℕ := ![1, 1, 1]
  let D : Fin 3 → Multiset (ℕ × Fin m) :=
    ![{(M₀.edgeIndex e₁.val - 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)},
      {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)},
      {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}]
  let Dc : Fin 3 → LocalPicture M₀ A₀ m → Prop :=
    ![fun P ↦ P.edgesAt (P.attach e₂) = {(M₀.edgeIndex e₂.val, ℓ e₂.val)},
      fun P ↦ P.edgesAt (P.attach e₁) = {(M₀.edgeIndex e₁.val, ℓ e₁.val)}, fun _ ↦ True]
  have hD0 : ∀ s : ℕ, s + M₀.edgeIndex e₂.val = M₀.edgeIndex e₃.val →
      ({(s, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)} : Multiset (ℕ × Fin m)) = D 0 := by
    intro s hs
    change _ = {(M₀.edgeIndex e₁.val - 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)}
    rw [show s = M₀.edgeIndex e₁.val - 1 by omega]
  have hD1 : ∀ s : ℕ, M₀.edgeIndex e₁.val + s = M₀.edgeIndex e₃.val →
      ({(M₀.edgeIndex e₁.val, ℓ e₁.val), (s, ℓ e₂.val)} : Multiset (ℕ × Fin m)) = D 1 := by
    intro s hs
    change _ = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val - 1, ℓ e₂.val)}
    rw [show s = M₀.edgeIndex e₂.val - 1 by omega]
  refine R2.star_of_positions L huv hM h hg hH hw A₀ hA₀ hr hndA hnd.le τ
    (fun q ↦ by fin_cases q <;> simp [τ]) D Dc (fun q P hP ↦ ?_) (fun N hN f hf x P hx hP ↦ ?_)
    (fun q ↦ ?_) (fun N' f' x' P' hN' hf' hx' hP' ↦ ?_)
    (fun N hN f hf hpic ↦ R2.Mkk.sum_signedMult_eq_zero h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hM' hk N hN f hf hpic)
  · -- The conditions do not see the direction of the picture.
    fin_cases q
    · exact (P.reverse_edgesAt_attach e₂).symm.trans hP
    · exact (P.reverse_edgesAt_attach e₁).symm.trans hP
    · trivial
  · -- The position of a picture fixes its slot.
    obtain ⟨c, h0, h1, h2, h3, h4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hφ N hN f hf x hx hP
    fin_cases c
    · exfalso
      obtain ⟨-, hk1, -⟩ := h0 rfl
      clear h1 h2 h3 h4
      omega
    · exfalso
      obtain ⟨-, hk2, -⟩ := h1 rfl
      clear h0 h2 h3 h4
      omega
    · obtain ⟨-, -, -, -, -, aD⟩ := h2 rfl
      refine ⟨2, fun q _ hD _ ↦ ?_⟩
      fin_cases q
      · exact absurd (congrArg Multiset.card (hD.symm.trans aD)) (by simp [D])
      · exact absurd (congrArg Multiset.card (hD.symm.trans aD)) (by simp [D])
      · rfl
    · obtain ⟨-, -, -, -, s, -, hsk, aE1, -, -, aD⟩ := h3 rfl
      refine ⟨0, fun q _ hD hDc ↦ ?_⟩
      fin_cases q
      · rfl
      · have hs : s = M₀.edgeIndex e₁.val :=
          congrArg Prod.fst (Multiset.singleton_inj.mp (aE1.symm.trans hDc))
        omega
      · exact absurd (congrArg Multiset.card (hD.symm.trans aD)) (by simp [D])
    · obtain ⟨-, -, -, -, s, -, hsk, -, aE2, -, aD⟩ := h4 rfl
      refine ⟨1, fun q _ hD hDc ↦ ?_⟩
      fin_cases q
      · have hs : s = M₀.edgeIndex e₂.val :=
          congrArg Prod.fst (Multiset.singleton_inj.mp (aE2.symm.trans hDc))
        omega
      · rfl
      · exact absurd (congrArg Multiset.card (hD.symm.trans aD)) (by simp [D])
  · -- E row.
    fin_cases q
    · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -, -, h9, -⟩ := R2.M.exists_member_sel h
        huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 3 1 _
        (.inr (.inr (.inr (.inl ⟨rfl, rfl, hk.1, rfl⟩))))
      exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h9 rfl⟩
    · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -, -, -, h10⟩ := R2.M.exists_member_sel h
        huv hM hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 4 1 _
        (.inr (.inr (.inr (.inr ⟨rfl, rfl, hk.2, rfl⟩))))
      exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h10 rfl⟩
    · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.M.exists_member_sel h huv hM hg
        hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hM' 2 1 _
        (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
      exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, trivial⟩
  · -- C row: the slot of a member, by the position of its picture.
    obtain ⟨c, hb0, hb1, hb2, hb3, hb4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hφ N' hN' f' hf' x' hx' hP'
    fin_cases c
    · exfalso
      obtain ⟨-, hk1, -⟩ := hb0 rfl
      clear hb1 hb2 hb3 hb4
      omega
    · exfalso
      obtain ⟨-, hk2, -⟩ := hb1 rfl
      clear hb0 hb2 hb3 hb4
      omega
    · obtain ⟨hc, -, -, -, -, bD⟩ := hb2 rfl
      refine ⟨2, iff_of_true hc (by simp [τ]), fun N hN f hf x P hx hτx hP hS ↦
        ⟨hS.1.trans bD.symm, hinv N N' hN hN' f hf f' hf' x hx x' hx' hP hP' ?_
          (hS.1.trans bD.symm) (fun h1 ↦ ?_) fun _ ↦ .inr (.inr ?_)⟩⟩
      · rw [hτx]; exact iff_of_true (by simp [τ]) hc
      · rw [hτx] at h1; simp [τ] at h1
      · rw [hS.1]; simp [D]
    · obtain ⟨hc, -, -, -, s, -, hsk, -, bE2, -, bD⟩ := hb3 rfl
      refine ⟨0, iff_of_true hc (by simp [τ]), fun N hN f hf x P hx hτx hP hS ↦
        ⟨hS.1.trans (bD.trans (hD0 s hsk)).symm, hinv N N' hN hN' f hf f' hf'
          x hx x' hx' hP hP' ?_ (hS.1.trans (bD.trans (hD0 s hsk)).symm) (fun h1 ↦ ?_)
          fun _ ↦ .inl ⟨hS.2, bE2⟩⟩⟩
      · rw [hτx]; exact iff_of_true (by simp [τ]) hc
      · rw [hτx] at h1; simp [τ] at h1
    · obtain ⟨hc, -, -, -, s, -, hsk, bE1, -, -, bD⟩ := hb4 rfl
      refine ⟨1, iff_of_true hc (by simp [τ]), fun N hN f hf x P hx hτx hP hS ↦
        ⟨hS.1.trans (bD.trans (hD1 s hsk)).symm, hinv N N' hN hN' f hf f' hf'
          x hx x' hx' hP hP' ?_ (hS.1.trans (bD.trans (hD1 s hsk)).symm) (fun h1 ↦ ?_)
          fun _ ↦ .inr (.inl ⟨hS.2, bE1⟩)⟩⟩
      · rw [hτx]; exact iff_of_true (by simp [τ]) hc
      · rw [hτx] at h1; simp [τ] at h1

/-- Var26, Prop. 4.8(1) in Case {w2-r2-nd3-P} (DV19, §6.7): `k₃ = k₁ + k₂ + 1`, three slots: II.2
with the leaf at `e₂` or at `e₁`, and II.1, all with `τ = 1`. -/
theorem R2.P.star (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (ℓ : E(M₀.graph) → Fin m)
    (hℓ : ∀ e ∈ M₀.graph.ndEdges A₀.val, ∀ j : Fin d, Quotient.mk _ j = e.val.2 →
      ∃ h : E(combinatorialType M.graph),
        (⟨ofContractEdge e.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
          h.val ∧ L.source h = ℓ e) (e₁ e₂ e₃ : M₀.graph.ndEdges A₀.val) (he : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧
            e₂ ≠ e₃)
    (hφ : M₀.toDTMorphism.edgeMap e₁ = M₀.toDTMorphism.edgeMap e₂ ∧
      M₀.toDTMorphism.edgeMap e₂ ≠ M₀.toDTMorphism.edgeMap e₃)
    (hcP : M₀.edgeIndex e₃.val = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val + 1) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
  classical
  have hndA : ¬ M₀.graph.IsDanglingVertex A₀.val :=
    not_isDanglingVertex_of_r_ne_zero h huv hM hg hA₀ (by omega)
  have hinv := fun (q : CompatibleMember L M₀) ↦ R2.nd3_inv h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
    e₁ e₂ e₃ he hφ (.inr hcP) q
  have p1 := M₀.edgeIndex_pos e₁.val
  have p2 := M₀.edgeIndex_pos e₂.val
  let τ : Fin 3 → ℕ := ![1, 1, 1]
  let D : Fin 3 → Multiset (ℕ × Fin m) :=
    ![{(M₀.edgeIndex e₁.val + 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)},
      {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val + 1, ℓ e₂.val)},
      {(M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val, ℓ e₃.val)}]
  let Dc : Fin 3 → LocalPicture M₀ A₀ m → Prop :=
    ![fun P ↦ P.edgesAt (P.attach e₂) = {(M₀.edgeIndex e₂.val, ℓ e₂.val)},
      fun P ↦ P.edgesAt (P.attach e₁) = {(M₀.edgeIndex e₁.val, ℓ e₁.val)}, fun _ ↦ True]
  have hD0 : ∀ s : ℕ, s + M₀.edgeIndex e₂.val = M₀.edgeIndex e₃.val →
      ({(s, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)} : Multiset (ℕ × Fin m)) = D 0 := by
    intro s hs
    change _ = {(M₀.edgeIndex e₁.val + 1, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)}
    rw [show s = M₀.edgeIndex e₁.val + 1 by omega]
  have hD1 : ∀ s : ℕ, M₀.edgeIndex e₁.val + s = M₀.edgeIndex e₃.val →
      ({(M₀.edgeIndex e₁.val, ℓ e₁.val), (s, ℓ e₂.val)} : Multiset (ℕ × Fin m)) = D 1 := by
    intro s hs
    change _ = {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val + 1, ℓ e₂.val)}
    rw [show s = M₀.edgeIndex e₂.val + 1 by omega]
  refine R2.star_of_positions L huv hM h hg hH hw A₀ hA₀ hr hndA hnd.le τ
    (fun q ↦ by fin_cases q <;> simp [τ]) D Dc (fun q P hP ↦ ?_) (fun N hN f hf x P hx hP ↦ ?_)
    (fun q ↦ ?_) (fun N' f' x' P' hN' hf' hx' hPic ↦ ?_)
    (fun N hN f hf hpic ↦ R2.P.sum_signedMult_eq_zero h huv hM hg hH hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hcP N hN f hf hpic)
  · -- The conditions do not see the direction of the picture.
    fin_cases q
    · exact (P.reverse_edgesAt_attach e₂).symm.trans hP
    · exact (P.reverse_edgesAt_attach e₁).symm.trans hP
    · trivial
  · -- The position of a picture fixes its slot.
    obtain ⟨c, h0, h1, h2, h3, h4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hφ N hN f hf x hx hP
    fin_cases c
    · exfalso
      obtain ⟨-, -, hk23, -⟩ := h0 rfl
      clear h1 h2 h3 h4
      omega
    · exfalso
      obtain ⟨-, -, hk13, -⟩ := h1 rfl
      clear h0 h2 h3 h4
      omega
    · obtain ⟨-, -, -, -, -, aD⟩ := h2 rfl
      refine ⟨2, fun q _ hD _ ↦ ?_⟩
      fin_cases q
      · exact absurd (congrArg Multiset.card (hD.symm.trans aD)) (by simp [D])
      · exact absurd (congrArg Multiset.card (hD.symm.trans aD)) (by simp [D])
      · rfl
    · obtain ⟨-, -, -, -, s, -, hsk, aE1, -, -, aD⟩ := h3 rfl
      refine ⟨0, fun q _ hD hDc ↦ ?_⟩
      fin_cases q
      · rfl
      · have hs : s = M₀.edgeIndex e₁.val :=
          congrArg Prod.fst (Multiset.singleton_inj.mp (aE1.symm.trans hDc))
        omega
      · exact absurd (congrArg Multiset.card (hD.symm.trans aD)) (by simp [D])
    · obtain ⟨-, -, -, -, s, -, hsk, -, aE2, -, aD⟩ := h4 rfl
      refine ⟨1, fun q _ hD hDc ↦ ?_⟩
      fin_cases q
      · have hs : s = M₀.edgeIndex e₂.val :=
          congrArg Prod.fst (Multiset.singleton_inj.mp (aE2.symm.trans hDc))
        omega
      · rfl
      · exact absurd (congrArg Multiset.card (hD.symm.trans aD)) (by simp [D])
  · -- E row.
    fin_cases q
    · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h7, -⟩ := R2.P.exists_member_sel h huv hM
        hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hcP 0 1 _ (.inl ⟨rfl, rfl, rfl⟩)
      exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h7 rfl⟩
    · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -, h8⟩ := R2.P.exists_member_sel h huv hM
        hg hH hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hcP 1 1 _ (.inr (.inl ⟨rfl, rfl, rfl⟩))
      exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, h8 rfl⟩
    · obtain ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, -⟩ := R2.P.exists_member_sel h huv hM hg hH
        hw A₀ hA₀ hr hnd L ℓ hℓ e₁ e₂ e₃ he hφ hcP 2 1 _ (.inr (.inr ⟨rfl, rfl, rfl⟩))
      exact ⟨N, f, x, P, h1, h2, h3, h4, h5, h6, trivial⟩
  · -- C row: the slot of a member, by the position of its picture.
    obtain ⟨c, hb0, hb1, hb2, hb3, hb4⟩ := R2.nd3_profile h huv hM hg hw A₀ hA₀ hr hnd ℓ hℓ
      e₁ e₂ e₃ he hφ N' hN' f' hf' x' hx' hPic
    fin_cases c
    · exfalso
      obtain ⟨-, -, hk23, -⟩ := hb0 rfl
      clear hb1 hb2 hb3 hb4
      omega
    · exfalso
      obtain ⟨-, -, hk13, -⟩ := hb1 rfl
      clear hb0 hb2 hb3 hb4
      omega
    · obtain ⟨hc, -, -, -, -, bD⟩ := hb2 rfl
      refine ⟨2, iff_of_true hc (by simp [τ]), fun N hN f hf x P hx hτx hP hS ↦
        ⟨hS.1.trans bD.symm, hinv N N' hN hN' f hf f' hf' x hx x' hx' hP hPic ?_
          (hS.1.trans bD.symm) (fun h1 ↦ ?_) fun _ ↦ .inr (.inr ?_)⟩⟩
      · rw [hτx]; exact iff_of_true (by simp [τ]) hc
      · rw [hτx] at h1; simp [τ] at h1
      · rw [hS.1]; simp [D]
    · obtain ⟨hc, -, -, -, s, -, hsk, -, bE2, -, bD⟩ := hb3 rfl
      refine ⟨0, iff_of_true hc (by simp [τ]), fun N hN f hf x P hx hτx hP hS ↦
        ⟨hS.1.trans (bD.trans (hD0 s hsk)).symm, hinv N N' hN hN' f hf f' hf'
          x hx x' hx' hP hPic ?_ (hS.1.trans (bD.trans (hD0 s hsk)).symm) (fun h1 ↦ ?_)
          fun _ ↦ .inl ⟨hS.2, bE2⟩⟩⟩
      · rw [hτx]; exact iff_of_true (by simp [τ]) hc
      · rw [hτx] at h1; simp [τ] at h1
    · obtain ⟨hc, -, -, -, s, -, hsk, bE1, -, -, bD⟩ := hb4 rfl
      refine ⟨1, iff_of_true hc (by simp [τ]), fun N hN f hf x P hx hτx hP hS ↦
        ⟨hS.1.trans (bD.trans (hD1 s hsk)).symm, hinv N N' hN hN' f hf f' hf'
          x hx x' hx' hP hPic ?_ (hS.1.trans (bD.trans (hD1 s hsk)).symm) (fun h1 ↦ ?_)
          fun _ ↦ .inr (.inl ⟨hS.2, bE1⟩)⟩⟩
      · rw [hτx]; exact iff_of_true (by simp [τ]) hc
      · rw [hτx] at h1; simp [τ] at h1

/-- Var26, Prop. 4.8(1) in Case {w2-r2-nd3} (DV19, §6.7): by the cardinality
(`W2.R2.nd3_cardinality`) the vertex `A₀` is in one of the leaves M-11, M-1k (with `e₁`, `e₂` in
either order), M-kk, P. -/
theorem R2.nd3_star (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 3) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
  obtain ⟨ℓ, hℓ⟩ := exists_labels h hM hg L
  obtain ⟨e₁, e₂, e₃, he, hφ, hcard⟩ := R2.nd3_cardinality h hM hg hw A₀ hA₀ hr hnd
  have p1 := M₀.edgeIndex_pos e₁.val
  have p2 := M₀.edgeIndex_pos e₂.val
  rcases hcard with ⟨hM1, hM2⟩ | ⟨hP1, hP2⟩
  · -- Cardinality M: `k₃ + 1 = k₁ + k₂`
    have hM' : M₀.edgeIndex e₃.val + 1 = M₀.edgeIndex e₁.val + M₀.edgeIndex e₂.val := by omega
    rcases (show M₀.edgeIndex e₁.val = 1 ∨ 2 ≤ M₀.edgeIndex e₁.val by omega) with h1 | h1 <;>
      rcases (show M₀.edgeIndex e₂.val = 1 ∨ 2 ≤ M₀.edgeIndex e₂.val by omega) with h2 | h2
    · exact R2.M11.star L huv hM h hg hH hw A₀ hA₀ hr hnd ℓ (hℓ A₀) e₁ e₂ e₃ he hφ hM' ⟨h1, h2⟩
    · exact R2.M1k.star L huv hM h hg hH hw A₀ hA₀ hr hnd ℓ (hℓ A₀) e₁ e₂ e₃ he hφ hM' ⟨h1, h2⟩
    · exact R2.M1k.star L huv hM h hg hH hw A₀ hA₀ hr hnd ℓ (hℓ A₀) e₂ e₁ e₃
        ⟨Ne.symm he.1, he.2.2, he.2.1⟩ ⟨hφ.1.symm, fun h' ↦ hφ.2 (hφ.1.symm.trans h')⟩
        (by omega) ⟨h2, h1⟩
    · exact R2.Mkk.star L huv hM h hg hH hw A₀ hA₀ hr hnd ℓ (hℓ A₀) e₁ e₂ e₃ he hφ hM' ⟨h1, h2⟩
  · -- Cardinality P: `k₃ = k₁ + k₂ + 1`
    exact R2.P.star L huv hM h hg hH hw A₀ hA₀ hr hnd ℓ (hℓ A₀) e₁ e₂ e₃ he hφ (by omega)

/-- DV19, §6.7, Case {w2-r2-nd2} does not occur when `M` is full-dimensional: Cardinality M is
impossible (`W2.R2.Nd2M.false`), and in Cardinality P `det A_M = 0` (`W2.R2.Nd2P.det_eq_zero`),
while `det A_M ≠ 0` (`DV19.GluingDatum.Labelling.det_matrix_ne_zero`). -/
theorem R2.nd2_false (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 2) (hnd : M₀.graph.ndDegree A₀.val = 2) : False := by
  classical
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hm : m ≤ Nat.card E(combinatorialType M₀.graph) + 1 := by omega
  have hN₀ : (CompatibleMember.self L h hm).datum.InPStar g M₀ :=
    InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩
  have hf₀ : CompatibleVia L (CompatibleMember.self L h hm).labelling (Iso.refl M₀) :=
    CompatibleVia.refl L
  obtain ⟨ℓ, hℓ⟩ := exists_labels h hM hg L
  obtain ⟨a, b, hab, hS⟩ := Set.ncard_eq_two.mp
    (show (M₀.graph.ndEdges A₀.val).ncard = 2 by rw [← ndDegree_eq_ncard_ndEdges, hnd])
  have ha : a ∈ M₀.graph.ndEdges A₀.val := by rw [hS]; exact Set.mem_insert _ _
  have hb : b ∈ M₀.graph.ndEdges A₀.val := by rw [hS]; exact Set.mem_insert_of_mem _ rfl
  let e₂ : M₀.graph.ndEdges A₀.val := ⟨a, ha⟩
  let e₃ : M₀.graph.ndEdges A₀.val := ⟨b, hb⟩
  have he : e₂ ≠ e₃ := fun h' ↦ hab (congrArg Subtype.val h')
  have hφ := R2.nd2_edgeMap_ne h huv hM hg hH hw A₀ hA₀ hr hnd L e₂ e₃ he
  have hdet := L.det_matrix_ne_zero hM
  rcases R2.nd2_cardinality h hM hg A₀ hr hnd e₂ e₃ he with hk | hk | hk
  · exact R2.Nd2M.false h huv hM hg hH' hw A₀ hA₀ hr hnd e₂ e₃ hφ he hk
  · exact hdet (R2.Nd2P.det_eq_zero h huv hM hg hH hw A₀ hA₀ hr hnd ℓ (hℓ A₀) e₂ e₃ hφ hk
      (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀) hf₀ u huv.inc_left)
  · exact hdet (R2.Nd2P.det_eq_zero h huv hM hg hH hw A₀ hA₀ hr hnd ℓ (hℓ A₀) e₃ e₂ (Ne.symm hφ)
      hk (CompatibleMember.self L h hm) hN₀ (Iso.refl M₀) hf₀ u huv.inc_left)

/-- Var26, Prop. 4.8(1) in Case {w2-r1} (DV19, §6.7, L4087–4237): two vertices `A₀ ≠ B₀` above
`w₀` have `r₀ = 1`. The picture of a member at `A₀` has one of two edge data `D 0 ≠ D 1`
(`W2.R1.Nd3.picture_cases`, `W2.R1.Nd2.picture_cases`), each held by a member (E row); members with
different pictures at `A₀` have different pictures at `B₀` (`W2.R1.edgeData_ne`), every picture
edge continues an edge of its size (`W2.R1.Nd3.factor_one`, `W2.R1.Nd2.factor_one`), and the B row
`DV19.GluingDatum.W2.R1.sum_signedMult_eq_zero` gives the sum. -/
theorem R1.star (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2)
    {A₀ B₀ : V(M₀.graph)} (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hB₀ : M₀.toDTMorphism.vertexMap B₀ = contractVertex {t.val} u) (hAB : A₀ ≠ B₀)
    (hrA : M₀.toDTMorphism.r A₀ = 1) (hrB : M₀.toDTMorphism.r B₀ = 1) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
  classical
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  have hcmM : M.toDTMorphism.IsChangeMinimal := hM.isChangeMinimal
  obtain ⟨ℓ, hℓ⟩ := exists_labels h hM hg L
  have hnd3 : ∀ C₀ : V(M₀.graph), M₀.graph.ndDegree C₀.val ≤ 3 := fun C₀ ↦ by
    have h1 := h.ndDegree_mem hM hg hH' C₀
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    omega
  have hndA := not_isDanglingVertex_of_r_ne_zero h huv hM hg hA₀ (by omega)
  have hndB := not_isDanglingVertex_of_r_ne_zero h huv hM hg hB₀ (by omega)
  -- The two slots at `A₀`, each held by a member, and every picture there in one of them.
  obtain ⟨D, hD01, hex, hcovD⟩ : ∃ D : Fin 2 → Multiset (ℕ × Fin m), D 0 ≠ D 1 ∧
      (∀ q, ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree))
        (P : LocalPicture M₀ A₀ m), N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧
          N.tree.Inc N.edge.val x.val ∧ (N.side f x ∩ W4.edgesAt t u).ncard = 1 ∧
          N.HasPictureVia f A₀ P ∧ P.edgeData = D q) ∧
      ∀ (N : CompatibleMember L M₀), N.datum.InPStar g M₀ → ∀ f : M₀.Iso N.limit,
        CompatibleVia L N.labelling f → ∀ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P →
          P.edgeData = D 0 ∨ P.edgeData = D 1 := by
    have hend : ∀ N : CompatibleMember L M₀, ∃ x : V(N.tree), N.tree.Inc N.edge.val x.val := by
      intro N
      obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet N.edge.prop
      exact ⟨⟨a, hab.left_mem⟩, hab.inc_left⟩
    rcases R1.exists_edges h huv hM hg hH' hw A₀ hA₀ hrA with
      ⟨hnd, e₁, e₂, e₃, he, hφ⟩ | ⟨hnd, e₂, e₃, hφ, hk⟩
    · refine ⟨![{(M₀.edgeIndex e₃.val, ℓ e₃.val)},
        {(M₀.edgeIndex e₁.val, ℓ e₁.val), (M₀.edgeIndex e₂.val, ℓ e₂.val)}], fun h' ↦ ?_,
        fun q ↦ ?_, fun N hN f hf P hP ↦ ?_⟩
      · have := congrArg Multiset.card h'
        simp at this
      · fin_cases q
        · exact R1.Nd3.members_exist h huv hM hg hH hw A₀ hA₀ hrA hnd L ℓ (hℓ A₀) e₁ e₂ e₃ he hφ
            1 _ (.inl ⟨rfl, rfl⟩)
        · exact R1.Nd3.members_exist h huv hM hg hH hw A₀ hA₀ hrA hnd L ℓ (hℓ A₀) e₁ e₂ e₃ he hφ
            1 _ (.inr ⟨rfl, rfl⟩)
      · obtain ⟨x, hx⟩ := hend N
        rcases R1.Nd3.picture_cases h huv hM hg hw A₀ hA₀ hrA hnd ℓ (hℓ A₀) e₁ e₂ e₃ he hφ N hN
            f hf x hx hP with ⟨-, hD⟩ | ⟨-, hD⟩
        exacts [.inl hD, .inr hD]
    · refine ⟨![{(M₀.edgeIndex e₂.val + 1, ℓ e₂.val)}, {(M₀.edgeIndex e₂.val, ℓ e₂.val)}],
        by simp, fun q ↦ ?_, fun N hN f hf P hP ↦ ?_⟩
      · fin_cases q
        · exact R1.Nd2.members_exist h huv hM hg hH hw A₀ hA₀ hrA hnd L ℓ (hℓ A₀) e₂ e₃ hφ hk
            1 _ (.inl ⟨rfl, rfl⟩)
        · exact R1.Nd2.members_exist h huv hM hg hH hw A₀ hA₀ hrA hnd L ℓ (hℓ A₀) e₂ e₃ hφ hk
            1 _ (.inr ⟨rfl, rfl⟩)
      · obtain ⟨x, hx⟩ := hend N
        rcases R1.Nd2.picture_cases h huv hM hg hw A₀ hA₀ hrA hnd ℓ (hℓ A₀) e₂ e₃ hφ hk N hN
            f hf x hx hP with ⟨-, hD⟩ | ⟨-, hD⟩
        exacts [.inl hD, .inr hD]
  choose Nm fm x P hN hf hx hn hP hDq using hex
  have hQex := fun q ↦ exists_hasPictureVia_of_r_le_two h huv hM hg B₀ hB₀ (by omega) hndB
    (hnd3 B₀) (Nm q) (hN q) (fm q)
  choose Q hQ using hQex
  have hPne : (P 0).edgeData ≠ (P 1).edgeData := by
    rw [hDq 0, hDq 1]
    exact hD01
  have hQne := R1.edgeData_ne h huv hM hg hH' hw hA₀ hB₀ hAB hrA hrB ℓ hℓ (Nm 0) (Nm 1) (hN 0)
    (hN 1) (fm 0) (fm 1) (hf 0) (hf 1) (hP 0) (hP 1) (hQ 0) (hQ 1) hPne
  -- Every picture edge at a vertex with `r₀ = 1` continues an edge there of its size.
  have hfac : ∀ C₀ : V(M₀.graph), M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u →
      M₀.toDTMorphism.r C₀ = 1 → ∀ (N : CompatibleMember L M₀), N.datum.InPStar g M₀ →
      ∀ (f : M₀.Iso N.limit), CompatibleVia L N.labelling f → ∀ (x : V(N.tree)),
      N.tree.Inc N.edge.val x.val → ∀ (P : LocalPicture M₀ C₀ m), N.HasPictureVia f C₀ P →
      ∀ i, ∃ y ∈ M₀.graph.ndEdges C₀.val, (∃ j : Fin d, Quotient.mk _ j = y.val.2 ∧
        ∃ h₀ : E(combinatorialType M.graph),
          (⟨ofContractEdge y.val.1, Quotient.mk _ j⟩ : Σ s : E(T), Quotient (M.edgeRel s)) ∈
            h₀.val ∧ L.source h₀ = P.edgeLabel i) ∧ M₀.edgeIndex y = P.edgeSize i := by
    intro C₀ hC₀ hrC N hN f hf x hx P hP
    rcases R1.exists_edges h huv hM hg hH' hw C₀ hC₀ hrC with
      ⟨hnd, e₁, e₂, e₃, he, hφ⟩ | ⟨hnd, e₂, e₃, hφ, hk⟩
    · exact (R1.Nd3.factor_one h huv hM hg hw C₀ hC₀ hrC hnd ℓ (hℓ C₀) e₁ e₂ e₃ he hφ N hN f hf
        x hx hP).2
    · exact (R1.Nd2.factor_one h huv hM hg hw C₀ hC₀ hrC hnd ℓ (hℓ C₀) e₂ e₃ hφ hk N hN f hf x
        hx hP).2
  refine exists_starList_of_members hM Nm hN fm hf (fun q q' hb ↦ ?_) (fun N' f' hf' hN' ↦ ?_)
    (R1.sum_signedMult_eq_zero h huv hM hg hH hw A₀ B₀ hA₀ hB₀ hAB hrA hrB Nm hN fm hf P hP Q hQ
      hPne hQne (fun q ↦ ⟨x q, hx q, hn q⟩)
      (fun q ↦ hfac A₀ hA₀ hrA (Nm q) (hN q) (fm q) (hf q) (x q) (hx q) (P q) (hP q))
      (fun q ↦ hfac B₀ hB₀ hrB (Nm q) (hN q) (fm q) (hf q) (x q) (hx q) (Q q) (hQ q)))
  · -- Distinct members are distinct branches: one branch has one picture at `A₀`.
    obtain ⟨-, -, -, hpic'⟩ := hb.side_picture hM h huv hg (hN q) (hN q') (hf q) (hf q') (x q)
      (hx q)
    have hE : D q = D q' := by
      rw [← hDq q, ← hDq q']
      rcases (hpic' A₀ hA₀ (P q) (hP q)).eq_or_eq_reverse (hP q') with h' | h'
      · rw [h']
      · rw [h', LocalPicture.edgeData_reverse]
    fin_cases q <;> fin_cases q'
    · rfl
    · exact absurd hE hD01
    · exact absurd hE.symm hD01
    · rfl
  · -- Every full-dimensional compatible member is one of them (C and U rows).
    have hNP : N'.datum.InPStar g M₀ :=
      InCStar.inPStar ⟨hN', N'.edge, N'.limit, N'.isLimit, ⟨f'.symm⟩⟩
    obtain ⟨x', y', hxy'⟩ := exists_isLink_of_mem_edgeSet N'.edge.prop
    obtain ⟨P', hP'⟩ := exists_hasPictureVia_of_r_le_two h huv hM hg A₀ hA₀ (by omega) hndA
      (hnd3 A₀) N' hNP f'
    obtain ⟨q, hqP⟩ : ∃ q, (P q).edgeData = P'.edgeData := by
      rcases hcovD N' hNP f' hf' P' hP' with h2 | h2
      exacts [⟨0, (hDq 0).trans h2.symm⟩, ⟨1, (hDq 1).trans h2.symm⟩]
    have h1' := R1.ncard_side_eq_one h huv hM hg hH' hw A₀ hA₀ hrA ℓ (hℓ A₀) N' hNP f' hf'
      ⟨x', hxy'.left_mem⟩ hxy'.inc_left hP'
    obtain ⟨z, hz, hside⟩ := exists_side_eq h huv hg hcmM hw (N₁ := Nm q) (f₁ := fm q)
      (x₁ := x q) (hn q).le N' hNP.1.2.2.1 f' ⟨x', hxy'.left_mem⟩ hxy'.inc_left
      (iff_of_true (hn q) h1')
    -- At a vertex with `r₀ = 1`, equal edge data give one position.
    have hinvR1 : ∀ (C₀ : V(M₀.graph)), M₀.toDTMorphism.vertexMap C₀ = contractVertex {t.val} u →
        M₀.toDTMorphism.r C₀ = 1 → ∀ (Q Q' : LocalPicture M₀ C₀ m),
        (Nm q).HasPictureVia (fm q) C₀ Q → N'.HasPictureVia f' C₀ Q' →
        Q.edgeData = Q'.edgeData →
        (∀ ε ε', Q.attach ε = Q.attach ε' ↔ Q'.attach ε = Q'.attach ε') ∧
          ∀ ε, Q.edgesAt (Q.attach ε) = Q'.edgesAt (Q'.attach ε) := by
      intro C₀ hC₀ hrC Q Q' hQ hQ' hQQ
      rcases R1.exists_edges h huv hM hg hH' hw C₀ hC₀ hrC with
        ⟨hnd, e₁, e₂, e₃, he, hφ⟩ | ⟨hnd, e₂, e₃, hφ, hk⟩
      · exact R1.nd3_inv h huv hM hg hw C₀ hC₀ hrC hnd ℓ (hℓ C₀) e₁ e₂ e₃ he hφ (Nm q) N' (hN q)
          hNP (fm q) (hf q) f' hf' (x q) (hx q) z hz hQ hQ' hQQ
      · exact R1.nd2_inv h huv hM hg hw C₀ hC₀ hrC hnd ℓ (hℓ C₀) e₂ e₃ hφ hk (Nm q) N' (hN q)
          hNP (fm q) (hf q) f' hf' (x q) (hx q) z hz hQ hQ' hQQ
    refine ⟨q, members_unique_sameBranchVia h huv hM hg hH' hw (Nm q) N' (hN q) hNP (fm q)
      (hf q) f' hf' (x q) (hx q) z hz hside.symm fun B hB hrB1 ↦ ?_⟩
    by_cases hBA : B = A₀
    · -- At `A₀`, the pictures were matched.
      subst hBA
      exact ⟨P q, P', hP q, hP', hqP, hinvR1 _ hB hrA _ _ (hP q) hP' hqP⟩
    by_cases hBB : B = B₀
    · -- At `B₀`, different pictures would give different pictures at `A₀`.
      subst hBB
      obtain ⟨Q', hQ'⟩ := exists_hasPictureVia_of_r_le_two h huv hM hg B hB (by omega) hndB
        (hnd3 B) N' hNP f'
      have hQQ : (Q q).edgeData = Q'.edgeData := by
        by_contra hne
        exact R1.edgeData_ne h huv hM hg hH' hw hB₀ hA₀ (Ne.symm hAB) hrB hrA ℓ hℓ (Nm q) N'
          (hN q) hNP (fm q) f' (hf q) hf' (hQ q) hQ' (hP q) hP' hne hqP
      exact ⟨Q q, Q', hQ q, hQ', hQQ, hinvR1 _ hB hrB _ _ (hQ q) hQ' hQQ⟩
    · -- Every other vertex above `w₀` has `r₀ = 0`.
      have := r_eq_zero_of_ne_of_ne h huv hM hg hw hA₀ hB₀ hB hAB hBA hBB hrA hrB
      omega

/-- Var26, Prop. 4.8(1) in Case {w2} (DV19, §6.7): `Star(M₀)` has signed multiplicities summing
to `0`. Since `ch w₀ = 2`, one vertex above `w₀` has `r₀ = 2` (Case {w2-r2}: `nd = 3`, since
Case {w2-r2-nd2} does not occur) or two have `r₀ = 1` (Case {w2-r1}). -/
theorem star (L : M.Labelling m m) (huv : T.IsLink t.val u.val v.val) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 2) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hH' : Nat.card E(combinatorialType M₀.graph) = Nat.card E(combinatorialType M.graph) := by
    rw [hH, hHm]
  rcases exists_r_cases h huv hM hg hw with ⟨A₀, hA₀, hr⟩ | ⟨A₀, B₀, hA₀, hB₀, hAB, hrA, hrB⟩
  · have hndA := not_isDanglingVertex_of_r_ne_zero h huv hM hg hA₀ (by omega)
    have h1 := h.ndDegree_mem hM hg hH' A₀
    have h2 := two_le_ndDegree_of_not_isDanglingVertex M₀.connected_graph A₀.prop hndA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases (show M₀.graph.ndDegree A₀.val = 2 ∨ M₀.graph.ndDegree A₀.val = 3 by omega) with
      hnd | hnd
    · exact (R2.nd2_false L huv hM h hg hH hw A₀ hA₀ hr hnd).elim
    · exact R2.nd3_star L huv hM h hg hH hw A₀ hA₀ hr hnd
  · exact R1.star L huv hM h hg hH hw hA₀ hB₀ hAB hrA hrB

end W2

/-- Var26, Prop. 4.8(1) (L1058): at a limit `M₀` of `M ∈ 𝔽𝔻_g` with `H(M₀) ≅ H(M)`, the
full-dimensional morphisms specialising to `M₀`, each branch once (`IsStarList`), have signed
multiplicities summing to `0`. By the valency of `w₀` (2, 3 or 4,
`DV19.GluingDatum.IsLimit.degree_mem`) this is `W2.star`, `W3.star` or `W4.star`. -/
theorem star_trivalent (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (f : ∀ q, M₀.Iso (N q).limit),
      IsStarList g L M₀ N f ∧ ∑ q, (N q).labelling.signedMult = 0 := by
  obtain ⟨u, v, huv⟩ : ∃ u v : V(T), T.IsLink t.val u.val v.val := by
    obtain ⟨a, b, hab⟩ := T.exists_isLink_of_mem_edgeSet t.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hval := h.degree_mem huv hM hg (hH.trans hHm.symm)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hval
  rcases hval with h2 | h3 | h4
  · exact W2.star L huv hM h hg hH h2
  · exact W3.star L huv hM h hg hH h3
  · exact W4.star L huv hM h hg hH h4

end GluingDatum

end DV19
