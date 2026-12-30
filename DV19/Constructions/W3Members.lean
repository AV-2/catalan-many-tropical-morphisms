/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.RegrowFD
public import DV19.Constructions.RegrowLocal
public import DV19.Gluing.Relabel

/-!
# The members of Case {w3}

DV19, §6.7, Case {w3}, part E: the members of `P*(M₀)` listed in the leaves, built by regrowing
`M₀` at `w₀` (Constructions/RegrowDatum, RegrowFD). Design

A member with side `S = {α}` is given by its split of the classes of `∼w₀`:
- away from the `r₀ = 1` class `A₀` the split is canonical, with `∼u = ∼t₁ = ∼α` and `∼v = ∼w₀`;
- at `A₀` it is given by labels `gU`, `gV`, `gT` (`splitSetoid`).

`W3.SlotConditions` are the local conditions at `A₀`, and `W3.slotRegrowSetoids` turns them into
`RegrowSetoids`. RH at `u` holds since `val u = 2`; RH at `v` is local at `A₀` and is `M₀`'s RH
at `w₀` elsewhere.

## Main definitions and results

* `DV19.GluingDatum.splitSetoid`: a relation given by labels inside a set and by a setoid
  outside it.
* `DV19.GluingDatum.W3.SlotConditions`, `DV19.GluingDatum.W3.slotRegrowSetoids`.
* `DV19.GluingDatum.W3.genus_slot`: the genus is kept iff `#∼t₁ + 1 = #∼u + #∼v` on `A₀`.
* `DV19.GluingDatum.W3.isChangeMinimal_slot`: change-minimal if a vertex above `u` has `r ≥ 1`.
* `DV19.GluingDatum.W3.SlotDanglingT`, `.SlotLiveT`: local reasons for a new edge inside `A₀` to
  be dangling, or non-dangling and in one edge of `H` with an old edge.
* `DV19.GluingDatum.W3.exists_slot_member`: a slot satisfying the local conditions gives a member of
  `P*(M₀)`, compatible with `L`, with side `{α}` (dangling-no-glue via
  `danglingNoGlue_regrowDatum_of_two_le`, no-return from Cor. 56, `|E(H)|` from
  `forall_exists_not_mem_edgesAbove_regrow`).
* `DV19.GluingDatum.W3.exists_third_edge`, `.finsum_inc_ne_eq`: the three edges at `w₀`.
* `DV19.GluingDatum.W3.T3.exists_member`: the two members of Case {w3-r1-nd3-t3}.
* `DV19.GluingDatum.W3.Nd2.exists_member`: the two members of Case {w3-r1-nd2}.
* `DV19.GluingDatum.W3.T2.slot_IIa` (and the other positions): the members of Case
  {w3-r1-nd3-t2}, built in a copy `M₁ ≅ M₀` with the local structure of the case.
-/

@[expose] public section

open Graph

namespace DV19

/-- For a finite set `A` and `B, C ⊆ A` with `|C| = |A \ B|`, a permutation of `Fin d` that maps
`A` to itself, fixes the points outside `A`, and maps `C` onto `A \ B`. -/
theorem exists_perm_mapsTo_sdiff {d : ℕ} {A B C : Set (Fin d)} (hB : B ⊆ A) (hC : C ⊆ A)
    (hcard : C.ncard + B.ncard = A.ncard) :
    ∃ σ : Equiv.Perm (Fin d), (∀ i ∈ A, σ i ∈ A) ∧ (∀ i ∉ A, σ i = i) ∧
      ∀ k, σ.symm k ∈ C ↔ k ∈ A \ B := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, fun i ↦ i.elim0, fun i ↦ i.elim0, fun k ↦ k.elim0⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 := Set.ncard_sdiff_add_ncard_of_subset hB
  have h2 := Set.ncard_sdiff_add_ncard_of_subset hC
  obtain ⟨f, hf⟩ := (Set.toFinite C).exists_bijOn_of_encard_eq (t := A \ B) (by
    rw [← (Set.toFinite C).cast_ncard_eq, ← (Set.toFinite (A \ B)).cast_ncard_eq]
    exact_mod_cast (by omega : C.ncard = (A \ B).ncard))
  obtain ⟨g, hg⟩ := (Set.toFinite (A \ C)).exists_bijOn_of_encard_eq (t := B) (by
    rw [← (Set.toFinite (A \ C)).cast_ncard_eq, ← (Set.toFinite B).cast_ncard_eq]
    exact_mod_cast (by omega : (A \ C).ncard = B.ncard))
  set s : Fin d → Fin d := fun i ↦ if i ∈ C then f i else if i ∈ A then g i else i with hs
  have hsC : ∀ i ∈ C, s i = f i := fun i hi ↦ by simp [hs, hi]
  have hsA : ∀ i ∈ A, i ∉ C → s i = g i := fun i hi hiC ↦ by simp [hs, hi, hiC]
  have hsO : ∀ i ∉ A, s i = i := fun i hi ↦ by
    have : i ∉ C := fun h' ↦ hi (hC h')
    simp [hs, hi, this]
  have hinj : Function.Injective s := by
    intro i k hik
    by_cases hiC : i ∈ C <;> by_cases hkC : k ∈ C
    · rw [hsC i hiC, hsC k hkC] at hik
      exact hf.injOn hiC hkC hik
    · by_cases hkA : k ∈ A
      · rw [hsC i hiC, hsA k hkA hkC] at hik
        exact absurd (hik ▸ hg.mapsTo ⟨hkA, hkC⟩ : f i ∈ B) (hf.mapsTo hiC).2
      · rw [hsC i hiC, hsO k hkA] at hik
        exact absurd (hik ▸ (hf.mapsTo hiC).1) hkA
    · by_cases hiA : i ∈ A
      · rw [hsA i hiA hiC, hsC k hkC] at hik
        exact absurd (hik.symm ▸ hg.mapsTo ⟨hiA, hiC⟩ : f k ∈ B) (hf.mapsTo hkC).2
      · rw [hsO i hiA, hsC k hkC] at hik
        exact absurd (hik ▸ (hf.mapsTo hkC).1) hiA
    · by_cases hiA : i ∈ A <;> by_cases hkA : k ∈ A
      · rw [hsA i hiA hiC, hsA k hkA hkC] at hik
        exact hg.injOn ⟨hiA, hiC⟩ ⟨hkA, hkC⟩ hik
      · rw [hsA i hiA hiC, hsO k hkA] at hik
        exact absurd (hik ▸ hB (hg.mapsTo ⟨hiA, hiC⟩)) hkA
      · rw [hsO i hiA, hsA k hkA hkC] at hik
        exact absurd (hik.symm ▸ hB (hg.mapsTo ⟨hkA, hkC⟩)) hiA
      · rwa [hsO i hiA, hsO k hkA] at hik
  set σ := Equiv.ofBijective s ⟨hinj, Finite.surjective_of_injective hinj⟩ with hσ
  have hσs : ∀ i, σ i = s i := fun _ ↦ rfl
  refine ⟨σ, fun i hi ↦ ?_, fun i hi ↦ by rw [hσs, hsO i hi], fun k ↦ ?_⟩
  · rw [hσs]
    by_cases hiC : i ∈ C
    · rw [hsC i hiC]
      exact (hf.mapsTo hiC).1
    · rw [hsA i hi hiC]
      exact hB (hg.mapsTo ⟨hi, hiC⟩)
  · constructor
    · intro h'
      have : σ (σ.symm k) = k := σ.apply_symm_apply k
      rw [hσs, hsC _ h'] at this
      exact this ▸ hf.mapsTo h'
    · intro hk
      obtain ⟨x, hx, hxk⟩ := hf.surjOn hk
      have : σ x = k := by rw [hσs, hsC x hx, hxk]
      rw [← this, Equiv.symm_apply_apply]
      exact hx

namespace GluingDatum

section Split

variable {d : ℕ} {X : Type*}

open scoped Classical in
/-- A labelling of the sheets: by `g` inside `A`, by the class under `r` outside. -/
noncomputable def splitLabel (r : Setoid (Fin d)) (A : Set (Fin d)) (g : Fin d → X) (i : Fin d) :
    X ⊕ Quotient r :=
  if i ∈ A then .inl (g i) else .inr (Quotient.mk r i)

/-- The relation `g` inside `A` and `r` outside: the kernel of `splitLabel`. -/
noncomputable def splitSetoid (r : Setoid (Fin d)) (A : Set (Fin d)) (g : Fin d → X) :
    Setoid (Fin d) :=
  Setoid.ker (splitLabel r A g)

theorem splitSetoid_iff {r : Setoid (Fin d)} {A : Set (Fin d)} {g : Fin d → X} {i j : Fin d} :
    splitSetoid r A g i j ↔ (i ∈ A ∧ j ∈ A ∧ g i = g j) ∨ (i ∉ A ∧ j ∉ A ∧ r i j) := by
  classical
  unfold splitSetoid splitLabel
  rw [Setoid.ker_def]
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi, hj, Quotient.eq]

end Split

namespace W3

section Slot

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} (M₀ : GluingDatum T₀ d) {w : α}
  (hw : w ∈ V(T₀)) (aE : E(T₀)) (i₀ : Fin d) {XU XV XT : Type*} (gU : Fin d → XU)
  (gV : Fin d → XV) (gT : Fin d → XT)

/-- The class `A₀ = [w, i₀]` of `∼_w`. -/
def wClass : Set (Fin d) := {j | M₀.vertexRel ⟨w, hw⟩ i₀ j}

/-- DV19, §6.7, Case {w3}: the local data of a member at the class `A₀` above `w₀`, with side
`S = {α}`: labels `gU`, `gV`, `gT` of the classes of `∼u`, `∼v`, `∼t₁` inside `A₀`, and the
conditions that make the split of `A₀` part of a gluing datum (away from `A₀` the split is the
canonical one, `∼u = ∼t₁ = ∼α`, `∼v = ∼w₀`). -/
structure SlotConditions : Prop where
  tu : ∀ i ∈ wClass M₀ hw i₀, ∀ j ∈ wClass M₀ hw i₀, gT i = gT j → gU i = gU j
  tv : ∀ i ∈ wClass M₀ hw i₀, ∀ j ∈ wClass M₀ hw i₀, gT i = gT j → gV i = gV j
  conn : ∀ i ∈ wClass M₀ hw i₀, ∀ j ∈ wClass M₀ hw i₀, Relation.EqvGen
    (fun a b ↦ a ∈ wClass M₀ hw i₀ ∧ b ∈ wClass M₀ hw i₀ ∧ (gU a = gU b ∨ gV a = gV b)) i j
  au : ∀ i ∈ wClass M₀ hw i₀, ∀ j ∈ wClass M₀ hw i₀, M₀.edgeRel aE i j → gU i = gU j
  bv : ∀ e : E(T₀), T₀.Inc e.val w → e ≠ aE → ∀ i ∈ wClass M₀ hw i₀, ∀ j ∈ wClass M₀ hw i₀,
    M₀.edgeRel e i j → gV i = gV j
  rhv : ∀ i ∈ wClass M₀ hw i₀,
    (((gT '' {j | j ∈ wClass M₀ hw i₀ ∧ gV i = gV j}).ncard +
      ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e ≠ aE),
        (Quotient.mk (M₀.edgeRel e) '' {j | j ∈ wClass M₀ hw i₀ ∧ gV i = gV j}).ncard : ℕ) :
      ℤ) - 2 ≥
      ({j | j ∈ wClass M₀ hw i₀ ∧ gV i = gV j}.ncard : ℤ) * ((T₀.degree w : ℤ) - 2)

variable {M₀ hw aE i₀ gU gV gT}

theorem mem_wClass_iff_of_rel {i j : Fin d} (h : M₀.vertexRel ⟨w, hw⟩ i j) :
    i ∈ wClass M₀ hw i₀ ↔ j ∈ wClass M₀ hw i₀ :=
  ⟨fun hi ↦ (M₀.vertexRel _).iseqv.trans hi h,
    fun hj ↦ (M₀.vertexRel _).iseqv.trans hj ((M₀.vertexRel _).iseqv.symm h)⟩

theorem rel_of_mem_wClass {i j : Fin d} (hi : i ∈ wClass M₀ hw i₀) (hj : j ∈ wClass M₀ hw i₀) :
    M₀.vertexRel ⟨w, hw⟩ i j :=
  (M₀.vertexRel _).iseqv.trans ((M₀.vertexRel _).iseqv.symm hi) hj

/-- A sum over the edges at `w`, with one of them taken out. -/
theorem finsum_inc_eq_add [Finite E(T₀)] {X : Type*} [AddCommMonoid X] (haE : T₀.Inc aE.val w)
    (F : E(T₀) → X) :
    ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w), F e =
      F aE + ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e ≠ aE), F e := by
  classical
  have hset : {e : E(T₀) | T₀.Inc e.val w} = insert aE {e | T₀.Inc e.val w ∧ e ≠ aE} := by
    ext e
    by_cases h : e = aE
    · subst h; simp [haE]
    · simp [h]
  change ∑ᶠ e ∈ {e : E(T₀) | T₀.Inc e.val w}, F e = _
  rw [hset, finsum_mem_insert _ (fun (h : aE ∈ {e : E(T₀) | T₀.Inc e.val w ∧ e ≠ aE}) ↦ h.2 rfl)
    (Set.toFinite _)]
  rfl

variable (gU gV gT) in
/-- DV19, §6.7, Case {w3}: the gluing relations of a member with side `{α}` whose split of the
class `A₀` is given by the labels `gU`, `gV`, `gT`, canonical elsewhere. -/
noncomputable def slotRegrowSetoids [T₀.Loopless] [Finite E(T₀)] (haE : T₀.Inc aE.val w)
    (hc : SlotConditions M₀ hw aE i₀ gU gV gT) : RegrowSetoids M₀ w {aE.val} hw where
  ru := splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gU
  rv := splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) gV
  rt := splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gT
  rt_le_u := by
    intro i j h
    rw [splitSetoid_iff] at h ⊢
    rcases h with ⟨hi, hj, h⟩ | ⟨hi, hj, h⟩
    · exact .inl ⟨hi, hj, hc.tu i hi j hj h⟩
    · exact .inr ⟨hi, hj, h⟩
  rt_le_v := by
    intro i j h
    rw [splitSetoid_iff] at h ⊢
    rcases h with ⟨hi, hj, h⟩ | ⟨hi, hj, h⟩
    · exact .inl ⟨hi, hj, hc.tv i hi j hj h⟩
    · exact .inr ⟨hi, hj, M₀.refinement ⟨w, hw⟩ aE haE h⟩
  sup_eq := by
    refine le_antisymm (sup_le (fun i j h ↦ ?_) (fun i j h ↦ ?_)) (fun i j h ↦ ?_)
    · rw [splitSetoid_iff] at h
      rcases h with ⟨hi, hj, -⟩ | ⟨-, -, h⟩
      · exact rel_of_mem_wClass hi hj
      · exact M₀.refinement ⟨w, hw⟩ aE haE h
    · rw [splitSetoid_iff] at h
      rcases h with ⟨hi, hj, -⟩ | ⟨-, -, h⟩
      · exact rel_of_mem_wClass hi hj
      · exact h
    · by_cases hi : i ∈ wClass M₀ hw i₀
      · have hj := (mem_wClass_iff_of_rel h).mp hi
        have key := hc.conn i hi j hj
        clear h hi hj
        induction key with
        | rel a b hab =>
          obtain ⟨ha, hb, hU | hV⟩ := hab
          · exact (le_sup_left : splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gU ≤ _)
              (splitSetoid_iff.mpr (.inl ⟨ha, hb, hU⟩))
          · exact (le_sup_right : splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) gV ≤ _)
              (splitSetoid_iff.mpr (.inl ⟨ha, hb, hV⟩))
        | refl a => exact Setoid.refl' _ a
        | symm a b _ ih => exact Setoid.symm' _ ih
        | trans a b c _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂
      · have hj : j ∉ wClass M₀ hw i₀ := fun hj ↦ hi ((mem_wClass_iff_of_rel h).mpr hj)
        exact (le_sup_right : splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) gV ≤ _)
          (splitSetoid_iff.mpr (.inr ⟨hi, hj, h⟩))
  le_u := by
    intro e he heS i j h
    have heα : e = aE := Subtype.ext heS
    subst heα
    rw [splitSetoid_iff]
    by_cases hi : i ∈ wClass M₀ hw i₀
    · exact .inl ⟨hi, (mem_wClass_iff_of_rel (M₀.refinement ⟨w, hw⟩ e haE h)).mp hi,
        hc.au i hi j ((mem_wClass_iff_of_rel (M₀.refinement ⟨w, hw⟩ e haE h)).mp hi) h⟩
    · exact .inr ⟨hi, fun hj ↦ hi ((mem_wClass_iff_of_rel (M₀.refinement ⟨w, hw⟩ e haE h)).mpr hj),
        h⟩
  le_v := by
    intro e he heS i j h
    have hne : e ≠ aE := fun h' ↦ heS (congrArg Subtype.val h')
    have hw' := M₀.refinement ⟨w, hw⟩ e he h
    rw [splitSetoid_iff]
    by_cases hi : i ∈ wClass M₀ hw i₀
    · exact .inl ⟨hi, (mem_wClass_iff_of_rel hw').mp hi,
        hc.bv e he hne i hi j ((mem_wClass_iff_of_rel hw').mp hi) h⟩
    · exact .inr ⟨hi, fun hj ↦ hi ((mem_wClass_iff_of_rel hw').mpr hj), hw'⟩
  rh_u i := by
    classical
    rw [finsum_inc_regrow_some_self hw, degree_regrow_some_self hw]
    have hS : ({aE.val} ∩ T₀.incidenceSet w).ncard = 1 := by
      rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr haE), Set.ncard_singleton]
    rw [hS]
    have hpos : ∀ (r : Setoid (Fin d)) (C : Set (Fin d)), i ∈ C →
        1 ≤ (Quotient.mk r '' C).ncard := fun r C hi ↦
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, i, hi, rfl⟩
    have hi : i ∈ {j | splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gU i j} :=
      Setoid.refl' (splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gU) i
    have h1 := hpos (regrowEdgeRel M₀ w {aE.val}
      (splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gT) (regrowNewEdge _ hw)) _ hi
    have h2 : 1 ≤ ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e.val ∈ ({aE.val} : Set β)),
        (Quotient.mk (regrowEdgeRel M₀ w {aE.val}
          (splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gT)
          ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩) ''
          {j | splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gU i j}).ncard := by
      rw [finsum_eq_single _ aE fun e he ↦ by
        have : ¬ (T₀.Inc e.val w ∧ e.val ∈ ({aE.val} : Set β)) := fun h' ↦ he (Subtype.ext h'.2)
        rw [finsum_eq_if]
        exact ite_eq_right this]
      rw [finsum_eq_if, ite_eq_left ⟨haE, rfl⟩]
      exact hpos _ _ hi
    have h0 : (((1 + 1 : ℕ) : ℤ) - 2) = 0 := by norm_num
    rw [Nat.cast_add, h0, mul_zero]
    omega
  rh_v i := by
    classical
    rw [finsum_inc_regrow_none hw, degree_regrow_none hw]
    have hdeg : ((T₀.incidenceSet w \ {aE.val}).ncard + 1 : ℕ) = T₀.degree w := by
      rw [degree_eq_incidenceCount, incidenceCount_def, Set.ncard_sdiff_singleton_of_mem haE]
      have : 0 < (T₀.incidenceSet w).ncard :=
        (Set.ncard_pos (T₀.finite_incidenceSet w)).mpr ⟨_, haE⟩
      omega
    have hsum : ∀ C : Set (Fin d), ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧
        e.val ∉ ({aE.val} : Set β)), (Quotient.mk (regrowEdgeRel M₀ w {aE.val}
          (splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gT)
          ⟨some e.val, (some_mem_edgeSet_regrow hw).mpr e.prop⟩) '' C).ncard =
        ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e ≠ aE), (Quotient.mk (M₀.edgeRel e) '' C).ncard := by
      intro C
      refine finsum_congr fun e ↦ ?_
      rw [regrowEdgeRel_some _ e.prop]
      refine finsum_congr_Prop (propext (and_congr_right fun _ ↦ ?_)) fun _ ↦ rfl
      exact ⟨fun h h' ↦ h (congrArg Subtype.val h'), fun h h' ↦ h (Subtype.ext h')⟩
    rw [hsum, hdeg]
    change ((((Quotient.mk (splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gT)) ''
      {j | splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) gV i j}).ncard + _ : ℕ) : ℤ) -
      2 ≥ _
    by_cases hi : i ∈ wClass M₀ hw i₀
    · have hC : {j | splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) gV i j} =
          {j | j ∈ wClass M₀ hw i₀ ∧ gV i = gV j} := by
        ext j
        simp only [Set.mem_ofPred_eq, splitSetoid_iff]
        exact ⟨fun h ↦ h.elim (fun h ↦ ⟨h.2.1, h.2.2⟩) (fun h ↦ absurd hi h.1),
          fun h ↦ .inl ⟨hi, h.1, h.2⟩⟩
      have hT : (Quotient.mk (splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gT) ''
          {j | j ∈ wClass M₀ hw i₀ ∧ gV i = gV j}).ncard =
          (gT '' {j | j ∈ wClass M₀ hw i₀ ∧ gV i = gV j}).ncard := by
        refine ncard_image_eq_of_iff fun a ha b hb ↦ ?_
        rw [Quotient.eq, splitSetoid_iff]
        exact ⟨fun h ↦ h.elim (fun h ↦ h.2.2) (fun h ↦ absurd ha.1 h.1),
          fun h ↦ .inl ⟨ha.1, hb.1, h⟩⟩
      rw [hC, hT]
      exact hc.rhv i hi
    · have hC : {j | splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) gV i j} =
          {j | M₀.vertexRel ⟨w, hw⟩ i j} := by
        ext j
        simp only [Set.mem_ofPred_eq, splitSetoid_iff]
        exact ⟨fun h ↦ h.elim (fun h ↦ absurd h.1 hi) (fun h ↦ h.2.2),
          fun h ↦ .inr ⟨hi, fun hj ↦ hi ((mem_wClass_iff_of_rel h).mpr hj), h⟩⟩
      have hT : (Quotient.mk (splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gT) ''
          {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard =
          (Quotient.mk (M₀.edgeRel aE) '' {j | M₀.vertexRel ⟨w, hw⟩ i j}).ncard := by
        refine ncard_image_eq_of_iff fun a ha b hb ↦ ?_
        have ha' : a ∉ wClass M₀ hw i₀ := fun h ↦ hi ((mem_wClass_iff_of_rel ha).mpr h)
        have hb' : b ∉ wClass M₀ hw i₀ := fun h ↦ hi ((mem_wClass_iff_of_rel hb).mpr h)
        rw [Quotient.eq, Quotient.eq, splitSetoid_iff]
        exact ⟨fun h ↦ h.elim (fun h ↦ absurd h.1 ha') (fun h ↦ h.2.2),
          fun h ↦ .inr ⟨ha', hb', h⟩⟩
      rw [hC, hT]
      have h := M₀.rh ⟨w, hw⟩ i
      rw [finsum_inc_eq_add haE] at h
      exact h

end Slot

end W3

section SplitCount

variable {d : ℕ} {X : Type*}

/-- The classes of `splitSetoid r A g`: the labels on `A` and the classes of `r` outside. -/
theorem card_quotient_splitSetoid (r : Setoid (Fin d)) (A : Set (Fin d)) (g : Fin d → X) :
    Nat.card (Quotient (splitSetoid r A g)) = (g '' A).ncard + (Quotient.mk r '' Aᶜ).ncard := by
  classical
  change Nat.card (Quotient (Setoid.ker (splitLabel r A g))) = _
  rw [Nat.card_congr (Setoid.quotientKerEquivRange _), Nat.card_coe_set_eq]
  have hr : Set.range (splitLabel r A g) =
      (Sum.inl '' (g '' A)) ∪ (Sum.inr '' (Quotient.mk r '' Aᶜ)) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i ∈ A
      · exact .inl ⟨g i, ⟨i, hi, rfl⟩, by simp [splitLabel, hi]⟩
      · exact .inr ⟨Quotient.mk r i, ⟨i, hi, rfl⟩, by simp [splitLabel, hi]⟩
    · rintro (⟨x, ⟨i, hi, rfl⟩, rfl⟩ | ⟨q, ⟨i, hi, rfl⟩, rfl⟩)
      · exact ⟨i, by simp [splitLabel, hi]⟩
      · exact ⟨i, by simp [splitLabel, show i ∉ A from hi]⟩
  have hdisj : Disjoint (Sum.inl '' (g '' A) : Set (X ⊕ Quotient r))
      (Sum.inr '' (Quotient.mk r '' Aᶜ)) := by
    rw [Set.disjoint_left]
    rintro z ⟨x, -, rfl⟩ ⟨q, -, h⟩
    cases h
  rw [hr, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

end SplitCount

namespace W3

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} {w : α}
  {hw : w ∈ V(T₀)} {aE : E(T₀)} {i₀ : Fin d} {XU XV XT : Type*} {gU : Fin d → XU}
  {gV : Fin d → XV} {gT : Fin d → XT}

/-- The genus of a member of Case {w3}: it keeps the genus exactly when, on `A₀`,
`#∼t₁ + 1 = #∼u + #∼v` (the classes above `t₁` form a tree joining those above `u` and `v`). -/
theorem genus_slot [T₀.Loopless] [Finite E(T₀)] (haE : T₀.Inc aE.val w)
    (hc : SlotConditions M₀ hw aE i₀ gU gV gT)
    (hcount : (gT '' wClass M₀ hw i₀).ncard + 1 =
      (gU '' wClass M₀ hw i₀).ncard + (gV '' wClass M₀ hw i₀).ncard) :
    (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph.genus = M₀.graph.genus := by
  refine genus_regrowDatum _ ?_
  change Nat.card (Quotient (splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gT)) +
    Nat.card (Quotient (M₀.vertexRel ⟨w, hw⟩)) =
    Nat.card (Quotient (splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gU)) +
    Nat.card (Quotient (splitSetoid (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀) gV))
  rw [card_quotient_splitSetoid, card_quotient_splitSetoid, card_quotient_splitSetoid,
    card_quotient_eq_add (M₀.vertexRel ⟨w, hw⟩) (wClass M₀ hw i₀)
      fun i j h ↦ mem_wClass_iff_of_rel h]
  have h1 : (Quotient.mk (M₀.vertexRel ⟨w, hw⟩) '' wClass M₀ hw i₀).ncard = 1 := by
    rw [Set.ncard_eq_one]
    refine ⟨Quotient.mk _ i₀, Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨i₀, Setoid.refl' _ i₀, rfl⟩, ?_⟩⟩
    rintro _ ⟨j, hj, rfl⟩
    exact (Quotient.sound hj).symm
  rw [h1]
  omega

/-- DV19, §6.7, Case {w3}: a member is change-minimal when one vertex above `u` has `r ≥ 1`. By
Prop. 64, `ch u + ch v = ch w₀ = 1`; `ch u ≥ 1`, so `ch u = 1` and `ch v = 0`, which is
`ch + val = 3` at `u` (`val 2`) and `v` (`val 3`). -/
theorem isChangeMinimal_slot [T₀.Loopless] [Finite E(T₀)] (haE : T₀.Inc aE.val w)
    (hc : SlotConditions M₀ hw aE i₀ gU gV gT) (hw3 : T₀.degree w = 3)
    (hcm₀ : ∀ y : V(T₀), y.val ≠ w → M₀.toDTMorphism.IsChangeMinimalAt y)
    (hch₀ : M₀.toDTMorphism.change ⟨w, hw⟩ = 1)
    (hgen : (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph.genus = M₀.graph.genus)
    (hr1 : ∃ i ∈ wClass M₀ hw i₀,
      3 ≤ (gT '' {j | j ∈ wClass M₀ hw i₀ ∧ gU i = gU j}).ncard +
        (Quotient.mk (M₀.edgeRel aE) '' {j | j ∈ wClass M₀ hw i₀ ∧ gU i = gU j}).ncard) :
    (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).toDTMorphism.IsChangeMinimal := by
  classical
  set R := slotRegrowSetoids gU gV gT haE hc
  set D := regrowDatum R
  have : ((T₀.regrow w {aE.val}).contract {(regrowNewEdge {aE.val} hw).val}).Loopless :=
    (M₀.regrowLimit {aE.val} hw).isTree.loopless
  have hu : some w ∈ V(T₀.regrow w {aE.val}) := some_mem_vertexSet_regrow.mpr hw
  have hv : none ∈ V(T₀.regrow w {aE.val}) := by rw [vertexSet_regrow]; exact Set.mem_insert _ _
  have hlink : (T₀.regrow w {aE.val}).IsLink (regrowNewEdge {aE.val} hw).val
      (⟨some w, hu⟩ : V(T₀.regrow w {aE.val})).val (⟨none, hv⟩ : V(T₀.regrow w {aE.val})).val :=
    regrow_isLink_none_some_none hw
  have h₁ := isLimit_regrowLimit R
  have hg₁ : (M₀.regrowLimit {aE.val} hw).graph.genus = D.graph.genus := by
    rw [hgen, (regrowLimitIso (M₀ := M₀) (S := {aE.val}) hw).toGraphIso.genus_eq]
  have hsum := h₁.change_eq_add hlink hg₁
  rw [← (regrowLimitIso (M₀ := M₀) (S := {aE.val}) hw).change_vertexEquiv] at hsum
  have hw₀ : (regrowLimitIso (M₀ := M₀) (S := {aE.val}) hw).tree.vertexEquiv
      (contractVertex {(regrowNewEdge {aE.val} hw).val} ⟨some w, hu⟩) = ⟨w, hw⟩ := rfl
  rw [hw₀, hch₀] at hsum
  have hsum' : (1 : ℤ) = D.toDTMorphism.change ⟨some w, hu⟩ + D.toDTMorphism.change ⟨none, hv⟩ :=
    hsum
  -- a vertex above `u` with `r ≥ 1`
  obtain ⟨i, hi, h3⟩ := hr1
  have hr : 1 ≤ D.toDTMorphism.r ⟨⟨⟨some w, hu⟩, Quotient.mk _ i⟩, D.mem_vertexSet_graph _⟩ := by
    rw [toDTMorphism_r_mk]
    set C := {j | j ∈ wClass M₀ hw i₀ ∧ gU i = gU j}
    have hC : {j | D.vertexRel ⟨some w, hu⟩ i j} = C := by
      ext j
      change regrowVertexRel M₀ w {aE.val} R.ru R.rv ⟨some w, hu⟩ i j ↔ _
      rw [regrowVertexRel_self]
      change splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gU i j ↔ _
      rw [splitSetoid_iff]
      exact ⟨fun h ↦ h.elim (fun h ↦ ⟨h.2.1, h.2.2⟩) (fun h ↦ absurd hi h.1),
        fun h ↦ .inl ⟨hi, h.1, h.2⟩⟩
    rw [hC, finsum_inc_regrow_some_self hw, degree_regrow_some_self hw,
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr haE), Set.ncard_singleton,
      finsum_eq_single _ aE fun e he ↦ by
        have : ¬ (T₀.Inc e.val w ∧ e.val ∈ ({aE.val} : Set β)) := fun h' ↦ he (Subtype.ext h'.2)
        rw [finsum_eq_if]
        exact ite_eq_right this,
      finsum_eq_if, ite_eq_left ⟨haE, rfl⟩]
    have hT : (Quotient.mk (D.edgeRel (regrowNewEdge {aE.val} hw)) '' C).ncard =
        (gT '' C).ncard := by
      refine ncard_image_eq_of_iff fun a ha b hb ↦ ?_
      rw [Quotient.eq]
      change splitSetoid (M₀.edgeRel aE) (wClass M₀ hw i₀) gT a b ↔ _
      rw [splitSetoid_iff]
      exact ⟨fun h ↦ h.elim (fun h ↦ h.2.2) (fun h ↦ absurd ha.1 h.1),
        fun h ↦ .inl ⟨ha.1, hb.1, h⟩⟩
    have hα : (Quotient.mk (D.edgeRel ⟨some aE.val, (some_mem_edgeSet_regrow hw).mpr aE.prop⟩) ''
        C).ncard = (Quotient.mk (M₀.edgeRel aE) '' C).ncard := by
      change (Quotient.mk (regrowEdgeRel M₀ w {aE.val} R.rt
        ⟨some aE.val, (some_mem_edgeSet_regrow hw).mpr aE.prop⟩) '' C).ncard = _
      rw [regrowEdgeRel_some _ aE.prop]
    rw [hT, hα]
    have h0 : (((1 + 1 : ℕ) : ℤ) - 2) = 0 := by norm_num
    rw [h0, mul_zero, Nat.cast_add]
    omega
  have hcu := D.toDTMorphism.r_le_change ⟨⟨⟨some w, hu⟩, Quotient.mk _ i⟩, D.mem_vertexSet_graph _⟩
  have hcv : 0 ≤ D.toDTMorphism.change ⟨none, hv⟩ :=
    finsum_nonneg fun A ↦ finsum_nonneg fun _ ↦ D.toDTMorphism.r_nonneg A
  change 1 ≤ _ at hr
  have hcu' : D.toDTMorphism.change ⟨some w, hu⟩ = 1 := by
    have : D.toDTMorphism.vertexMap ⟨⟨⟨some w, hu⟩, Quotient.mk _ i⟩, D.mem_vertexSet_graph _⟩ =
      ⟨some w, hu⟩ := rfl
    rw [this] at hcu
    omega
  refine isChangeMinimal_regrowDatum R hcm₀ ?_ ?_
  · unfold DTMorphism.IsChangeMinimalAt
    rw [hcu', degree_regrow_some_self hw, Set.inter_eq_left.mpr
      (Set.singleton_subset_iff.mpr haE), Set.ncard_singleton]
    norm_num
  · unfold DTMorphism.IsChangeMinimalAt
    have : D.toDTMorphism.change ⟨none, hv⟩ = 0 := by omega
    rw [this, degree_regrow_none hw, Set.ncard_sdiff_singleton_of_mem haE]
    have h3' : (T₀.incidenceSet w).ncard = 3 := by
      rw [← hw3, degree_eq_incidenceCount, incidenceCount_def]
    rw [h3']
    norm_num

section SlotCells

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} (M₀ : GluingDatum T₀ d) {w : α}
  (hw : w ∈ V(T₀)) (aE : E(T₀)) (i₀ : Fin d) {XU XV XT : Type*} (gU : Fin d → XU)
  (gV : Fin d → XV) (gT : Fin d → XT)

/-- DV19, §6.7, Case {w3}: the new edge of class `i` (inside `A₀`) of a slot member is dangling
by a local reason: at one of its ends every other edge is dangling in `G₀`, and its class there is
the whole `∼t₁`-class. -/
def SlotDanglingT (i : Fin d) : Prop :=
  (∀ k ∈ wClass M₀ hw i₀, gU i = gU k →
      gT i = gT k ∧ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k⟩) ∨
    ∀ k ∈ wClass M₀ hw i₀, gV i = gV k → gT i = gT k ∧
      ∀ e : E(T₀), T₀.Inc e.val w → e ≠ aE → M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩

/-- DV19, §6.7, Case {w3}: the new edge of class `i` (inside `A₀`) of a slot member is non-dangling
and lies in one edge of `H` with an old edge, by a local reason: at one of its ends there is
exactly one other non-dangling edge `[e₀, j]`, every other edge there being dangling (in `G₀`, or
a new edge that is `SlotDanglingT`). -/
def SlotLiveT (i : Fin d) : Prop :=
  (∃ j ∈ wClass M₀ hw i₀, gU i = gU j ∧ ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩ ∧
      (∀ k ∈ wClass M₀ hw i₀, gU i = gU k →
        M₀.edgeRel aE j k ∨ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k⟩) ∧
      ∀ k ∈ wClass M₀ hw i₀, gU i = gU k → gT i = gT k ∨ SlotDanglingT M₀ hw aE i₀ gU gV gT k) ∨
    ∃ j ∈ wClass M₀ hw i₀, gV i = gV j ∧ ∃ e₀ : E(T₀), T₀.Inc e₀.val w ∧ e₀ ≠ aE ∧
      ¬ M₀.graph.IsDanglingEdge ⟨e₀, Quotient.mk _ j⟩ ∧
      (∀ k ∈ wClass M₀ hw i₀, gV i = gV k → ∀ e : E(T₀), T₀.Inc e.val w → e ≠ aE →
        (e = e₀ ∧ M₀.edgeRel e₀ j k) ∨ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩) ∧
      ∀ k ∈ wClass M₀ hw i₀, gV i = gV k → gT i = gT k ∨ SlotDanglingT M₀ hw aE i₀ gU gV gT k

variable {M₀ hw aE i₀ gU gV gT} [T₀.Loopless] [Finite E(T₀)]

/-- Inside `A₀` the slot relation `∼u` is given by the label `gU`. -/
theorem slot_ru_iff (haE : T₀.Inc aE.val w) (hc : SlotConditions M₀ hw aE i₀ gU gV gT)
    {i k : Fin d} (hi : i ∈ wClass M₀ hw i₀) :
    (slotRegrowSetoids gU gV gT haE hc).ru i k ↔ k ∈ wClass M₀ hw i₀ ∧ gU i = gU k := by
  change splitSetoid _ _ _ i k ↔ _
  rw [splitSetoid_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ ⟨h.2.1, h.2.2⟩) (fun h ↦ absurd hi h.1),
    fun h ↦ .inl ⟨hi, h.1, h.2⟩⟩

/-- Inside `A₀` the slot relation `∼v` is given by the label `gV`. -/
theorem slot_rv_iff (haE : T₀.Inc aE.val w) (hc : SlotConditions M₀ hw aE i₀ gU gV gT)
    {i k : Fin d} (hi : i ∈ wClass M₀ hw i₀) :
    (slotRegrowSetoids gU gV gT haE hc).rv i k ↔ k ∈ wClass M₀ hw i₀ ∧ gV i = gV k := by
  change splitSetoid _ _ _ i k ↔ _
  rw [splitSetoid_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ ⟨h.2.1, h.2.2⟩) (fun h ↦ absurd hi h.1),
    fun h ↦ .inl ⟨hi, h.1, h.2⟩⟩

/-- Inside `A₀` the slot relation `∼t₁` is given by the label `gT`. -/
theorem slot_rt_iff (haE : T₀.Inc aE.val w) (hc : SlotConditions M₀ hw aE i₀ gU gV gT)
    {i k : Fin d} (hi : i ∈ wClass M₀ hw i₀) :
    (slotRegrowSetoids gU gV gT haE hc).rt i k ↔ k ∈ wClass M₀ hw i₀ ∧ gT i = gT k := by
  change splitSetoid _ _ _ i k ↔ _
  rw [splitSetoid_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ ⟨h.2.1, h.2.2⟩) (fun h ↦ absurd hi h.1),
    fun h ↦ .inl ⟨hi, h.1, h.2⟩⟩

/-- Away from `A₀` the slot relation `∼u` is `∼α`. -/
theorem slot_ru_iff_of_not_mem (haE : T₀.Inc aE.val w) (hc : SlotConditions M₀ hw aE i₀ gU gV gT)
    {i k : Fin d} (hi : i ∉ wClass M₀ hw i₀) :
    (slotRegrowSetoids gU gV gT haE hc).ru i k ↔ M₀.edgeRel aE i k := by
  change splitSetoid _ _ _ i k ↔ _
  rw [splitSetoid_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ absurd h.1 hi) (fun h ↦ h.2.2), fun h ↦ .inr ⟨hi,
    fun hk ↦ hi ((mem_wClass_iff_of_rel (M₀.refinement ⟨w, hw⟩ aE haE h)).mpr hk), h⟩⟩

/-- Away from `A₀` the slot relation `∼v` is `∼w₀`. -/
theorem slot_rv_iff_of_not_mem (haE : T₀.Inc aE.val w) (hc : SlotConditions M₀ hw aE i₀ gU gV gT)
    {i k : Fin d} (hi : i ∉ wClass M₀ hw i₀) :
    (slotRegrowSetoids gU gV gT haE hc).rv i k ↔ M₀.vertexRel ⟨w, hw⟩ i k := by
  change splitSetoid _ _ _ i k ↔ _
  rw [splitSetoid_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ absurd h.1 hi) (fun h ↦ h.2.2), fun h ↦ .inr ⟨hi,
    fun hk ↦ hi ((mem_wClass_iff_of_rel h).mpr hk), h⟩⟩

/-- Away from `A₀` the slot relation `∼t₁` is `∼α`. -/
theorem slot_rt_iff_of_not_mem (haE : T₀.Inc aE.val w) (hc : SlotConditions M₀ hw aE i₀ gU gV gT)
    {i k : Fin d} (hi : i ∉ wClass M₀ hw i₀) :
    (slotRegrowSetoids gU gV gT haE hc).rt i k ↔ M₀.edgeRel aE i k := by
  change splitSetoid _ _ _ i k ↔ _
  rw [splitSetoid_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ absurd h.1 hi) (fun h ↦ h.2.2), fun h ↦ .inr ⟨hi,
    fun hk ↦ hi ((mem_wClass_iff_of_rel (M₀.refinement ⟨w, hw⟩ aE haE h)).mpr hk), h⟩⟩

/-- A `SlotDanglingT` new edge is dangling. -/
theorem SlotDanglingT.isDanglingEdge (haE : T₀.Inc aE.val w)
    (hc : SlotConditions M₀ hw aE i₀ gU gV gT)
    (hgen : (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph.genus = M₀.graph.genus)
    {i : Fin d} (hi : i ∈ wClass M₀ hw i₀) (h : SlotDanglingT M₀ hw aE i₀ gU gV gT i) :
    (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph.IsDanglingEdge
      ⟨regrowNewEdge _ hw, Quotient.mk _ i⟩ := by
  rcases h with h | h
  · refine isDanglingEdge_regrowNewEdge_of_some_self _ hgen (fun e _ heS k hk ↦ ?_) fun k hk ↦ ?_
    · have he : e = aE := Subtype.ext heS
      subst he
      obtain ⟨hkA, hk⟩ := (slot_ru_iff haE hc hi).mp hk
      exact (h k hkA hk).2
    · obtain ⟨hkA, hk⟩ := (slot_ru_iff haE hc hi).mp hk
      exact (slot_rt_iff haE hc hi).mpr ⟨hkA, (h k hkA hk).1⟩
  · refine isDanglingEdge_regrowNewEdge_of_none _ hgen (fun e he heS k hk ↦ ?_) fun k hk ↦ ?_
    · obtain ⟨hkA, hk⟩ := (slot_rv_iff haE hc hi).mp hk
      exact (h k hkA hk).2 e he fun h' ↦ heS (h' ▸ rfl)
    · obtain ⟨hkA, hk⟩ := (slot_rv_iff haE hc hi).mp hk
      exact (slot_rt_iff haE hc hi).mpr ⟨hkA, (h k hkA hk).1⟩

/-- A `SlotLiveT` new edge is not dangling and its chain has an old edge. -/
theorem SlotLiveT.spec (haE : T₀.Inc aE.val w) (hc : SlotConditions M₀ hw aE i₀ gU gV gT)
    (hgen : (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph.genus = M₀.graph.genus)
    {i : Fin d} (hi : i ∈ wClass M₀ hw i₀) (h : SlotLiveT M₀ hw aE i₀ gU gV gT i) :
    ¬ (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph.IsDanglingEdge
      ⟨regrowNewEdge _ hw, Quotient.mk _ i⟩ ∧
    ∃ a ∈ chain (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph
      ⟨regrowNewEdge _ hw, Quotient.mk _ i⟩, a.1 ≠ regrowNewEdge _ hw := by
  rcases h with ⟨j, hjA, hj, hnd, hS, ht⟩ | ⟨j, hjA, hj, e₀, he₀, hne, hnd, hS, ht⟩
  · have hij := (slot_ru_iff haE hc hi).mpr ⟨hjA, hj⟩
    have hS' : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∈ ({aE.val} : Set β) → ∀ k,
        (slotRegrowSetoids gU gV gT haE hc).ru i k →
        (e = aE ∧ M₀.edgeRel aE j k) ∨ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ := by
      intro e _ heS k hk
      have he : e = aE := Subtype.ext heS
      subst he
      obtain ⟨hkA, hk⟩ := (slot_ru_iff haE hc hi).mp hk
      rcases hS k hkA hk with h | h
      · exact .inl ⟨rfl, h⟩
      · exact .inr h
    have ht' : ∀ k, (slotRegrowSetoids gU gV gT haE hc).ru i k →
        (slotRegrowSetoids gU gV gT haE hc).rt i k ∨
        (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph.IsDanglingEdge
          ⟨regrowNewEdge _ hw, Quotient.mk _ k⟩ := by
      intro k hk
      obtain ⟨hkA, hk⟩ := (slot_ru_iff haE hc hi).mp hk
      rcases ht k hkA hk with h | h
      · exact .inl ((slot_rt_iff haE hc hi).mpr ⟨hkA, h⟩)
      · exact .inr (h.isDanglingEdge haE hc hgen hkA)
    exact ⟨not_isDanglingEdge_regrowNewEdge_of_some_self _ hgen haE rfl hij hnd hS' ht',
      _, mem_chain_regrowNewEdge_of_some_self _ hgen haE rfl hij hnd hS' ht',
      fun h ↦ by cases congrArg Subtype.val h⟩
  · have hij := (slot_rv_iff haE hc hi).mpr ⟨hjA, hj⟩
    have he₀S : e₀.val ∉ ({aE.val} : Set β) := fun h' ↦ hne (Subtype.ext h')
    have hS' : ∀ e : E(T₀), T₀.Inc e.val w → e.val ∉ ({aE.val} : Set β) → ∀ k,
        (slotRegrowSetoids gU gV gT haE hc).rv i k →
        (e = e₀ ∧ M₀.edgeRel e₀ j k) ∨ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ := by
      intro e he heS k hk
      obtain ⟨hkA, hk⟩ := (slot_rv_iff haE hc hi).mp hk
      exact hS k hkA hk e he fun h' ↦ heS (h' ▸ rfl)
    have ht' : ∀ k, (slotRegrowSetoids gU gV gT haE hc).rv i k →
        (slotRegrowSetoids gU gV gT haE hc).rt i k ∨
        (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).graph.IsDanglingEdge
          ⟨regrowNewEdge _ hw, Quotient.mk _ k⟩ := by
      intro k hk
      obtain ⟨hkA, hk⟩ := (slot_rv_iff haE hc hi).mp hk
      rcases ht k hkA hk with h | h
      · exact .inl ((slot_rt_iff haE hc hi).mpr ⟨hkA, h⟩)
      · exact .inr (h.isDanglingEdge haE hc hgen hkA)
    exact ⟨not_isDanglingEdge_regrowNewEdge_of_none _ hgen he₀ he₀S hij hnd hS' ht',
      _, mem_chain_regrowNewEdge_of_none _ hgen he₀ he₀S hij hnd hS' ht',
      fun h ↦ by cases congrArg Subtype.val h⟩

end SlotCells

section SlotAway

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} [T₀.Loopless]

/-- Under dangling-no-glue, an edge `[e, i]` of `G₀` whose class has two elements is not
dangling. -/
theorem not_isDanglingEdge_of_two_le (hdng₀ : M₀.toDTMorphism.DanglingNoGlue) (e : E(T₀))
    (i : Fin d) (h : 2 ≤ {j | M₀.edgeRel e i j}.ncard) :
    ¬ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ i⟩ := by
  intro hd
  have h1 := hdng₀.2 ⟨⟨e, Quotient.mk _ i⟩, M₀.mem_edgeSet_graph' _⟩ hd
  change {k | Quotient.mk (M₀.edgeRel e) k = Quotient.mk _ i}.ncard = 1 at h1
  have hset : {k | Quotient.mk (M₀.edgeRel e) k = Quotient.mk _ i} = {j | M₀.edgeRel e i j} := by
    ext j
    exact ⟨fun h ↦ (M₀.edgeRel e).symm (Quotient.exact h),
      fun h ↦ Quotient.sound ((M₀.edgeRel e).symm h)⟩
  rw [hset] at h1
  omega

/-- Under dangling-no-glue, a vertex `[w₀, i]` of `G₀` with `r ≤ 1` whose class has two
elements has a non-dangling edge above an edge `e ≠ a` of `T₀` (Lemma 55, no-return at `r ≤ 1`). -/
theorem exists_not_isDanglingEdge_of_two_le [Finite E(T₀)] (hdng₀ : M₀.toDTMorphism.DanglingNoGlue)
    {w : α} {hw : w ∈ V(T₀)} (a : E(T₀)) (i : Fin d)
    (hr : M₀.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩ ≤ 1)
    (h : 2 ≤ {j | M₀.vertexRel ⟨w, hw⟩ i j}.ncard) :
    ∃ e : E(T₀), T₀.Inc e.val w ∧ e ≠ a ∧ ∃ j, M₀.vertexRel ⟨w, hw⟩ i j ∧
      ¬ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩ := by
  classical
  set A : V(M₀.graph) := ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀.mem_vertexSet_graph _⟩
  have hnd : ¬ M₀.graph.IsDanglingVertex A.val := by
    intro hd
    have h1 := hdng₀.1 A hd
    change M₀.vertexIndex A = 1 at h1
    rw [vertexIndex_mk] at h1
    omega
  have hnr := DTMorphism.DanglingNoGlue.noReturnAt _ M₀.connected_graph hdng₀ hnd hr
  unfold DTMorphism.NoReturnAt at hnr
  obtain ⟨x, hx, hxa⟩ : ∃ x ∈ M₀.graph.ndEdges A.val, M₀.toDTMorphism.edgeMap x ≠ a := by
    by_contra hno
    push Not at hno
    have hsub : M₀.toDTMorphism.edgeMap '' M₀.graph.ndEdges A.val ⊆ {a} := by
      rintro _ ⟨x, hx, rfl⟩
      exact hno x hx
    have := Set.ncard_le_ncard hsub (Set.finite_singleton a)
    rw [Set.ncard_singleton] at this
    omega
  obtain ⟨hxinc, hxnd⟩ := hx
  obtain ⟨⟨e, b⟩, hxe⟩ := x
  obtain ⟨heinc, k, hk, hki⟩ := M₀.graph_inc.mp hxinc
  change Quotient.mk _ k = b at hk
  subst hk
  exact ⟨e, heinc, hxa, k, (M₀.vertexRel _).symm (Quotient.exact hki), hxnd⟩

end SlotAway

section SlotMember

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {hw : w ∈ V(T.contract {t.val})} {aE : E(T.contract {t.val})} {i₀ : Fin d} {XU XV XT : Type*}
  {gU : Fin d → XU} {gV : Fin d → XV} {gT : Fin d → XT}

/-- DV19, §6.7, Cases {w3}, {w2} (E), Def. 82: the member regrown from a slot of `A₀` in a copy
`M₀' ≅ M₀` that satisfies the local conditions and is change-minimal is possibly full-dimensional
of genus `g`; away from `A₀` the vertices above `w₀` have `r₀ ≤ 1`. -/
theorem isPossiblyFullDim_slot_of_isChangeMinimal
    [Fintype E((T.contract {t.val}).regrow w {aE.val})]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {M₀' : GluingDatum (T.contract {t.val}) d} (φ : M₀.Iso M₀')
    (haE : (T.contract {t.val}).Inc aE.val w) (hc : SlotConditions M₀' hw aE i₀ gU gV gT)
    (hrout : ∀ i ∉ wClass M₀' hw i₀,
      M₀'.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀'.mem_vertexSet_graph _⟩ ≤ 1)
    (hcount : (gT '' wClass M₀' hw i₀).ncard + 1 =
      (gU '' wClass M₀' hw i₀).ncard + (gV '' wClass M₀' hw i₀).ncard)
    (hcm : (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).toDTMorphism.IsChangeMinimal)
    (hAu : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gU i = gU j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gU i = gU j ∧ ¬ M₀'.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩)
    (hAv : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gV i = gV j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gV i = gV j ∧ ∃ e : E(T.contract {t.val}),
        (T.contract {t.val}).Inc e.val w ∧ e ≠ aE ∧ ¬ M₀'.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩)
    (hAt : ∀ i ∈ wClass M₀' hw i₀, SlotLiveT M₀' hw aE i₀ gU gV gT i ∨
      (SlotDanglingT M₀' hw aE i₀ gU gV gT i ∧
        {j | j ∈ wClass M₀' hw i₀ ∧ gT i = gT j}.ncard = 1)) :
    (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).IsPossiblyFullDim g := by
  classical
  set R := slotRegrowSetoids gU gV gT haE hc with hRdef
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀'.toDTMorphism.DanglingNoGlue :=
    φ.danglingNoGlue (h.danglingNoGlue hg hPM.2.2.2.1)
  have hgen' : (regrowDatum R).graph.genus = M₀'.graph.genus := genus_slot haE hc hcount
  have hgen : (regrowDatum R).graph.genus = g :=
    hgen'.trans (φ.toGraphIso.genus_eq.trans (hg.trans hM.2.2))
  -- the classes of the new cells, inside and outside `A₀`
  have hsu : ∀ i ∈ wClass M₀' hw i₀,
      {j | R.ru i j} = {j | j ∈ wClass M₀' hw i₀ ∧ gU i = gU j} := fun i hi ↦
    Set.ext fun _ ↦ slot_ru_iff haE hc hi
  have hsv : ∀ i ∈ wClass M₀' hw i₀,
      {j | R.rv i j} = {j | j ∈ wClass M₀' hw i₀ ∧ gV i = gV j} := fun i hi ↦
    Set.ext fun _ ↦ slot_rv_iff haE hc hi
  have hst : ∀ i ∈ wClass M₀' hw i₀,
      {j | R.rt i j} = {j | j ∈ wClass M₀' hw i₀ ∧ gT i = gT j} := fun i hi ↦
    Set.ext fun _ ↦ slot_rt_iff haE hc hi
  have hαS : ∀ e : E(T.contract {t.val}), e.val ∈ ({aE.val} : Set β) → e = aE :=
    fun e he ↦ Subtype.ext he
  -- away from `A₀`, a new edge sees one edge `[α, i]` at `u`
  have hSout : ∀ i ∉ wClass M₀' hw i₀, ∀ e : E(T.contract {t.val}),
      (T.contract {t.val}).Inc e.val w → e.val ∈ ({aE.val} : Set β) → ∀ k, R.ru i k →
      (e = aE ∧ M₀'.edgeRel aE i k) ∨ M₀'.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ :=
    fun i hi e _ heS k hk ↦ .inl ⟨hαS e heS, (slot_ru_iff_of_not_mem haE hc hi).mp hk⟩
  have htout : ∀ i ∉ wClass M₀' hw i₀, ∀ k, R.ru i k → R.rt i k := fun i hi k hk ↦
    (slot_rt_iff_of_not_mem haE hc hi).mpr ((slot_ru_iff_of_not_mem haE hc hi).mp hk)
  have hdng : (regrowDatum R).toDTMorphism.DanglingNoGlue := by
    refine danglingNoGlue_regrowDatum_of_two_le R hdng₀ hgen' (fun i h2 ↦ ?_) (fun i h2 ↦ ?_)
      (fun i h2 ↦ ?_)
    · by_cases hi : i ∈ wClass M₀' hw i₀
      · rw [hsu i hi] at h2
        obtain ⟨j, hjA, hj, hnd⟩ := hAu i hi h2
        exact not_isDanglingVertex_regrow_some_self R hgen'
          ((slot_ru_iff haE hc hi).mpr ⟨hjA, hj⟩) haE rfl hnd
      · have hs : {j | R.ru i j} = {j | M₀'.edgeRel aE i j} :=
          Set.ext fun _ ↦ slot_ru_iff_of_not_mem haE hc hi
        rw [hs] at h2
        exact not_isDanglingVertex_regrow_some_self R hgen' (R.ru.refl i) haE rfl
          (not_isDanglingEdge_of_two_le hdng₀ aE i h2)
    · by_cases hi : i ∈ wClass M₀' hw i₀
      · rw [hsv i hi] at h2
        obtain ⟨j, hjA, hj, e, he, hne, hnd⟩ := hAv i hi h2
        exact not_isDanglingVertex_regrow_none R hgen'
          ((slot_rv_iff haE hc hi).mpr ⟨hjA, hj⟩) he (fun h' ↦ hne (hαS e h')) hnd
      · have hs : {j | R.rv i j} = {j | M₀'.vertexRel ⟨w, hw⟩ i j} :=
          Set.ext fun _ ↦ slot_rv_iff_of_not_mem haE hc hi
        rw [hs] at h2
        obtain ⟨e, he, hne, j, hij, hnd⟩ :=
          exists_not_isDanglingEdge_of_two_le hdng₀ aE i (hrout i hi) h2
        exact not_isDanglingVertex_regrow_none R hgen'
          ((slot_rv_iff_of_not_mem haE hc hi).mpr hij) he (fun h' ↦ hne (hαS e h')) hnd
    · by_cases hi : i ∈ wClass M₀' hw i₀
      · rw [hst i hi] at h2
        rcases hAt i hi with hl | ⟨-, h1⟩
        · exact (hl.spec haE hc hgen' hi).1
        · omega
      · have hs : {j | R.rt i j} = {j | M₀'.edgeRel aE i j} :=
          Set.ext fun _ ↦ slot_rt_iff_of_not_mem haE hc hi
        rw [hs] at h2
        exact not_isDanglingEdge_regrowNewEdge_of_some_self R hgen' haE rfl (R.ru.refl i)
          (not_isDanglingEdge_of_two_le hdng₀ aE i h2) (hSout i hi)
          fun k hk ↦ .inl (htout i hi k hk)
  have hnr := DTMorphism.IsChangeMinimal.noReturn _ (regrowDatum R).connected_graph hcm hdng
  have hnoc := forall_exists_not_mem_edgesAbove_regrow R fun i hnd ↦ by
    by_cases hi : i ∈ wClass M₀' hw i₀
    · rcases hAt i hi with hl | ⟨hd, -⟩
      · exact (hl.spec haE hc hgen' hi).2
      · exact absurd (hd.isDanglingEdge haE hc hgen' hi) hnd
    · by_cases hα : M₀'.graph.IsDanglingEdge ⟨aE, Quotient.mk _ i⟩
      · refine absurd (isDanglingEdge_regrowNewEdge_of_some_self R hgen' (fun e _ heS k hk ↦ ?_)
          (htout i hi)) hnd
        rw [hαS e heS, show (⟨aE, Quotient.mk _ k⟩ : Σ s : E(T.contract {t.val}),
            Quotient (M₀'.edgeRel s)) = ⟨aE, Quotient.mk _ i⟩ from
          congrArg (Sigma.mk aE) (Quotient.sound ((M₀'.edgeRel aE).symm
            ((slot_ru_iff_of_not_mem haE hc hi).mp hk)))]
        exact hα
      · exact ⟨_, mem_chain_regrowNewEdge_of_some_self R hgen' haE rfl (R.ru.refl i) hα
          (hSout i hi) fun k hk ↦ .inl (htout i hi k hk), fun h' ↦ by cases congrArg Subtype.val h'⟩
  have hHD : (Nat.card E(combinatorialType (regrowDatum R).graph) : ℤ) = 3 * g - 3 := by
    rw [card_edgeSet_combinatorialType_regrowDatum_eq R hgen' hnoc,
      ← Nat.card_congr φ.typeEdgeEquiv, hH]
    have h2 := hPM.2.2.2.2.2.2
    have h3 : Nat.card E(combinatorialType M.graph) = m := by
      simpa using Nat.card_congr L.source
    omega
  exact isPossiblyFullDim_regrowDatum hM h R hgen hcm hdng hnr hHD

/-- DV19, §6.7, Case {w3} (E), Def. 82: the member regrown from a slot of `A₀` in a copy
`M₀' ≅ M₀` that satisfies the local conditions is possibly full-dimensional of genus `g`. -/
theorem isPossiblyFullDim_slot [Fintype E((T.contract {t.val}).regrow w {aE.val})]
    (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {M₀' : GluingDatum (T.contract {t.val}) d} (φ : M₀.Iso M₀')
    (haE : (T.contract {t.val}).Inc aE.val w) (hc : SlotConditions M₀' hw aE i₀ gU gV gT)
    (hw3 : (T.contract {t.val}).degree w = 3)
    (hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₀'.toDTMorphism.IsChangeMinimalAt y)
    (hch₀ : M₀'.toDTMorphism.change ⟨w, hw⟩ = 1)
    (hcount : (gT '' wClass M₀' hw i₀).ncard + 1 =
      (gU '' wClass M₀' hw i₀).ncard + (gV '' wClass M₀' hw i₀).ncard)
    (hr1 : ∃ i ∈ wClass M₀' hw i₀,
      3 ≤ (gT '' {j | j ∈ wClass M₀' hw i₀ ∧ gU i = gU j}).ncard +
        (Quotient.mk (M₀'.edgeRel aE) '' {j | j ∈ wClass M₀' hw i₀ ∧ gU i = gU j}).ncard)
    (hAu : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gU i = gU j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gU i = gU j ∧ ¬ M₀'.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩)
    (hAv : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gV i = gV j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gV i = gV j ∧ ∃ e : E(T.contract {t.val}),
        (T.contract {t.val}).Inc e.val w ∧ e ≠ aE ∧ ¬ M₀'.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩)
    (hAt : ∀ i ∈ wClass M₀' hw i₀, SlotLiveT M₀' hw aE i₀ gU gV gT i ∨
      (SlotDanglingT M₀' hw aE i₀ gU gV gT i ∧
        {j | j ∈ wClass M₀' hw i₀ ∧ gT i = gT j}.ncard = 1)) :
    (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).IsPossiblyFullDim g :=
  isPossiblyFullDim_slot_of_isChangeMinimal L hM h hg hH φ haE hc
    (fun _ _ ↦ hch₀ ▸ M₀'.toDTMorphism.r_le_change _) hcount
    (isChangeMinimal_slot haE hc hw3 hcm₀ hch₀ (genus_slot haE hc hcount) hr1) hAu hAv hAt

/-- DV19, §6.7, Cases {w3}, {w2} (E): a change-minimal slot of `A₀` in a copy `M₀' ≅ M₀` on the
same tree, with `r₀ ≤ 1` away from `A₀`, gives a member of `P*(M₀)` as in `exists_slot_member_via`.
-/
theorem exists_slot_member_via_of_isChangeMinimal (L : M.Labelling m m) (hM : M.IsFD g)
    (h : M₀.IsLimit M) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {M₀' : GluingDatum (T.contract {t.val}) d} (φ : M₀.Iso M₀')
    (hφ : ∀ s, φ.tree.edgeEquiv s = s)
    (haE : (T.contract {t.val}).Inc aE.val w) (hc : SlotConditions M₀' hw aE i₀ gU gV gT)
    (hrout : ∀ i ∉ wClass M₀' hw i₀,
      M₀'.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i⟩, M₀'.mem_vertexSet_graph _⟩ ≤ 1)
    (hcount : (gT '' wClass M₀' hw i₀).ncard + 1 =
      (gU '' wClass M₀' hw i₀).ncard + (gV '' wClass M₀' hw i₀).ncard)
    (hcm : (regrowDatum (slotRegrowSetoids gU gV gT haE hc)).toDTMorphism.IsChangeMinimal)
    (hAu : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gU i = gU j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gU i = gU j ∧ ¬ M₀'.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩)
    (hAv : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gV i = gV j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gV i = gV j ∧ ∃ e : E(T.contract {t.val}),
        (T.contract {t.val}).Inc e.val w ∧ e ≠ aE ∧ ¬ M₀'.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩)
    (hAt : ∀ i ∈ wClass M₀' hw i₀, SlotLiveT M₀' hw aE i₀ gU gV gT i ∨
      (SlotDanglingT M₀' hw aE i₀ gU gV gT i ∧
        {j | j ∈ wClass M₀' hw i₀ ∧ gT i = gT j}.ncard = 1)) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {aE} := by
  classical
  set R := slotRegrowSetoids gU gV gT haE hc with hRdef
  have : Fintype E((T.contract {t.val}).regrow w {aE.val}) :=
    @Fintype.ofFinite _ (finite_edgeSet_regrow (S := {aE.val}) M₀' hw).to_subtype
  have hαS : ∀ e : E(T.contract {t.val}), e.val ∈ ({aE.val} : Set β) → e = aE :=
    fun e he ↦ Subtype.ext he
  have hP := isPossiblyFullDim_slot_of_isChangeMinimal L hM h hg hH φ haE hc hrout hcount hcm hAu
    hAv hAt
  obtain ⟨hIn, hVia⟩ := CompatibleMember.regrowVia_spec L hM h hg hH φ R hP
  refine ⟨CompatibleMember.regrowVia L hM h hg hH φ R hP, φ.trans (isoRegrowLimit hw),
    ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, hIn, hVia, regrow_inc_none.mpr ⟨hw, .inl rfl⟩, ?_⟩
  ext s
  rw [Set.mem_inter_iff, side_regrowVia_some L hM h hg hH φ hφ, Set.mem_singleton_iff]
  refine ⟨fun h ↦ hαS s h.1.2, fun h ↦ ?_⟩
  subst h
  exact ⟨⟨haE, rfl⟩, haE⟩

/-- DV19, §6.7, Case {w3} (E): a slot of `A₀` in a copy `M₀' ≅ M₀` on the same tree (for instance
`relabelBranch M₀`), given by labels `gU`, `gV`, `gT` that satisfy the local conditions (gluing,
genus, one vertex above `u` with `r ≥ 1`, dangling-no-glue and the `H` count at `A₀`), gives a
member of `P*(M₀)`, compatible with `L`, whose side at `some w₀` is `{α}`. -/
theorem exists_slot_member_via (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    {M₀' : GluingDatum (T.contract {t.val}) d} (φ : M₀.Iso M₀')
    (hφ : ∀ s, φ.tree.edgeEquiv s = s)
    (haE : (T.contract {t.val}).Inc aE.val w) (hc : SlotConditions M₀' hw aE i₀ gU gV gT)
    (hw3 : (T.contract {t.val}).degree w = 3)
    (hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₀'.toDTMorphism.IsChangeMinimalAt y)
    (hch₀ : M₀'.toDTMorphism.change ⟨w, hw⟩ = 1)
    (hcount : (gT '' wClass M₀' hw i₀).ncard + 1 =
      (gU '' wClass M₀' hw i₀).ncard + (gV '' wClass M₀' hw i₀).ncard)
    (hr1 : ∃ i ∈ wClass M₀' hw i₀,
      3 ≤ (gT '' {j | j ∈ wClass M₀' hw i₀ ∧ gU i = gU j}).ncard +
        (Quotient.mk (M₀'.edgeRel aE) '' {j | j ∈ wClass M₀' hw i₀ ∧ gU i = gU j}).ncard)
    (hAu : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gU i = gU j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gU i = gU j ∧ ¬ M₀'.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩)
    (hAv : ∀ i ∈ wClass M₀' hw i₀, 2 ≤ {j | j ∈ wClass M₀' hw i₀ ∧ gV i = gV j}.ncard →
      ∃ j ∈ wClass M₀' hw i₀, gV i = gV j ∧ ∃ e : E(T.contract {t.val}),
        (T.contract {t.val}).Inc e.val w ∧ e ≠ aE ∧ ¬ M₀'.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩)
    (hAt : ∀ i ∈ wClass M₀' hw i₀, SlotLiveT M₀' hw aE i₀ gU gV gT i ∨
      (SlotDanglingT M₀' hw aE i₀ gU gV gT i ∧
        {j | j ∈ wClass M₀' hw i₀ ∧ gT i = gT j}.ncard = 1)) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {aE} :=
  exists_slot_member_via_of_isChangeMinimal L hM h hg hH φ hφ haE hc
    (fun _ _ ↦ hch₀ ▸ M₀'.toDTMorphism.r_le_change _) hcount
    (isChangeMinimal_slot haE hc hw3 hcm₀ hch₀ (genus_slot haE hc hcount) hr1) hAu hAv hAt

/-- DV19, §6.7, Case {w3} (E): a slot of `A₀` given by labels `gU`, `gV`, `gT` that satisfy the
local conditions (gluing, genus, one vertex above `u` with `r ≥ 1`, dangling-no-glue and the
`H` count at `A₀`) gives a member of `P*(M₀)`, compatible with `L`, whose side at `some w₀` is
`{α}`. -/
theorem exists_slot_member (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (haE : (T.contract {t.val}).Inc aE.val w) (hc : SlotConditions M₀ hw aE i₀ gU gV gT)
    (hw3 : (T.contract {t.val}).degree w = 3)
    (hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₀.toDTMorphism.IsChangeMinimalAt y)
    (hch₀ : M₀.toDTMorphism.change ⟨w, hw⟩ = 1)
    (hcount : (gT '' wClass M₀ hw i₀).ncard + 1 =
      (gU '' wClass M₀ hw i₀).ncard + (gV '' wClass M₀ hw i₀).ncard)
    (hr1 : ∃ i ∈ wClass M₀ hw i₀,
      3 ≤ (gT '' {j | j ∈ wClass M₀ hw i₀ ∧ gU i = gU j}).ncard +
        (Quotient.mk (M₀.edgeRel aE) '' {j | j ∈ wClass M₀ hw i₀ ∧ gU i = gU j}).ncard)
    (hAu : ∀ i ∈ wClass M₀ hw i₀, 2 ≤ {j | j ∈ wClass M₀ hw i₀ ∧ gU i = gU j}.ncard →
      ∃ j ∈ wClass M₀ hw i₀, gU i = gU j ∧ ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩)
    (hAv : ∀ i ∈ wClass M₀ hw i₀, 2 ≤ {j | j ∈ wClass M₀ hw i₀ ∧ gV i = gV j}.ncard →
      ∃ j ∈ wClass M₀ hw i₀, gV i = gV j ∧ ∃ e : E(T.contract {t.val}),
        (T.contract {t.val}).Inc e.val w ∧ e ≠ aE ∧ ¬ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩)
    (hAt : ∀ i ∈ wClass M₀ hw i₀, SlotLiveT M₀ hw aE i₀ gU gV gT i ∨
      (SlotDanglingT M₀ hw aE i₀ gU gV gT i ∧
        {j | j ∈ wClass M₀ hw i₀ ∧ gT i = gT j}.ncard = 1)) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {aE} :=
  exists_slot_member_via L hM h hg hH (Iso.refl M₀) (fun _ ↦ rfl) haE hc hw3 hcm₀ hch₀ hcount hr1
    hAu hAv hAt

end SlotMember

end W3

section Helpers

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d}

/-- The index of an edge `[e, j]` of `W/∼` is the size of the class of `j` under `∼e`. -/
theorem edgeIndex_mk (e : E(T₀)) (j : Fin d) (h : ⟨e, Quotient.mk _ j⟩ ∈ E(M₀.graph)) :
    M₀.edgeIndex ⟨⟨e, Quotient.mk _ j⟩, h⟩ = {k | M₀.edgeRel e j k}.ncard := by
  change {k | Quotient.mk (M₀.edgeRel e) k = Quotient.mk _ j}.ncard = _
  congr 1
  ext k
  exact ⟨fun h ↦ (M₀.edgeRel e).symm (Quotient.exact h),
    fun h ↦ Quotient.sound ((M₀.edgeRel e).symm h)⟩

/-- Under dangling-no-glue, the class of a dangling edge `[e, k]` is `{k}`. -/
theorem eq_of_isDanglingEdge [T₀.Loopless] (hdng₀ : M₀.toDTMorphism.DanglingNoGlue)
    {e : E(T₀)} {k k' : Fin d} (hd : M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩)
    (h : M₀.edgeRel e k k') : k' = k := by
  have h1 := hdng₀.2 ⟨⟨e, Quotient.mk _ k⟩, M₀.mem_edgeSet_graph' _⟩ hd
  change M₀.edgeIndex _ = 1 at h1
  rw [edgeIndex_mk, Set.ncard_eq_one] at h1
  obtain ⟨x, hx⟩ := h1
  have h₁ : k ∈ ({x} : Set (Fin d)) := hx ▸ (M₀.edgeRel e).refl k
  have h₂ : k' ∈ ({x} : Set (Fin d)) := hx ▸ h
  exact h₂.trans h₁.symm

/-- Under dangling-no-glue, `∼e` separates the points of a set `C` of dangling sheets. -/
theorem ncard_image_mk_of_isDanglingEdge [T₀.Loopless] (hdng₀ : M₀.toDTMorphism.DanglingNoGlue)
    {e : E(T₀)} {C : Set (Fin d)} (hC : ∀ k ∈ C, M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩) :
    (Quotient.mk (M₀.edgeRel e) '' C).ncard = C.ncard :=
  Set.InjOn.ncard_image fun k hk _ _ h ↦
    (eq_of_isDanglingEdge hdng₀ (hC k hk) (Quotient.exact h)).symm

variable {w : α} {hw : w ∈ V(T₀)} {i₀ : Fin d}

/-- An edge `[e, j]` at `[w₀, i₀]`: `e` is at `w₀` and the class of `j` under `∼e` lies in the class
of `i₀` under `∼w₀`. -/
theorem W3.mem_wClass_of_graph_inc {e : E(T₀)} {j : Fin d}
    (h : M₀.graph.Inc ⟨e, Quotient.mk _ j⟩ ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩) :
    T₀.Inc e.val w ∧ ∀ k, M₀.edgeRel e j k → k ∈ W3.wClass M₀ hw i₀ := by
  obtain ⟨hinc, k, hk, hki⟩ := M₀.graph_inc.mp h
  refine ⟨hinc, fun k' hk' ↦ ?_⟩
  have h1 : M₀.vertexRel ⟨w, hw⟩ i₀ k := (M₀.vertexRel _).symm (Quotient.exact hki)
  have h2 : M₀.edgeRel e k j := Quotient.exact hk
  exact (M₀.vertexRel _).trans h1
    (M₀.refinement ⟨w, hw⟩ e hinc ((M₀.edgeRel e).trans h2 hk'))

/-- An edge `[e, k]` with `e` at `w₀` and `k ∼w₀ i₀` is at `[w₀, i₀]`. -/
theorem W3.graph_inc_of_mem_wClass {e : E(T₀)} {k : Fin d} (he : T₀.Inc e.val w)
    (hk : k ∈ W3.wClass M₀ hw i₀) :
    M₀.graph.Inc ⟨e, Quotient.mk _ k⟩ ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩ :=
  M₀.graph_inc.mpr ⟨he, k, rfl, Quotient.sound ((M₀.vertexRel _).symm hk)⟩

/-- At a trivalent vertex `w₀`, two edges `a ≠ b` and a third one `c` are all the edges. -/
theorem W3.exists_third_edge [T₀.Loopless] [Finite E(T₀)] (hw3 : T₀.degree w = 3) {a b : E(T₀)}
    (ha : T₀.Inc a.val w) (hb : T₀.Inc b.val w) (hab : a ≠ b) :
    ∃ c : E(T₀), T₀.Inc c.val w ∧ c ≠ a ∧ c ≠ b ∧
      ∀ e : E(T₀), T₀.Inc e.val w ↔ (e = a ∨ e = b ∨ e = c) := by
  classical
  set I : Set E(T₀) := {e | T₀.Inc e.val w}
  have hI : I.ncard = 3 := by
    rw [← hw3, degree_eq_incidenceCount, incidenceCount_def]
    have : Subtype.val '' I = T₀.incidenceSet w := by
      ext e
      exact ⟨fun ⟨e', he', hee'⟩ ↦ hee' ▸ he', fun he ↦ ⟨⟨e, he.edge_mem⟩, he, rfl⟩⟩
    rw [← this, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hab2 : ({a, b} : Set E(T₀)).ncard = 2 := Set.ncard_pair hab
  obtain ⟨c, hcI, hcab⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (s := {a, b}) (t := I)
    (by omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcab
  have hsub : ({a, b, c} : Set E(T₀)) ⊆ I := by
    rintro e (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact hcI
  have h3 : ({a, b, c} : Set E(T₀)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, Ne.symm hcab.1]), Set.ncard_pair
      (Ne.symm hcab.2)]
  have hEq := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  refine ⟨c, hcI, hcab.1, hcab.2, fun e ↦ ?_⟩
  change e ∈ I ↔ _
  rw [← hEq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- At a trivalent vertex with edges `a`, `b`, `c`, a sum over the edges other than `a`. -/
theorem W3.finsum_inc_ne_eq {X : Type*} [AddCommMonoid X] {a b c : E(T₀)} (hbc : b ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hI : ∀ e : E(T₀), T₀.Inc e.val w ↔ (e = a ∨ e = b ∨ e = c))
    (F : E(T₀) → X) : ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e ≠ a), F e = F b + F c := by
  have hset : {e : E(T₀) | T₀.Inc e.val w ∧ e ≠ a} = {b, c} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hI]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact absurd rfl hne
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨.inr (.inl rfl), Ne.symm hab⟩
      · exact ⟨.inr (.inr rfl), Ne.symm hac⟩
  change ∑ᶠ e ∈ {e : E(T₀) | T₀.Inc e.val w ∧ e ≠ a}, F e = _
  rw [hset, finsum_mem_pair hbc]

end Helpers

namespace W3

section T3Member

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)}

/-- DV19, §6.7, Case {w3-r1-nd3-t3} (E, L3417–3499, Figure 30): the two members. For
`α = φ₀(e₃)` the slot is `U = V = T = {A₀}`; for `α = φ₀(e₄)` it is `U = {A₀}`,
`V = T = {E₂, E₃}`. Here `|e₂| + |e₃| = |e₄| = |A₀|` (Lemma 54 at `r₀ = 1`). -/
theorem T3.exists_member (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (e₂ e₃ e₄ : M₀.graph.ndEdges A₀.val)
    (he : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₃ ≠ e₄)
    (ht : M₀.toDTMorphism.edgeMap e₂ = M₀.toDTMorphism.edgeMap e₃ ∧
      M₀.toDTMorphism.edgeMap e₃ ≠ M₀.toDTMorphism.edgeMap e₄)
    (s : E(T.contract {t.val}))
    (hs : s = M₀.toDTMorphism.edgeMap e₃ ∨ s = M₀.toDTMorphism.edgeMap e₄) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s' | (T.contract {t.val}).Inc s'.val (contractVertex {t.val} u).val} =
          {s} := by
  classical
  have hcmM := hM.isChangeMinimal
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 1 := by
    have hC := h.change_add_degree huv hg hcmM
    rw [hw] at hC
    push_cast at hC
    omega
  have hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ (contractVertex {t.val} u).val →
      M₀.toDTMorphism.IsChangeMinimalAt y := fun y hy ↦
    h.isChangeMinimalAt_of_ne huv hcmM fun h' ↦ hy (congrArg Subtype.val h')
  -- `A₀ = [w₀, i₀]` and its three non-dangling edges `[τ₂, j₂]`, `[τ₂, j₃]`, `[τ₄, j₄]`
  obtain ⟨⟨x, c⟩, hAm⟩ := A₀
  change x = contractVertex {t.val} u at hA₀
  subst hA₀
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  obtain ⟨⟨⟨τ₂, c₂⟩, hm₂⟩, hn₂⟩ := e₂
  obtain ⟨⟨⟨τ₃, c₃⟩, hm₃⟩, hn₃⟩ := e₃
  obtain ⟨⟨⟨τ₄, c₄⟩, hm₄⟩, hn₄⟩ := e₄
  obtain ⟨j₂, rfl⟩ := Quotient.exists_rep c₂
  obtain ⟨j₃, rfl⟩ := Quotient.exists_rep c₃
  obtain ⟨j₄, rfl⟩ := Quotient.exists_rep c₄
  change τ₂ = τ₃ ∧ τ₃ ≠ τ₄ at ht
  obtain ⟨h23, hτ⟩ := ht
  subst h23
  change s = τ₂ ∨ s = τ₄ at hs
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  set A := wClass M₀ hwV i₀ with hAdef
  obtain ⟨hτ₂w, hE₂⟩ := mem_wClass_of_graph_inc (i₀ := i₀) (hw := hwV) hn₂.1
  obtain ⟨-, hE₃⟩ := mem_wClass_of_graph_inc (i₀ := i₀) (hw := hwV) hn₃.1
  obtain ⟨hτ₄w, hE₄⟩ := mem_wClass_of_graph_inc (i₀ := i₀) (hw := hwV) hn₄.1
  have hj₂ := hE₂ j₂ ((M₀.edgeRel _).refl j₂)
  have hj₃ := hE₃ j₃ ((M₀.edgeRel _).refl j₃)
  have hj₄ := hE₄ j₄ ((M₀.edgeRel _).refl j₄)
  have hi₀ : i₀ ∈ A := (M₀.vertexRel _).refl i₀
  -- the three edges of `G₀` and the non-dangling edges at `A₀`
  set x₂ : E(M₀.graph) := ⟨⟨τ₂, Quotient.mk _ j₂⟩, hm₂⟩
  set x₃ : E(M₀.graph) := ⟨⟨τ₂, Quotient.mk _ j₃⟩, hm₃⟩
  set x₄ : E(M₀.graph) := ⟨⟨τ₄, Quotient.mk _ j₄⟩, hm₄⟩
  have hne23 : x₂ ≠ x₃ := fun h' ↦ he.1 (Subtype.ext h')
  have hne24 : x₂ ≠ x₄ := fun h' ↦ he.2.1 (Subtype.ext h')
  have hne34 : x₃ ≠ x₄ := fun h' ↦ he.2.2 (Subtype.ext h')
  have hnd3 : M₀.graph.ndEdges (⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAm⟩ :
      V(M₀.graph)).val = {x₂, x₃, x₄} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ (rfl | rfl | rfl)
      · exact hn₂
      · exact hn₃
      · exact hn₄
    · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hne23, hne24⟩), Set.ncard_pair hne34]
  have hF1 : ∀ (e : E(T.contract {t.val})) (k : Fin d), (T.contract {t.val}).Inc e.val w →
      k ∈ A → ¬ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ →
      (e = τ₂ ∧ (M₀.edgeRel τ₂ j₂ k ∨ M₀.edgeRel τ₂ j₃ k)) ∨ (e = τ₄ ∧ M₀.edgeRel τ₄ j₄ k) := by
    intro e k he hk hnd'
    have hmem : (⟨⟨e, Quotient.mk _ k⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
        M₀.graph.ndEdges (⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAm⟩ :
          V(M₀.graph)).val := ⟨graph_inc_of_mem_wClass he hk, hnd'⟩
    rw [hnd3] at hmem
    rcases hmem with h' | h' | h'
    all_goals
      obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.mp (congrArg Subtype.val h')
      have h''' := (M₀.edgeRel _).symm (Quotient.exact (eq_of_heq h''))
    · exact .inl ⟨rfl, .inl h'''⟩
    · exact .inl ⟨rfl, .inr h'''⟩
    · exact .inr ⟨rfl, h'''⟩
  -- sizes (Lemma 54 at `r₀ = 1`): `|e₂| + |e₃| = |e₄| = |A₀|`
  have hr54 := DTMorphism.r_eq_of_ndEdges_eq_triple _ hdng₀ hne23 hne24 hne34 hnd3
  have h23 := M₀.toDTMorphism.edgeIndex_add_le_vertexIndex hn₂.1 hn₃.1 hne23 rfl
  have h4 := M₀.toDTMorphism.edgeIndex_le_vertexIndex hn₄.1
  have k2 : M₀.toDTMorphism.edgeIndex x₂ = {k | M₀.edgeRel τ₂ j₂ k}.ncard := edgeIndex_mk _ _ _
  have k3 : M₀.toDTMorphism.edgeIndex x₃ = {k | M₀.edgeRel τ₂ j₃ k}.ncard := edgeIndex_mk _ _ _
  have k4 : M₀.toDTMorphism.edgeIndex x₄ = {k | M₀.edgeRel τ₄ j₄ k}.ncard := edgeIndex_mk _ _ _
  have kA : M₀.toDTMorphism.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAm⟩ =
      A.ncard := M₀.vertexIndex_mk _ _ hAm
  rw [hr, k2, k3, k4, kA] at hr54
  rw [k2, k3, kA] at h23
  rw [k4, kA] at h4
  have hE4A : ∀ k ∈ A, M₀.edgeRel τ₄ j₄ k := by
    have heq := Set.eq_of_subset_of_ncard_le (s := {k | M₀.edgeRel τ₄ j₄ k}) (t := A)
      (fun k hk ↦ hE₄ k hk) (by omega) (Set.toFinite _)
    intro k hk
    rw [← heq] at hk
    exact hk
  have hdisj : ∀ k, M₀.edgeRel τ₂ j₂ k → ¬ M₀.edgeRel τ₂ j₃ k := fun k h1 h2 ↦
    hne23 (Subtype.ext (congrArg (Sigma.mk τ₂)
      (Quotient.sound ((M₀.edgeRel τ₂).trans h1 ((M₀.edgeRel τ₂).symm h2)))))
  have hcov : ∀ k ∈ A, M₀.edgeRel τ₂ j₂ k ∨ M₀.edgeRel τ₂ j₃ k := by
    have hU : {k | M₀.edgeRel τ₂ j₂ k} ∪ {k | M₀.edgeRel τ₂ j₃ k} ⊆ A := by
      rintro k (hk | hk)
      · exact hE₂ k hk
      · exact hE₃ k hk
    have hcard := Set.ncard_union_eq (Set.disjoint_left.mpr fun k h1 h2 ↦ hdisj k h1 h2)
      (Set.toFinite {k | M₀.edgeRel τ₂ j₂ k}) (Set.toFinite {k | M₀.edgeRel τ₂ j₃ k})
    have heq := Set.eq_of_subset_of_ncard_le hU (by omega) (Set.toFinite _)
    intro k hk
    rw [← heq] at hk
    exact hk
  -- the third edge `τ₅` at `w₀`: all its sheets at `A₀` dangle
  obtain ⟨τ₅, hτ₅w, hτ₅2, hτ₅4, hI⟩ := exists_third_edge hw hτ₂w hτ₄w hτ
  have hd5 : ∀ k ∈ A, M₀.graph.IsDanglingEdge ⟨τ₅, Quotient.mk _ k⟩ := by
    intro k hk
    by_contra hnd'
    rcases hF1 τ₅ k hτ₅w hk hnd' with ⟨h', -⟩ | ⟨h', -⟩
    · exact hτ₅2 h'
    · exact hτ₅4 h'
  have hnd2 : ∀ k ∈ A, ¬ M₀.graph.IsDanglingEdge ⟨τ₂, Quotient.mk _ k⟩ := by
    intro k hk
    rcases hcov k hk with h' | h'
    · rw [show (⟨τ₂, Quotient.mk _ k⟩ : Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s)) =
        x₂.val from congrArg (Sigma.mk τ₂) (Quotient.sound ((M₀.edgeRel τ₂).symm h'))]
      exact hn₂.2
    · rw [show (⟨τ₂, Quotient.mk _ k⟩ : Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s)) =
        x₃.val from congrArg (Sigma.mk τ₂) (Quotient.sound ((M₀.edgeRel τ₂).symm h'))]
      exact hn₃.2
  -- class counts
  have hcl4 : ∀ C ⊆ A, C.Nonempty → (Quotient.mk (M₀.edgeRel τ₄) '' C).ncard = 1 := by
    intro C hC ⟨k₀, hk₀⟩
    rw [Set.ncard_eq_one]
    refine ⟨Quotient.mk _ j₄, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨k₀, hk₀, ?_⟩, ?_⟩⟩
    · exact Quotient.sound ((M₀.edgeRel τ₄).symm (hE4A k₀ (hC hk₀)))
    · rintro _ ⟨k, hk, rfl⟩
      exact Quotient.sound ((M₀.edgeRel τ₄).symm (hE4A k (hC hk)))
  have hcl2 : (Quotient.mk (M₀.edgeRel τ₂) '' A).ncard = 2 := by
    have hne : Quotient.mk (M₀.edgeRel τ₂) j₂ ≠ Quotient.mk _ j₃ := fun h' ↦
      hdisj j₃ (Quotient.exact h') ((M₀.edgeRel τ₂).refl j₃)
    rw [← Set.ncard_pair hne]
    congr 1
    ext q
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases hcov k hk with h' | h'
      · exact .inl (Quotient.sound ((M₀.edgeRel τ₂).symm h'))
      · exact .inr (Quotient.sound ((M₀.edgeRel τ₂).symm h'))
    · rintro (rfl | rfl)
      · exact ⟨j₂, hj₂, rfl⟩
      · exact ⟨j₃, hj₃, rfl⟩
  have hcl2' : ∀ i ∈ A, (Quotient.mk (M₀.edgeRel τ₂) ''
      {j | j ∈ A ∧ Quotient.mk (M₀.edgeRel τ₂) i = Quotient.mk _ j}).ncard = 1 := by
    intro i hi
    rw [Set.ncard_eq_one]
    exact ⟨Quotient.mk _ i, Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨i, ⟨hi, rfl⟩, rfl⟩, fun _ ⟨k, hk, hk'⟩ ↦ hk' ▸ hk.2.symm⟩⟩
  have hcl5 : ∀ C ⊆ A, (Quotient.mk (M₀.edgeRel τ₅) '' C).ncard = C.ncard := fun C hC ↦
    ncard_image_mk_of_isDanglingEdge hdng₀ fun k hk ↦ hd5 k (hC hk)
  rcases hs with hs | hs <;> rw [hs]
  · -- `α = φ₀(e₃)`: `U = V = T = {A₀}`
    have hCA : ∀ i : Fin d, {j | j ∈ A ∧ (fun _ : Fin d ↦ ()) i = (fun _ : Fin d ↦ ()) j} = A :=
      fun i ↦ Set.ext fun j ↦ and_iff_left rfl
    have hc : SlotConditions M₀ hwV τ₂ i₀ (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ()) :=
      { tu := fun _ _ _ _ _ ↦ rfl
        tv := fun _ _ _ _ _ ↦ rfl
        conn := fun i hi j hj ↦ .rel _ _ ⟨hi, hj, .inl rfl⟩
        au := fun _ _ _ _ _ ↦ rfl
        bv := fun _ _ _ _ _ _ _ _ ↦ rfl
        rhv := fun i _ ↦ by
          rw [hCA i, finsum_inc_ne_eq (Ne.symm hτ₅4) hτ (Ne.symm hτ₅2) hI,
            Set.Nonempty.image_const ⟨i₀, hi₀⟩, Set.ncard_singleton, hcl4 A le_rfl ⟨i₀, hi₀⟩,
            hcl5 A le_rfl, hw]
          push_cast
          omega }
    refine exists_slot_member L hM h hg hH hτ₂w hc hw hcm₀ hch₀ ?_ ?_ ?_ ?_ ?_
    · rw [Set.Nonempty.image_const ⟨i₀, hi₀⟩, Set.ncard_singleton]
    · refine ⟨i₀, hi₀, ?_⟩
      rw [hCA i₀, Set.Nonempty.image_const ⟨i₀, hi₀⟩, Set.ncard_singleton, hcl2]
    · exact fun _ _ _ ↦ ⟨j₃, hj₃, rfl, hn₃.2⟩
    · exact fun _ _ _ ↦ ⟨j₄, hj₄, rfl, τ₄, hτ₄w, Ne.symm hτ, hn₄.2⟩
    · refine fun i _ ↦ .inl (.inr ⟨j₄, hj₄, rfl, τ₄, hτ₄w, Ne.symm hτ, hn₄.2,
        fun k hk _ e he hne ↦ ?_, fun _ _ _ ↦ .inl rfl⟩)
      by_cases hd : M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩
      · exact .inr hd
      · rcases hF1 e k he hk hd with ⟨h', -⟩ | ⟨h', -⟩
        · exact absurd h' hne
        · exact .inl ⟨h', hE4A k hk⟩
  · -- `α = φ₀(e₄)`: `U = {A₀}`, `V = T = {E₂, E₃}`
    have hI' : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔
        (e = τ₄ ∨ e = τ₂ ∨ e = τ₅) := fun e ↦ by rw [hI]; tauto
    have hc : SlotConditions M₀ hwV τ₄ i₀ (fun _ ↦ ()) (Quotient.mk (M₀.edgeRel τ₂))
        (Quotient.mk (M₀.edgeRel τ₂)) :=
      { tu := fun _ _ _ _ _ ↦ rfl
        tv := fun _ _ _ _ h ↦ h
        conn := fun i hi j hj ↦ .rel _ _ ⟨hi, hj, .inl rfl⟩
        au := fun _ _ _ _ _ ↦ rfl
        bv := fun e he hne i hi j _ hij ↦ by
          rcases (hI e).mp he with rfl | rfl | rfl
          · exact Quotient.sound hij
          · exact absurd rfl hne
          · rw [eq_of_isDanglingEdge hdng₀ (hd5 i hi) hij]
        rhv := fun i hi ↦ by
          have hCA : {j | j ∈ wClass M₀ hwV i₀ ∧
              Quotient.mk (M₀.edgeRel τ₂) i = Quotient.mk _ j} ⊆ A := fun _ hj ↦ hj.1
          rw [finsum_inc_ne_eq (Ne.symm hτ₅2) (Ne.symm hτ) (Ne.symm hτ₅4) hI', hcl2' i hi,
            hcl5 _ hCA, hw]
          push_cast
          omega }
    refine exists_slot_member L hM h hg hH hτ₄w hc hw hcm₀ hch₀ ?_ ?_ ?_ ?_ ?_
    · rw [Set.Nonempty.image_const ⟨i₀, hi₀⟩, Set.ncard_singleton, hcl2]
    · refine ⟨i₀, hi₀, ?_⟩
      have hCA : {j | j ∈ A ∧ (fun _ : Fin d ↦ ()) i₀ = (fun _ : Fin d ↦ ()) j} = A :=
        Set.ext fun j ↦ and_iff_left rfl
      rw [hCA, hcl2, hcl4 A le_rfl ⟨i₀, hi₀⟩]
    · exact fun _ _ _ ↦ ⟨j₄, hj₄, rfl, hn₄.2⟩
    · exact fun i hi _ ↦ ⟨i, hi, rfl, τ₂, hτ₂w, hτ, hnd2 i hi⟩
    · refine fun i hi ↦ .inl (.inr ⟨i, hi, rfl, τ₂, hτ₂w, hτ, hnd2 i hi,
        fun k hk hik e he hne ↦ ?_, fun _ _ h ↦ .inl h⟩)
      rcases (hI e).mp he with rfl | rfl | rfl
      · exact .inl ⟨rfl, Quotient.exact hik⟩
      · exact absurd rfl hne
      · exact .inr (hd5 k hk)

end T3Member

section Nd2Member

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)}

/-- DV19, §6.7, Case {w3-r1-nd2} (E, L3504–3568, Figure 31): the two members. With
`Neigh_nd(A₀) = {e, e'}` above different edges and `|A₀| = |e'| = |e| + 1` (`Nd2.sizes`): for
`α = φ₀(e)` the slot is `U = V = T = {A₀}`; for `α = φ₀(e')` it is `U = {A₀}` and `V = T` the
classes of `∼φ₀(e)` in `A₀` (the class of `e` and a dangling point). -/
theorem Nd2.exists_member (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hnd : M₀.graph.ndDegree A₀.val = 2) (L : M.Labelling m m)
    (e e' : M₀.graph.ndEdges A₀.val) (hee : e ≠ e')
    (hτ : M₀.toDTMorphism.edgeMap e ≠ M₀.toDTMorphism.edgeMap e')
    (hA : M₀.vertexIndex A₀ = M₀.edgeIndex e'.val)
    (hk : M₀.edgeIndex e'.val = M₀.edgeIndex e.val + 1) (s : E(T.contract {t.val}))
    (hs : s = M₀.toDTMorphism.edgeMap e ∨ s = M₀.toDTMorphism.edgeMap e') :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s' | (T.contract {t.val}).Inc s'.val (contractVertex {t.val} u).val} =
          {s} := by
  classical
  have hcmM := hM.isChangeMinimal
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 1 := by
    have hC := h.change_add_degree huv hg hcmM
    rw [hw] at hC
    push_cast at hC
    omega
  have hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ (contractVertex {t.val} u).val →
      M₀.toDTMorphism.IsChangeMinimalAt y := fun y hy ↦
    h.isChangeMinimalAt_of_ne huv hcmM fun h' ↦ hy (congrArg Subtype.val h')
  obtain ⟨⟨x, c⟩, hAm⟩ := A₀
  change x = contractVertex {t.val} u at hA₀
  subst hA₀
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  obtain ⟨⟨⟨τ, c₁⟩, hm₁⟩, hn₁⟩ := e
  obtain ⟨⟨⟨τ', c₂⟩, hm₂⟩, hn₂⟩ := e'
  obtain ⟨j, rfl⟩ := Quotient.exists_rep c₁
  obtain ⟨j', rfl⟩ := Quotient.exists_rep c₂
  change τ ≠ τ' at hτ
  change s = τ ∨ s = τ' at hs
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  set A := wClass M₀ hwV i₀ with hAdef
  obtain ⟨hτw, hE⟩ := mem_wClass_of_graph_inc (i₀ := i₀) (hw := hwV) hn₁.1
  obtain ⟨hτ'w, hE'⟩ := mem_wClass_of_graph_inc (i₀ := i₀) (hw := hwV) hn₂.1
  have hj := hE j ((M₀.edgeRel _).refl j)
  have hj' := hE' j' ((M₀.edgeRel _).refl j')
  have hi₀ : i₀ ∈ A := (M₀.vertexRel _).refl i₀
  set x₁ : E(M₀.graph) := ⟨⟨τ, Quotient.mk _ j⟩, hm₁⟩
  set x₂ : E(M₀.graph) := ⟨⟨τ', Quotient.mk _ j'⟩, hm₂⟩
  have hne : x₁ ≠ x₂ := fun h' ↦ hee (Subtype.ext h')
  have hnd2 : M₀.graph.ndEdges (⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAm⟩ :
      V(M₀.graph)).val = {x₁, x₂} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ (rfl | rfl)
      · exact hn₁
      · exact hn₂
    · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_pair hne]
  have hF1 : ∀ (e : E(T.contract {t.val})) (k : Fin d), (T.contract {t.val}).Inc e.val w →
      k ∈ A → ¬ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ →
      (e = τ ∧ M₀.edgeRel τ j k) ∨ (e = τ' ∧ M₀.edgeRel τ' j' k) := by
    intro e k he hk hnd'
    have hmem : (⟨⟨e, Quotient.mk _ k⟩, M₀.mem_edgeSet_graph' _⟩ : E(M₀.graph)) ∈
        M₀.graph.ndEdges (⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAm⟩ :
          V(M₀.graph)).val := ⟨graph_inc_of_mem_wClass he hk, hnd'⟩
    rw [hnd2] at hmem
    rcases hmem with h' | h'
    all_goals
      obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.mp (congrArg Subtype.val h')
      have h''' := (M₀.edgeRel _).symm (Quotient.exact (eq_of_heq h''))
    · exact .inl ⟨rfl, h'''⟩
    · exact .inr ⟨rfl, h'''⟩
  -- sizes: `|A₀| = |e'| = |e| + 1`, so the class of `e'` is `A₀`
  have kE : M₀.edgeIndex x₁ = {k | M₀.edgeRel τ j k}.ncard := edgeIndex_mk _ _ _
  have kE' : M₀.edgeIndex x₂ = {k | M₀.edgeRel τ' j' k}.ncard := edgeIndex_mk _ _ _
  have kA : M₀.vertexIndex ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAm⟩ = A.ncard :=
    M₀.vertexIndex_mk _ _ hAm
  change M₀.vertexIndex _ = M₀.edgeIndex x₂ at hA
  change M₀.edgeIndex x₂ = M₀.edgeIndex x₁ + 1 at hk
  rw [kA, kE'] at hA
  rw [kE', kE] at hk
  have hE'A : ∀ k ∈ A, M₀.edgeRel τ' j' k := by
    have heq := Set.eq_of_subset_of_ncard_le (s := {k | M₀.edgeRel τ' j' k}) (t := A)
      (fun k hk ↦ hE' k hk) (by omega) (Set.toFinite _)
    intro k hk
    rw [← heq] at hk
    exact hk
  obtain ⟨j₀, hj₀A, hj₀E⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := {k | M₀.edgeRel τ j k}) (t := A) (by omega)
  obtain ⟨τ₅, hτ₅w, hτ₅1, hτ₅2, hI⟩ := exists_third_edge hw hτw hτ'w hτ
  have hd5 : ∀ k ∈ A, M₀.graph.IsDanglingEdge ⟨τ₅, Quotient.mk _ k⟩ := by
    intro k hk
    by_contra hnd'
    rcases hF1 τ₅ k hτ₅w hk hnd' with ⟨h', -⟩ | ⟨h', -⟩
    · exact hτ₅1 h'
    · exact hτ₅2 h'
  -- class counts
  have hcl' : ∀ C ⊆ A, C.Nonempty → (Quotient.mk (M₀.edgeRel τ') '' C).ncard = 1 := by
    intro C hC ⟨k₀, hk₀⟩
    rw [Set.ncard_eq_one]
    refine ⟨Quotient.mk _ j', Set.eq_singleton_iff_unique_mem.mpr ⟨⟨k₀, hk₀, ?_⟩, ?_⟩⟩
    · exact Quotient.sound ((M₀.edgeRel τ').symm (hE'A k₀ (hC hk₀)))
    · rintro _ ⟨k, hk, rfl⟩
      exact Quotient.sound ((M₀.edgeRel τ').symm (hE'A k (hC hk)))
  have hcl2 : 2 ≤ (Quotient.mk (M₀.edgeRel τ) '' A).ncard := by
    have hne' : Quotient.mk (M₀.edgeRel τ) j ≠ Quotient.mk _ j₀ := fun h' ↦ hj₀E (Quotient.exact h')
    rw [← Set.ncard_pair hne']
    exact Set.ncard_le_ncard (by
      rintro _ (rfl | rfl)
      · exact ⟨j, hj, rfl⟩
      · exact ⟨j₀, hj₀A, rfl⟩) (Set.toFinite _)
  have hcl2' : ∀ i ∈ A, (Quotient.mk (M₀.edgeRel τ) ''
      {k | k ∈ A ∧ Quotient.mk (M₀.edgeRel τ) i = Quotient.mk _ k}).ncard = 1 := by
    intro i hi
    rw [Set.ncard_eq_one]
    exact ⟨Quotient.mk _ i, Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨i, ⟨hi, rfl⟩, rfl⟩, fun _ ⟨k, hk, hk'⟩ ↦ hk' ▸ hk.2.symm⟩⟩
  have hcl5 : ∀ C ⊆ A, (Quotient.mk (M₀.edgeRel τ₅) '' C).ncard = C.ncard := fun C hC ↦
    ncard_image_mk_of_isDanglingEdge hdng₀ fun k hk ↦ hd5 k (hC hk)
  rcases hs with hs | hs <;> rw [hs]
  · -- `α = φ₀(e)`: `U = V = T = {A₀}`
    have hCA : ∀ i : Fin d, {k | k ∈ A ∧ (fun _ : Fin d ↦ ()) i = (fun _ : Fin d ↦ ()) k} = A :=
      fun i ↦ Set.ext fun k ↦ and_iff_left rfl
    have hc : SlotConditions M₀ hwV τ i₀ (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ()) :=
      { tu := fun _ _ _ _ _ ↦ rfl
        tv := fun _ _ _ _ _ ↦ rfl
        conn := fun i hi k hk ↦ .rel _ _ ⟨hi, hk, .inl rfl⟩
        au := fun _ _ _ _ _ ↦ rfl
        bv := fun _ _ _ _ _ _ _ _ ↦ rfl
        rhv := fun i _ ↦ by
          rw [hCA i, finsum_inc_ne_eq (Ne.symm hτ₅2) hτ (Ne.symm hτ₅1) hI,
            Set.Nonempty.image_const ⟨i₀, hi₀⟩, Set.ncard_singleton, hcl' A le_rfl ⟨i₀, hi₀⟩,
            hcl5 A le_rfl, hw]
          push_cast
          omega }
    refine exists_slot_member L hM h hg hH hτw hc hw hcm₀ hch₀ ?_ ?_ ?_ ?_ ?_
    · rw [Set.Nonempty.image_const ⟨i₀, hi₀⟩, Set.ncard_singleton]
    · refine ⟨i₀, hi₀, ?_⟩
      rw [hCA i₀, Set.Nonempty.image_const ⟨i₀, hi₀⟩, Set.ncard_singleton]
      omega
    · exact fun _ _ _ ↦ ⟨j, hj, rfl, hn₁.2⟩
    · exact fun _ _ _ ↦ ⟨j', hj', rfl, τ', hτ'w, Ne.symm hτ, hn₂.2⟩
    · refine fun i _ ↦ .inl (.inr ⟨j', hj', rfl, τ', hτ'w, Ne.symm hτ, hn₂.2,
        fun k hk _ e he hne ↦ ?_, fun _ _ _ ↦ .inl rfl⟩)
      by_cases hd : M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩
      · exact .inr hd
      · rcases hF1 e k he hk hd with ⟨h', -⟩ | ⟨h', -⟩
        · exact absurd h' hne
        · exact .inl ⟨h', hE'A k hk⟩
  · -- `α = φ₀(e')`: `U = {A₀}`, `V = T` the classes of `∼φ₀(e)`
    have hI' : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔
        (e = τ' ∨ e = τ ∨ e = τ₅) := fun e ↦ by rw [hI]; tauto
    have hc : SlotConditions M₀ hwV τ' i₀ (fun _ ↦ ()) (Quotient.mk (M₀.edgeRel τ))
        (Quotient.mk (M₀.edgeRel τ)) :=
      { tu := fun _ _ _ _ _ ↦ rfl
        tv := fun _ _ _ _ h ↦ h
        conn := fun i hi k hk ↦ .rel _ _ ⟨hi, hk, .inl rfl⟩
        au := fun _ _ _ _ _ ↦ rfl
        bv := fun e he hne i hi k _ hik ↦ by
          rcases (hI e).mp he with rfl | rfl | rfl
          · exact Quotient.sound hik
          · exact absurd rfl hne
          · rw [eq_of_isDanglingEdge hdng₀ (hd5 i hi) hik]
        rhv := fun i hi ↦ by
          have hCA : {k | k ∈ wClass M₀ hwV i₀ ∧
              Quotient.mk (M₀.edgeRel τ) i = Quotient.mk _ k} ⊆ A := fun _ hk ↦ hk.1
          rw [finsum_inc_ne_eq (Ne.symm hτ₅1) (Ne.symm hτ) (Ne.symm hτ₅2) hI', hcl2' i hi,
            hcl5 _ hCA, hw]
          push_cast
          omega }
    -- a class of `∼φ₀(e)` in `A₀` with two points is that of `e`, so non-dangling
    have hcls : ∀ i ∈ A, 2 ≤ {k | k ∈ A ∧ Quotient.mk (M₀.edgeRel τ) i = Quotient.mk _ k}.ncard →
        ¬ M₀.graph.IsDanglingEdge ⟨τ, Quotient.mk _ i⟩ := fun i _ h2 ↦
      not_isDanglingEdge_of_two_le hdng₀ τ i (h2.trans (Set.ncard_le_ncard
        (fun k hk ↦ Quotient.exact hk.2) (Set.toFinite _)))
    refine exists_slot_member L hM h hg hH hτ'w hc hw hcm₀ hch₀ ?_ ?_ ?_ ?_ ?_
    · rw [Set.Nonempty.image_const ⟨i₀, hi₀⟩, Set.ncard_singleton]
      omega
    · refine ⟨i₀, hi₀, ?_⟩
      have hCA : {k | k ∈ A ∧ (fun _ : Fin d ↦ ()) i₀ = (fun _ : Fin d ↦ ()) k} = A :=
        Set.ext fun k ↦ and_iff_left rfl
      rw [hCA, hcl' A le_rfl ⟨i₀, hi₀⟩]
      omega
    · exact fun _ _ _ ↦ ⟨j', hj', rfl, hn₂.2⟩
    · exact fun i hi h2 ↦ ⟨i, hi, rfl, τ, hτw, hτ, hcls i hi h2⟩
    · intro i hi
      by_cases hndi : M₀.graph.IsDanglingEdge ⟨τ, Quotient.mk _ i⟩
      · refine .inr ⟨.inr fun k hk hik ↦ ⟨hik, fun e he hne ↦ ?_⟩, ?_⟩
        · rcases (hI e).mp he with rfl | rfl | rfl
          · rwa [← show (⟨e, Quotient.mk _ i⟩ : Σ s : E(T.contract {t.val}),
              Quotient (M₀.edgeRel s)) = ⟨e, Quotient.mk _ k⟩ from congrArg (Sigma.mk e) hik]
          · exact absurd rfl hne
          · exact hd5 k hk
        · have h1 : 1 ≤ {k | k ∈ A ∧ Quotient.mk (M₀.edgeRel τ) i = Quotient.mk _ k}.ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, hi, rfl⟩
          have h2 : ¬ 2 ≤ {k | k ∈ A ∧ Quotient.mk (M₀.edgeRel τ) i = Quotient.mk _ k}.ncard :=
            fun h2 ↦ hcls i hi h2 hndi
          change {k | k ∈ A ∧ Quotient.mk (M₀.edgeRel τ) i = Quotient.mk _ k}.ncard = 1
          omega
      · refine .inl (.inr ⟨i, hi, rfl, τ, hτw, hτ, hndi, fun k hk hik e he hne ↦ ?_,
          fun _ _ h ↦ .inl h⟩)
        rcases (hI e).mp he with rfl | rfl | rfl
        · exact .inl ⟨rfl, Quotient.exact hik⟩
        · exact absurd rfl hne
        · exact .inr (hd5 k hk)

end Nd2Member

end W3

section T2Counts

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} [T₀.Loopless]

/-- The classes of `∼e` in `C`: one class `E ⊆ C` and dangling points elsewhere. -/
theorem ncard_image_mk_of_class (hdng₀ : M₀.toDTMorphism.DanglingNoGlue) {e : E(T₀)}
    {C : Set (Fin d)} {j : Fin d} (hE : ∀ k, M₀.edgeRel e j k → k ∈ C)
    (hd : ∀ k ∈ C, ¬ M₀.edgeRel e j k → M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩) :
    (Quotient.mk (M₀.edgeRel e) '' C).ncard = (C \ {k | M₀.edgeRel e j k}).ncard + 1 := by
  classical
  have hC : Quotient.mk (M₀.edgeRel e) '' C =
      insert (Quotient.mk _ j) (Quotient.mk (M₀.edgeRel e) '' (C \ {k | M₀.edgeRel e j k})) := by
    ext q
    constructor
    · rintro ⟨k, hk, rfl⟩
      by_cases hjk : M₀.edgeRel e j k
      · exact .inl (Quotient.sound ((M₀.edgeRel e).symm hjk))
      · exact .inr ⟨k, ⟨hk, hjk⟩, rfl⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨j, hE j ((M₀.edgeRel e).refl j), rfl⟩
      · exact ⟨k, hk.1, rfl⟩
  have hnot : Quotient.mk (M₀.edgeRel e) j ∉
      Quotient.mk (M₀.edgeRel e) '' (C \ {k | M₀.edgeRel e j k}) := by
    rintro ⟨k, hk, hkj⟩
    exact hk.2 ((M₀.edgeRel e).symm (Quotient.exact hkj))
  rw [hC, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
    ncard_image_mk_of_isDanglingEdge hdng₀
      fun k (hk : k ∈ C \ {k | M₀.edgeRel e j k}) ↦ hd k hk.1 hk.2]

omit [T₀.Loopless] in
/-- The labels `none` on `X` and `some i` elsewhere: on `C ⊇ X` (nonempty) they take
`|C \ X| + 1` values. -/
theorem ncard_image_optionLabel {C X : Set (Fin d)} [DecidablePred (· ∈ X)] (hXC : X ⊆ C)
    (hX : X.Nonempty) :
    ((fun i ↦ if i ∈ X then none else some i) '' C).ncard = (C \ X).ncard + 1 := by
  classical
  have hC : (fun i ↦ if i ∈ X then none else some i) '' C = insert none (some '' (C \ X)) := by
    ext q
    constructor
    · rintro ⟨k, hk, rfl⟩
      by_cases hkX : k ∈ X
      · simp [hkX]
      · simp only [hkX, Set.mem_insert_iff, reduceCtorEq, false_or, ite_false]
        exact ⟨k, ⟨hk, hkX⟩, rfl⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · obtain ⟨k, hk⟩ := hX
        exact ⟨k, hXC hk, by simp [hk]⟩
      · exact ⟨k, hk.1, by simp [hk.2]⟩
  rw [hC, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Option.some_injective _)]

/-- An isomorphism of gluing datums carries the non-dangling edges at `A` onto those at `f(A)`. -/
theorem Iso.ndEdges_vertexEquiv {α' β' : Type*} {T : Graph α β} {T' : Graph α' β'}
    {M : GluingDatum T d} {M' : GluingDatum T' d} (f : M.Iso M') (A : V(M.graph)) :
    M'.graph.ndEdges (f.toGraphIso.vertexEquiv A).val =
      f.toGraphIso.edgeEquiv '' M.graph.ndEdges A.val := by
  have : Finite V(T) := M.finite_vertexSet.to_subtype
  have : Finite V(M.graph) := by rw [vertexSet_graph]; infer_instance
  ext x
  obtain ⟨e, rfl⟩ := f.toGraphIso.edgeEquiv.surjective x
  rw [Set.mem_image_equiv]
  simp only [Equiv.symm_apply_apply]
  exact and_congr (f.toGraphIso.map_inc_iff e A)
    (not_congr (f.toGraphIso.isDanglingEdge_edgeEquiv_iff M.connected_graph e))

end T2Counts

namespace W3

section T2Slots

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ M₁ : GluingDatum (T.contract {t.val}) d} {w : Quot (T.ContractLink {t.val})}
  {hw : w ∈ V(T.contract {t.val})} {i₀ : Fin d}

/-- DV19, §6.7, Case {w3-r1-nd3-t2}, Position II.a (Figure 28): in a copy `M₁ ≅ M₀` with the local
structure of the case at `A₀ = [w₀, i₀]` (the three edges `τ_a, τ_b, τ_c` at `w₀`, the non-dangling
classes `E_x = [τ_x, j_x]`, `|E_a| + |E_b| + |E_c| = 2|A₀|`) and a point `j ∈ A₀ \ E_a`, the slot
`U = T = {E_a ∪ {j}}` + points, `V = {A₀}` gives a member with side `{τ_a}` whose picture has an
edge of size `|E_a| + 1`. -/
theorem T2.slot_IIa (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (φ : M₀.Iso M₁) (hφ : ∀ s, φ.tree.edgeEquiv s = s) (A₀ : V(M₀.graph))
    (hφA : φ.graphVertex A₀.val = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (hw3 : (T.contract {t.val}).degree w = 3)
    (hcm₁ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₁.toDTMorphism.IsChangeMinimalAt y)
    (hch₁ : M₁.toDTMorphism.change ⟨w, hw⟩ = 1) (hdng₁ : M₁.toDTMorphism.DanglingNoGlue)
    {τa τb τc : E(T.contract {t.val})} (hab : τa ≠ τb) (hac : τa ≠ τc) (hbc : τb ≠ τc)
    (hI : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔
      (e = τa ∨ e = τb ∨ e = τc))
    {ja jb jc : Fin d} (hja : ja ∈ wClass M₁ hw i₀) (hjb : jb ∈ wClass M₁ hw i₀)
    (hjc : jc ∈ wClass M₁ hw i₀) (hnda : ¬ M₁.graph.IsDanglingEdge ⟨τa, Quotient.mk _ ja⟩)
    (hndb : ¬ M₁.graph.IsDanglingEdge ⟨τb, Quotient.mk _ jb⟩)
    (hF1 : ∀ (e : E(T.contract {t.val})) (k : Fin d), (T.contract {t.val}).Inc e.val w →
      k ∈ wClass M₁ hw i₀ → ¬ M₁.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ →
      (e = τa ∧ M₁.edgeRel τa ja k) ∨ (e = τb ∧ M₁.edgeRel τb jb k) ∨
        (e = τc ∧ M₁.edgeRel τc jc k))
    (hsum : {k | M₁.edgeRel τa ja k}.ncard + {k | M₁.edgeRel τb jb k}.ncard +
      {k | M₁.edgeRel τc jc k}.ncard = 2 * (wClass M₁ hw i₀).ncard)
    {j : Fin d} (hj : j ∈ wClass M₁ hw i₀) (hjE : ¬ M₁.edgeRel τa ja j) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {τa} ∧
        ∀ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P →
          ∃ l, ({k | M₁.edgeRel τa ja k}.ncard + 1, l) ∈ P.edgeData := by
  classical
  set A := wClass M₁ hw i₀ with hAdef
  have hτaw : (T.contract {t.val}).Inc τa.val w := (hI τa).mpr (.inl rfl)
  have hτbw : (T.contract {t.val}).Inc τb.val w := (hI τb).mpr (.inr (.inl rfl))
  have hτcw : (T.contract {t.val}).Inc τc.val w := (hI τc).mpr (.inr (.inr rfl))
  have hsub : ∀ (e : E(T.contract {t.val})), (T.contract {t.val}).Inc e.val w →
      ∀ {j' k : Fin d}, j' ∈ A → M₁.edgeRel e j' k → k ∈ A := fun e he _ _ hj' h ↦
    (mem_wClass_iff_of_rel (M₁.refinement ⟨w, hw⟩ e he h)).mp hj'
  have hda : ∀ k ∈ A, ¬ M₁.edgeRel τa ja k → M₁.graph.IsDanglingEdge ⟨τa, Quotient.mk _ k⟩ := by
    intro k hk hjk
    by_contra hnd
    rcases hF1 τa k hτaw hk hnd with ⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩
    · exact hjk h'
    · exact hab h'
    · exact hac h'
  have hdb : ∀ k ∈ A, ¬ M₁.edgeRel τb jb k → M₁.graph.IsDanglingEdge ⟨τb, Quotient.mk _ k⟩ := by
    intro k hk hjk
    by_contra hnd
    rcases hF1 τb k hτbw hk hnd with ⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩
    · exact hab h'.symm
    · exact hjk h'
    · exact hbc h'
  have hdc : ∀ k ∈ A, ¬ M₁.edgeRel τc jc k → M₁.graph.IsDanglingEdge ⟨τc, Quotient.mk _ k⟩ := by
    intro k hk hjk
    by_contra hnd
    rcases hF1 τc k hτcw hk hnd with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩
    · exact hac h'.symm
    · exact hbc h'.symm
    · exact hjk h'
  -- the slot: `U = T = {E_a ∪ {j}}` and points, `V = {A₀}`
  set X : Set (Fin d) := insert j {k | M₁.edgeRel τa ja k} with hXdef
  have hXA : X ⊆ A := by
    rintro k (rfl | hk)
    · exact hj
    · exact hsub τa hτaw hja hk
  have hXcard : X.ncard = {k | M₁.edgeRel τa ja k}.ncard + 1 :=
    Set.ncard_insert_of_notMem hjE (Set.toFinite _)
  set gU : Fin d → Option (Fin d) := fun i ↦ if i ∈ X then none else some i with hgU
  have hgU_iff : ∀ i k, gU i = gU k ↔ (i ∈ X ∧ k ∈ X) ∨ (i ∉ X ∧ k ∉ X ∧ i = k) := by
    intro i k
    by_cases hi : i ∈ X <;> by_cases hk : k ∈ X <;> simp [hgU, hi, hk]
  have hgUA : ∀ C, X ⊆ C → (gU '' C).ncard = (C \ X).ncard + 1 := fun C hC ↦
    ncard_image_optionLabel hC ⟨j, .inl rfl⟩
  have hCA : ∀ i : Fin d, {k | k ∈ A ∧ (fun _ : Fin d ↦ ()) i = (fun _ : Fin d ↦ ()) k} = A :=
    fun i ↦ Set.ext fun k ↦ and_iff_left rfl
  have hc : SlotConditions M₁ hw τa i₀ gU (fun _ ↦ ()) gU :=
    { tu := fun _ _ _ _ h ↦ h
      tv := fun _ _ _ _ _ ↦ rfl
      conn := fun i hi k hk ↦ .rel _ _ ⟨hi, hk, .inr rfl⟩
      au := fun i hi k hk hik ↦ by
        by_cases hiE : M₁.edgeRel τa ja i
        · exact (hgU_iff i k).mpr (.inl ⟨.inr hiE, .inr ((M₁.edgeRel τa).trans hiE hik)⟩)
        · rw [eq_of_isDanglingEdge hdng₁ (hda i hi hiE) hik]
      bv := fun _ _ _ _ _ _ _ _ ↦ rfl
      rhv := fun i _ ↦ by
        rw [hCA i, finsum_inc_ne_eq hbc hab hac hI, hgUA A hXA,
          ncard_image_mk_of_class hdng₁ (fun k hk ↦ hsub τb hτbw hjb hk) hdb,
          ncard_image_mk_of_class hdng₁ (fun k hk ↦ hsub τc hτcw hjc hk) hdc, hw3]
        have h1 := Set.ncard_sdiff_add_ncard_of_subset hXA
        have h2 := Set.ncard_sdiff_add_ncard_of_subset (s := {k | M₁.edgeRel τb jb k}) (t := A)
          fun k hk ↦ hsub τb hτbw hjb hk
        have h3 := Set.ncard_sdiff_add_ncard_of_subset (s := {k | M₁.edgeRel τc jc k}) (t := A)
          fun k hk ↦ hsub τc hτcw hjc hk
        push_cast
        omega }
  have hgen' := genus_slot hτaw hc (by
    rw [Set.Nonempty.image_const ⟨i₀, (M₁.vertexRel _).refl i₀⟩, Set.ncard_singleton])
  -- the class of `ja` under `∼u` (and `∼t₁`) is `X`
  have hXcl : ∀ i ∈ X, {k | k ∈ A ∧ gU i = gU k} = X := fun i hi ↦ Set.ext fun k ↦
    ⟨fun hk ↦ (((hgU_iff i k).mp hk.2).resolve_right fun h' ↦ h'.1 hi).2,
      fun hk ↦ ⟨hXA hk, (hgU_iff i k).mpr (.inl ⟨hi, hk⟩)⟩⟩
  have hsgl : ∀ i ∈ A, i ∉ X → {k | k ∈ A ∧ gU i = gU k} = {i} := fun i hi hiX ↦ Set.ext fun k ↦
    ⟨fun hk ↦ (((hgU_iff i k).mp hk.2).resolve_left fun h' ↦ hiX h'.1).2.2.symm,
      fun hk ↦ by rw [hk]; exact ⟨hi, rfl⟩⟩
  have hlive : ∀ i ∈ X, SlotLiveT M₁ hw τa i₀ gU (fun _ ↦ ()) gU i := fun i hi ↦
    .inl ⟨ja, hja, (hgU_iff i ja).mpr (.inl ⟨hi, .inr ((M₁.edgeRel τa).refl ja)⟩), hnda,
      fun k hk hik ↦ by
        rcases ((hgU_iff i k).mp hik).resolve_right (fun h' ↦ h'.1 hi) with ⟨-, rfl | hkE⟩
        · exact .inr (hda _ hj hjE)
        · exact .inl hkE,
      fun _ _ h' ↦ .inl h'⟩
  have : Fintype E((T.contract {t.val}).regrow w {τa.val}) :=
    @Fintype.ofFinite _ (finite_edgeSet_regrow (S := {τa.val}) M₁ hw).to_subtype
  have hP := isPossiblyFullDim_slot L hM h hg hH φ hτaw hc hw3 hcm₁ hch₁
    (by rw [Set.Nonempty.image_const ⟨i₀, (M₁.vertexRel _).refl i₀⟩, Set.ncard_singleton])
    ⟨j, hj, by
      have hgX : gU '' X = {none} := by
        ext q
        constructor
        · rintro ⟨k, hk, rfl⟩
          simp [hgU, hk]
        · rintro rfl
          have hjX : j ∈ X := Set.mem_insert j _
          exact ⟨j, hjX, by simp [hgU, hjX]⟩
      have hXE : X \ {k | M₁.edgeRel τa ja k} = {j} := by
        ext k
        constructor
        · rintro ⟨rfl | hk, hk'⟩
          · rfl
          · exact absurd hk hk'
        · rintro rfl
          exact ⟨Set.mem_insert _ _, hjE⟩
      rw [hXcl j (Set.mem_insert j _), hgX, Set.ncard_singleton,
        ncard_image_mk_of_class hdng₁ (fun k hk ↦ Set.mem_insert_of_mem _ hk)
          fun k hk hk' ↦ hda k (hXA hk) hk', hXE, Set.ncard_singleton]⟩
    (fun i hi h2 ↦ by
      by_cases hiX : i ∈ X
      · exact ⟨ja, hja, (hgU_iff i ja).mpr (.inl ⟨hiX, .inr ((M₁.edgeRel τa).refl ja)⟩), hnda⟩
      · rw [hsgl i hi hiX, Set.ncard_singleton] at h2
        omega)
    (fun _ _ _ ↦ ⟨jb, hjb, rfl, τb, hτbw, Ne.symm hab, hndb⟩)
    (fun i hi ↦ by
      by_cases hiX : i ∈ X
      · exact .inl (hlive i hiX)
      · refine .inr ⟨.inl fun k _ hik ↦ ⟨hik, ?_⟩, by rw [hsgl i hi hiX, Set.ncard_singleton]⟩
        obtain rfl := (((hgU_iff i k).mp hik).resolve_left fun h' ↦ hiX h'.1).2.2
        exact hda i hi fun h' ↦ hiX (Set.mem_insert_of_mem _ h'))
  obtain ⟨hIn, hVia⟩ := CompatibleMember.regrowVia_spec L hM h hg hH φ _ hP
  refine ⟨CompatibleMember.regrowVia L hM h hg hH φ _ hP, φ.trans (isoRegrowLimit hw),
    ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, hIn, hVia, regrow_inc_none.mpr ⟨hw, .inl rfl⟩,
    ?_, ?_⟩
  · ext s
    rw [Set.mem_inter_iff, side_regrowVia_some L hM h hg hH φ hφ, Set.mem_singleton_iff]
    refine ⟨fun h' ↦ Subtype.ext h'.1.2, fun h' ↦ ?_⟩
    rw [h']
    exact ⟨⟨hτaw, rfl⟩, hτaw⟩
  · intro P hP'
    have hA' : ((φ.trans (isoRegrowLimit hw)).toGraphIso.vertexEquiv A₀).val =
        ⟨(isoRegrowLimit (M₀ := M₁) (S := {τa.val}) hw).tree.vertexEquiv ⟨w, hw⟩,
          Quotient.mk _ i₀⟩ := by
      rw [Iso.toGraphIso_vertexEquiv_apply, Iso.graphVertex_trans, hφA]
      rfl
    set y : E((regrowDatum (slotRegrowSetoids gU (fun _ ↦ ()) gU hτaw hc)).graph) :=
      ⟨⟨regrowNewEdge _ hw, Quotient.mk _ ja⟩, mem_edgeSet_graph' _ _⟩
    have hy := (mem_edgesAboveInto_regrowVia_iff L hM h hg hH φ _ hP _ hA' y).mpr
      ⟨rfl, ja, rfl, hja⟩
    have hnd := (SlotLiveT.spec hτaw hc hgen' hja (hlive ja (Set.mem_insert_of_mem _
      ((M₁.edgeRel τa).refl ja)))).1
    obtain ⟨l, hl⟩ := hP'.exists_mem_edgeData hy hnd
    refine ⟨l, ?_⟩
    have hidx : (regrowDatum (slotRegrowSetoids gU (fun _ ↦ ()) gU hτaw hc)).edgeIndex y =
        {k | M₁.edgeRel τa ja k}.ncard + 1 := by
      rw [edgeIndex_mk, ← hXcard, ← hXcl ja (Set.mem_insert_of_mem _ ((M₁.edgeRel τa).refl ja))]
      exact congrArg Set.ncard (Set.ext fun k ↦ slot_rt_iff hτaw hc hja)
    change ((regrowDatum (slotRegrowSetoids gU (fun _ ↦ ()) gU hτaw hc)).edgeIndex y, l) ∈
      P.edgeData at hl
    rwa [hidx] at hl

/-- DV19, §6.7, Case {w3-r1-nd3-t2}, Position II.b (Figure 28): in a copy `M₁ ≅ M₀` with the local
structure of the case at `A₀ = [w₀, i₀]` and a point `j ∈ E_a \ (E_b ∪ E_c)`, the slot
`U = {E_a}` + points, `V = {A₀ \ {j}, {j}}`, `T = {E_a \ {j}, {j}}` + points gives a member with
side `{τ_a}` whose picture has one edge, of size `|E_a| - 1`. -/
theorem T2.slot_IIb (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (φ : M₀.Iso M₁) (hφ : ∀ s, φ.tree.edgeEquiv s = s) (A₀ : V(M₀.graph))
    (hφA : φ.graphVertex A₀.val = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (hw3 : (T.contract {t.val}).degree w = 3)
    (hcm₁ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₁.toDTMorphism.IsChangeMinimalAt y)
    (hch₁ : M₁.toDTMorphism.change ⟨w, hw⟩ = 1) (hdng₁ : M₁.toDTMorphism.DanglingNoGlue)
    {τa τb τc : E(T.contract {t.val})} (hab : τa ≠ τb) (hac : τa ≠ τc) (hbc : τb ≠ τc)
    (hI : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔
      (e = τa ∨ e = τb ∨ e = τc))
    {ja jb jc : Fin d} (hja : ja ∈ wClass M₁ hw i₀) (hjb : jb ∈ wClass M₁ hw i₀)
    (hjc : jc ∈ wClass M₁ hw i₀) (hnda : ¬ M₁.graph.IsDanglingEdge ⟨τa, Quotient.mk _ ja⟩)
    (hndb : ¬ M₁.graph.IsDanglingEdge ⟨τb, Quotient.mk _ jb⟩)
    (hF1 : ∀ (e : E(T.contract {t.val})) (k : Fin d), (T.contract {t.val}).Inc e.val w →
      k ∈ wClass M₁ hw i₀ → ¬ M₁.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ →
      (e = τa ∧ M₁.edgeRel τa ja k) ∨ (e = τb ∧ M₁.edgeRel τb jb k) ∨
        (e = τc ∧ M₁.edgeRel τc jc k))
    (hsum : {k | M₁.edgeRel τa ja k}.ncard + {k | M₁.edgeRel τb jb k}.ncard +
      {k | M₁.edgeRel τc jc k}.ncard = 2 * (wClass M₁ hw i₀).ncard)
    {j : Fin d} (hjEa : M₁.edgeRel τa ja j) (hjEb : ¬ M₁.edgeRel τb jb j)
    (hjEc : ¬ M₁.edgeRel τc jc j) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {τa} ∧
        ∀ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P →
          (∃ l, ({k | M₁.edgeRel τa ja k}.ncard - 1, l) ∈ P.edgeData) ∧ P.length ≤ 1 := by
  classical
  set A := wClass M₁ hw i₀ with hAdef
  have hτaw : (T.contract {t.val}).Inc τa.val w := (hI τa).mpr (.inl rfl)
  have hτbw : (T.contract {t.val}).Inc τb.val w := (hI τb).mpr (.inr (.inl rfl))
  have hτcw : (T.contract {t.val}).Inc τc.val w := (hI τc).mpr (.inr (.inr rfl))
  have hsub : ∀ (e : E(T.contract {t.val})), (T.contract {t.val}).Inc e.val w →
      ∀ {j' k : Fin d}, j' ∈ A → M₁.edgeRel e j' k → k ∈ A := fun e he _ _ hj' h ↦
    (mem_wClass_iff_of_rel (M₁.refinement ⟨w, hw⟩ e he h)).mp hj'
  have hda : ∀ k ∈ A, ¬ M₁.edgeRel τa ja k → M₁.graph.IsDanglingEdge ⟨τa, Quotient.mk _ k⟩ := by
    intro k hk hjk
    by_contra hnd
    rcases hF1 τa k hτaw hk hnd with ⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩
    · exact hjk h'
    · exact hab h'
    · exact hac h'
  have hdb : ∀ k ∈ A, ¬ M₁.edgeRel τb jb k → M₁.graph.IsDanglingEdge ⟨τb, Quotient.mk _ k⟩ := by
    intro k hk hjk
    by_contra hnd
    rcases hF1 τb k hτbw hk hnd with ⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩
    · exact hab h'.symm
    · exact hjk h'
    · exact hbc h'
  have hdc : ∀ k ∈ A, ¬ M₁.edgeRel τc jc k → M₁.graph.IsDanglingEdge ⟨τc, Quotient.mk _ k⟩ := by
    intro k hk hjk
    by_contra hnd
    rcases hF1 τc k hτcw hk hnd with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩
    · exact hac h'.symm
    · exact hbc h'.symm
    · exact hjk h'
  have hj : j ∈ A := hsub τa hτaw hja hjEa
  set X : Set (Fin d) := {k | M₁.edgeRel τa ja k} with hXdef
  have hXA : X ⊆ A := fun k hk ↦ hsub τa hτaw hja hk
  have hjX : j ∈ X := hjEa
  set Y : Set (Fin d) := X \ {j} with hYdef
  have hYX : Y ⊆ X := Set.sdiff_subset
  have hYA : Y ⊆ A := hYX.trans hXA
  -- sizes: `|E_b|, |E_c| < |A₀|` (they miss `j`), so `|E_a| ≥ 2` and `Y ≠ ∅`
  have hEbA : {k | M₁.edgeRel τb jb k} ⊆ A := fun k hk ↦ hsub τb hτbw hjb hk
  have hEcA : {k | M₁.edgeRel τc jc k} ⊆ A := fun k hk ↦ hsub τc hτcw hjc hk
  have hb1 := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hEbA, fun h' ↦
    hjEb (show j ∈ {k | M₁.edgeRel τb jb k} from h' ▸ hj)⟩) (Set.toFinite _)
  have hc1 := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hEcA, fun h' ↦
    hjEc (show j ∈ {k | M₁.edgeRel τc jc k} from h' ▸ hj)⟩) (Set.toFinite _)
  have hYcard : Y.ncard + 1 = X.ncard := by
    rw [hYdef, Set.ncard_sdiff_singleton_of_mem hjX]
    have : 0 < X.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨j, hjX⟩
    omega
  obtain ⟨ja', hja'⟩ : Y.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    omega
  have hja'X : ja' ∈ X := hYX hja'
  have hja'j : ja' ≠ j := hja'.2
  set gU : Fin d → Option (Fin d) := fun i ↦ if i ∈ X then none else some i with hgU
  set gT : Fin d → Option (Fin d) := fun i ↦ if i ∈ Y then none else some i with hgT
  set gV : Fin d → Bool := fun i ↦ decide (i = j) with hgV
  have hgU_iff : ∀ i k, gU i = gU k ↔ (i ∈ X ∧ k ∈ X) ∨ (i ∉ X ∧ k ∉ X ∧ i = k) := by
    intro i k
    by_cases hi : i ∈ X <;> by_cases hk : k ∈ X <;> simp [hgU, hi, hk]
  have hgT_iff : ∀ i k, gT i = gT k ↔ (i ∈ Y ∧ k ∈ Y) ∨ (i ∉ Y ∧ k ∉ Y ∧ i = k) := by
    intro i k
    by_cases hi : i ∈ Y <;> by_cases hk : k ∈ Y <;> simp [hgT, hi, hk]
  have hgV_iff : ∀ i k, gV i = gV k ↔ (i = j ↔ k = j) := by
    intro i k
    simp only [hgV]
    by_cases hi : i = j <;> by_cases hk : k = j <;> simp [hi, hk]
  -- `j` sees only dangling edges above `τ_b`, `τ_c`
  have hdj : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w → e ≠ τa →
      M₁.graph.IsDanglingEdge ⟨e, Quotient.mk _ j⟩ := by
    intro e he hne
    rcases (hI e).mp he with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hdb j hj hjEb
    · exact hdc j hj hjEc
  have hgTC : ∀ C, Y ⊆ C → (gT '' C).ncard = (C \ Y).ncard + 1 := fun C hC ↦
    ncard_image_optionLabel hC ⟨ja', hja'⟩
  have hgUC : ∀ C, X ⊆ C → (gU '' C).ncard = (C \ X).ncard + 1 := fun C hC ↦
    ncard_image_optionLabel hC ⟨j, hjX⟩
  have hAj : (A \ {j}).ncard + 1 = A.ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hj]
    have : 0 < A.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨j, hj⟩
    omega
  have hc : SlotConditions M₁ hw τa i₀ gU gV gT :=
    { tu := fun i _ k _ h' ↦ by
        rcases (hgT_iff i k).mp h' with ⟨hi, hk⟩ | ⟨-, -, rfl⟩
        · exact (hgU_iff i k).mpr (.inl ⟨hYX hi, hYX hk⟩)
        · rfl
      tv := fun i _ k _ h' ↦ by
        rcases (hgT_iff i k).mp h' with ⟨hi, hk⟩ | ⟨-, -, rfl⟩
        · exact (hgV_iff i k).mpr ⟨fun h'' ↦ absurd h'' hi.2, fun h'' ↦ absurd h'' hk.2⟩
        · rfl
      conn := fun i hi k hk ↦ by
        have hV : ∀ a ∈ A, ∀ b ∈ A, a ≠ j → b ≠ j → Relation.EqvGen
            (fun a b ↦ a ∈ A ∧ b ∈ A ∧ (gU a = gU b ∨ gV a = gV b)) a b :=
          fun a ha b hb haj hbj ↦ .rel _ _ ⟨ha, hb, .inr ((hgV_iff a b).mpr
            ⟨fun h'' ↦ absurd h'' haj, fun h'' ↦ absurd h'' hbj⟩)⟩
        have hjU : Relation.EqvGen
            (fun a b ↦ a ∈ A ∧ b ∈ A ∧ (gU a = gU b ∨ gV a = gV b)) j ja' :=
          .rel _ _ ⟨hj, hYA hja', .inl ((hgU_iff j ja').mpr (.inl ⟨hjX, hja'X⟩))⟩
        by_cases hij : i = j <;> by_cases hkj : k = j
        · rw [hij, hkj]
          exact .refl _
        · rw [hij]
          exact .trans _ _ _ hjU (hV ja' (hYA hja') k hk hja'j hkj)
        · rw [hkj]
          exact .symm _ _ (.trans _ _ _ hjU (hV ja' (hYA hja') i hi hja'j hij))
        · exact hV i hi k hk hij hkj
      au := fun i hi k hk hik ↦ by
        by_cases hiE : M₁.edgeRel τa ja i
        · exact (hgU_iff i k).mpr (.inl ⟨hiE, (M₁.edgeRel τa).trans hiE hik⟩)
        · rw [eq_of_isDanglingEdge hdng₁ (hda i hi hiE) hik]
      bv := fun e he hne i hi k hk hik ↦ by
        refine (hgV_iff i k).mpr ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
        · subst h'
          exact eq_of_isDanglingEdge hdng₁ (hdj e he hne) hik
        · subst h'
          exact eq_of_isDanglingEdge hdng₁ (hdj e he hne) ((M₁.edgeRel e).symm hik)
      rhv := fun i hi ↦ by
        by_cases hij : i = j
        · have hC : {k | k ∈ wClass M₁ hw i₀ ∧ gV i = gV k} = {j} := Set.ext fun k ↦
            ⟨fun hk ↦ ((hgV_iff i k).mp hk.2).mp hij, fun hk ↦ ⟨hk ▸ hj,
              (hgV_iff i k).mpr ⟨fun _ ↦ hk, fun _ ↦ hij⟩⟩⟩
          rw [hC, finsum_inc_ne_eq hbc hab hac hI, Set.image_singleton, Set.image_singleton,
            Set.image_singleton, Set.ncard_singleton, Set.ncard_singleton, Set.ncard_singleton,
            Set.ncard_singleton, hw3]
          norm_num
        · have hC : {k | k ∈ wClass M₁ hw i₀ ∧ gV i = gV k} = A \ {j} := Set.ext fun k ↦
            ⟨fun hk ↦ ⟨hk.1, fun hkj ↦ hij (((hgV_iff i k).mp hk.2).mpr hkj)⟩,
              fun hk ↦ ⟨hk.1, (hgV_iff i k).mpr ⟨fun h' ↦ absurd h' hij,
                fun h' ↦ absurd h' hk.2⟩⟩⟩
          have hYC : Y ⊆ A \ {j} := fun k hk ↦ ⟨hYA hk, hk.2⟩
          have hbC : {k | M₁.edgeRel τb jb k} ⊆ A \ {j} := fun k hk ↦
            ⟨hEbA hk, fun h' ↦ hjEb (show M₁.edgeRel τb jb j from h' ▸ hk)⟩
          have hcC : {k | M₁.edgeRel τc jc k} ⊆ A \ {j} := fun k hk ↦
            ⟨hEcA hk, fun h' ↦ hjEc (show M₁.edgeRel τc jc j from h' ▸ hk)⟩
          rw [hC, finsum_inc_ne_eq hbc hab hac hI, hgTC _ hYC,
            ncard_image_mk_of_class hdng₁ (fun k hk ↦ hbC hk) fun k hk hk' ↦ hdb k hk.1 hk',
            ncard_image_mk_of_class hdng₁ (fun k hk ↦ hcC hk) fun k hk hk' ↦ hdc k hk.1 hk', hw3]
          have h1 := Set.ncard_sdiff_add_ncard_of_subset hYC
          have h2 := Set.ncard_sdiff_add_ncard_of_subset hbC
          have h3 := Set.ncard_sdiff_add_ncard_of_subset hcC
          push_cast
          omega }
  have hgVA : (gV '' A).ncard = 2 := by
    have : gV '' A = {true, false} := by
      ext b
      constructor
      · intro _
        cases b
        · exact .inr rfl
        · exact .inl rfl
      · rintro (rfl | rfl)
        · exact ⟨j, hj, by simp [hgV]⟩
        · exact ⟨ja', hYA hja', by simp [hgV, hja'j]⟩
    rw [this, Set.ncard_pair (by decide)]
  have hcount : (gT '' A).ncard + 1 = (gU '' A).ncard + (gV '' A).ncard := by
    rw [hgTC A hYA, hgUC A hXA, hgVA]
    have h1 := Set.ncard_sdiff_add_ncard_of_subset hYA
    have h2 := Set.ncard_sdiff_add_ncard_of_subset hXA
    omega
  have hgen' := genus_slot hτaw hc hcount
  have hXcl : ∀ i ∈ X, {k | k ∈ A ∧ gU i = gU k} = X := fun i hi ↦ Set.ext fun k ↦
    ⟨fun hk ↦ (((hgU_iff i k).mp hk.2).resolve_right fun h' ↦ h'.1 hi).2,
      fun hk ↦ ⟨hXA hk, (hgU_iff i k).mpr (.inl ⟨hi, hk⟩)⟩⟩
  have hYcl : ∀ i ∈ Y, {k | k ∈ A ∧ gT i = gT k} = Y := fun i hi ↦ Set.ext fun k ↦
    ⟨fun hk ↦ (((hgT_iff i k).mp hk.2).resolve_right fun h' ↦ h'.1 hi).2,
      fun hk ↦ ⟨hYA hk, (hgT_iff i k).mpr (.inl ⟨hi, hk⟩)⟩⟩
  have hTsgl : ∀ i ∈ A, i ∉ Y → {k | k ∈ A ∧ gT i = gT k} = {i} := fun i hi hiY ↦
    Set.ext fun k ↦ ⟨fun hk ↦ (((hgT_iff i k).mp hk.2).resolve_left fun h' ↦ hiY h'.1).2.2.symm,
      fun hk ↦ by rw [hk]; exact ⟨hi, rfl⟩⟩
  have hdangT : ∀ k ∈ A, k ∉ Y → SlotDanglingT M₁ hw τa i₀ gU gV gT k := by
    intro k hk hkY
    by_cases hkj : k = j
    · subst hkj
      exact .inr fun k' _ hk' ↦ by
        obtain rfl := ((hgV_iff k k').mp hk').mp rfl
        exact ⟨rfl, hdj⟩
    · have hkX : k ∉ X := fun h' ↦ hkY ⟨h', hkj⟩
      exact .inl fun k' _ hk' ↦ by
        obtain rfl := (((hgU_iff k k').mp hk').resolve_left fun h' ↦ hkX h'.1).2.2
        exact ⟨rfl, hda k hk hkX⟩
  have hlive : ∀ i ∈ Y, SlotLiveT M₁ hw τa i₀ gU gV gT i := fun i hi ↦
    .inl ⟨ja, hja, (hgU_iff i ja).mpr (.inl ⟨hYX hi, (M₁.edgeRel τa).refl ja⟩), hnda,
      fun k _ hik ↦ .inl (((hgU_iff i k).mp hik).resolve_right (fun h' ↦ h'.1 (hYX hi))).2,
      fun k hk hik ↦ by
        by_cases hkY : k ∈ Y
        · exact .inl ((hgT_iff i k).mpr (.inl ⟨hi, hkY⟩))
        · exact .inr (hdangT k hk hkY)⟩
  have : Fintype E((T.contract {t.val}).regrow w {τa.val}) :=
    @Fintype.ofFinite _ (finite_edgeSet_regrow (S := {τa.val}) M₁ hw).to_subtype
  have hP := isPossiblyFullDim_slot L hM h hg hH φ hτaw hc hw3 hcm₁ hch₁ hcount
    ⟨ja, hja, by
      rw [hXcl ja ((M₁.edgeRel τa).refl ja), hgTC X hYX]
      have hXY : X \ Y = {j} := by
        ext k
        constructor
        · rintro ⟨hkX, hkY⟩
          by_contra hkj
          exact hkY ⟨hkX, hkj⟩
        · rintro rfl
          exact ⟨hjX, fun h' ↦ h'.2 rfl⟩
      have h1 : (Quotient.mk (M₁.edgeRel τa) '' X).ncard = 1 := by
        rw [Set.ncard_eq_one]
        exact ⟨Quotient.mk _ ja, Set.eq_singleton_iff_unique_mem.mpr
          ⟨⟨ja, (M₁.edgeRel τa).refl ja, rfl⟩, fun _ ⟨k, hk, hk'⟩ ↦
            hk' ▸ Quotient.sound ((M₁.edgeRel τa).symm hk)⟩⟩
      rw [hXY, Set.ncard_singleton, h1]⟩
    (fun i hi h2 ↦ by
      by_cases hiX : i ∈ X
      · exact ⟨ja, hja, (hgU_iff i ja).mpr (.inl ⟨hiX, (M₁.edgeRel τa).refl ja⟩), hnda⟩
      · have : {k | k ∈ A ∧ gU i = gU k} = {i} := Set.ext fun k ↦
          ⟨fun hk ↦ (((hgU_iff i k).mp hk.2).resolve_left fun h' ↦ hiX h'.1).2.2.symm,
            fun hk ↦ by rw [hk]; exact ⟨hi, rfl⟩⟩
        rw [this, Set.ncard_singleton] at h2
        omega)
    (fun i hi h2 ↦ by
      by_cases hij : i = j
      · have : {k | k ∈ A ∧ gV i = gV k} = {i} := Set.ext fun k ↦
          ⟨fun hk ↦ (((hgV_iff i k).mp hk.2).mp hij).trans hij.symm,
            fun hk ↦ by rw [hk]; exact ⟨hi, rfl⟩⟩
        rw [this, Set.ncard_singleton] at h2
        omega
      · have hjb' : jb ≠ j := fun h' ↦ hjEb (h' ▸ (M₁.edgeRel τb).refl jb)
        exact ⟨jb, hjb, (hgV_iff i jb).mpr ⟨fun h' ↦ absurd h' hij, fun h' ↦ absurd h' hjb'⟩,
          τb, hτbw, Ne.symm hab, hndb⟩)
    (fun i hi ↦ by
      by_cases hiY : i ∈ Y
      · exact .inl (hlive i hiY)
      · exact .inr ⟨hdangT i hi hiY, by rw [hTsgl i hi hiY, Set.ncard_singleton]⟩)
  obtain ⟨hIn, hVia⟩ := CompatibleMember.regrowVia_spec L hM h hg hH φ _ hP
  refine ⟨CompatibleMember.regrowVia L hM h hg hH φ _ hP, φ.trans (isoRegrowLimit hw),
    ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, hIn, hVia, regrow_inc_none.mpr ⟨hw, .inl rfl⟩,
    ?_, ?_⟩
  · ext s
    rw [Set.mem_inter_iff, side_regrowVia_some L hM h hg hH φ hφ, Set.mem_singleton_iff]
    refine ⟨fun h' ↦ Subtype.ext h'.1.2, fun h' ↦ ?_⟩
    rw [h']
    exact ⟨⟨hτaw, rfl⟩, hτaw⟩
  · intro P hP'
    have hA' : ((φ.trans (isoRegrowLimit hw)).toGraphIso.vertexEquiv A₀).val =
        ⟨(isoRegrowLimit (M₀ := M₁) (S := {τa.val}) hw).tree.vertexEquiv ⟨w, hw⟩,
          Quotient.mk _ i₀⟩ := by
      rw [Iso.toGraphIso_vertexEquiv_apply, Iso.graphVertex_trans, hφA]
      rfl
    set y : E((regrowDatum (slotRegrowSetoids gU gV gT hτaw hc)).graph) :=
      ⟨⟨regrowNewEdge _ hw, Quotient.mk _ ja'⟩, mem_edgeSet_graph' _ _⟩
    have hy := (mem_edgesAboveInto_regrowVia_iff L hM h hg hH φ _ hP _ hA' y).mpr
      ⟨rfl, ja', rfl, hYA hja'⟩
    have hnd := (SlotLiveT.spec hτaw hc hgen' (hYA hja') (hlive ja' hja')).1
    refine ⟨?_, hP'.length_le_one (x := y) fun x hx hxd ↦ ?_⟩
    · obtain ⟨l, hl⟩ := hP'.exists_mem_edgeData hy hnd
      refine ⟨l, ?_⟩
      have hidx : (regrowDatum (slotRegrowSetoids gU gV gT hτaw hc)).edgeIndex y =
          {k | M₁.edgeRel τa ja k}.ncard - 1 := by
        rw [edgeIndex_mk, ← hXdef]
        have : {k | (regrowDatum (slotRegrowSetoids gU gV gT hτaw hc)).edgeRel
            (regrowNewEdge _ hw) ja' k} = Y :=
          (Set.ext fun k ↦ slot_rt_iff hτaw hc (hYA hja')).trans (hYcl ja' hja')
        rw [this]
        omega
      change ((regrowDatum (slotRegrowSetoids gU gV gT hτaw hc)).edgeIndex y, l) ∈
        P.edgeData at hl
      rwa [hidx] at hl
    · obtain ⟨hx1, k, hk, hkA⟩ :=
        (mem_edgesAboveInto_regrowVia_iff L hM h hg hH φ _ hP _ hA' x).mp hx
      obtain ⟨⟨s, b⟩, hxm⟩ := x
      change s = regrowNewEdge _ hw at hx1
      subst hx1
      change b = Quotient.mk _ k at hk
      subst hk
      by_cases hkY : k ∈ Y
      · refine Subtype.ext (congrArg (Sigma.mk _) (Quotient.sound ?_))
        exact (slot_rt_iff hτaw hc hkA).mpr ⟨hYA hja', (hgT_iff k ja').mpr (.inl ⟨hkY, hja'⟩)⟩
      · exact absurd ((hdangT k hkA hkY).isDanglingEdge hτaw hc hgen' hkA) hxd

/-- DV19, §6.7, Case {w3-r1-nd3-t2}, Position I (Figure 28): in a copy `M₁ ≅ M₀` with the local
structure of the case at `A₀ = [w₀, i₀]` where `A₀ = E_b ⊔ E_c`, the slot `U = {A₀}`,
`V = T = {E_b, E_c}` gives a member with side `{τ_a}` whose picture has two edges. -/
theorem T2.slot_I (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (φ : M₀.Iso M₁) (hφ : ∀ s, φ.tree.edgeEquiv s = s) (A₀ : V(M₀.graph))
    (hφA : φ.graphVertex A₀.val = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (hw3 : (T.contract {t.val}).degree w = 3)
    (hcm₁ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₁.toDTMorphism.IsChangeMinimalAt y)
    (hch₁ : M₁.toDTMorphism.change ⟨w, hw⟩ = 1) (hdng₁ : M₁.toDTMorphism.DanglingNoGlue)
    {τa τb τc : E(T.contract {t.val})} (hab : τa ≠ τb) (hac : τa ≠ τc) (hbc : τb ≠ τc)
    (hI : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔
      (e = τa ∨ e = τb ∨ e = τc))
    {ja jb jc : Fin d} (hja : ja ∈ wClass M₁ hw i₀) (hjb : jb ∈ wClass M₁ hw i₀)
    (hjc : jc ∈ wClass M₁ hw i₀) (hnda : ¬ M₁.graph.IsDanglingEdge ⟨τa, Quotient.mk _ ja⟩)
    (hndb : ¬ M₁.graph.IsDanglingEdge ⟨τb, Quotient.mk _ jb⟩)
    (hF1 : ∀ (e : E(T.contract {t.val})) (k : Fin d), (T.contract {t.val}).Inc e.val w →
      k ∈ wClass M₁ hw i₀ → ¬ M₁.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ →
      (e = τa ∧ M₁.edgeRel τa ja k) ∨ (e = τb ∧ M₁.edgeRel τb jb k) ∨
        (e = τc ∧ M₁.edgeRel τc jc k))
    (hndc : ¬ M₁.graph.IsDanglingEdge ⟨τc, Quotient.mk _ jc⟩)
    (hdisj : ∀ k, M₁.edgeRel τb jb k → ¬ M₁.edgeRel τc jc k)
    (hcov : ∀ k ∈ wClass M₁ hw i₀, M₁.edgeRel τb jb k ∨ M₁.edgeRel τc jc k) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s | (T.contract {t.val}).Inc s.val w} = {τa} ∧
        ∀ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P → 2 ≤ P.length := by
  classical
  set A := wClass M₁ hw i₀ with hAdef
  have hτaw : (T.contract {t.val}).Inc τa.val w := (hI τa).mpr (.inl rfl)
  have hτbw : (T.contract {t.val}).Inc τb.val w := (hI τb).mpr (.inr (.inl rfl))
  have hτcw : (T.contract {t.val}).Inc τc.val w := (hI τc).mpr (.inr (.inr rfl))
  have hsub : ∀ (e : E(T.contract {t.val})), (T.contract {t.val}).Inc e.val w →
      ∀ {j' k : Fin d}, j' ∈ A → M₁.edgeRel e j' k → k ∈ A := fun e he _ _ hj' h ↦
    (mem_wClass_iff_of_rel (M₁.refinement ⟨w, hw⟩ e he h)).mp hj'
  have hda : ∀ k ∈ A, ¬ M₁.edgeRel τa ja k → M₁.graph.IsDanglingEdge ⟨τa, Quotient.mk _ k⟩ := by
    intro k hk hjk
    by_contra hnd
    rcases hF1 τa k hτaw hk hnd with ⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩
    · exact hjk h'
    · exact hab h'
    · exact hac h'
  have hdb : ∀ k ∈ A, ¬ M₁.edgeRel τb jb k → M₁.graph.IsDanglingEdge ⟨τb, Quotient.mk _ k⟩ := by
    intro k hk hjk
    by_contra hnd
    rcases hF1 τb k hτbw hk hnd with ⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩
    · exact hab h'.symm
    · exact hjk h'
    · exact hbc h'
  have hdc : ∀ k ∈ A, ¬ M₁.edgeRel τc jc k → M₁.graph.IsDanglingEdge ⟨τc, Quotient.mk _ k⟩ := by
    intro k hk hjk
    by_contra hnd
    rcases hF1 τc k hτcw hk hnd with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩
    · exact hac h'.symm
    · exact hbc h'.symm
    · exact hjk h'
  set gV : Fin d → Bool := fun i ↦ decide (M₁.edgeRel τb jb i) with hgV
  have hgV_iff : ∀ i k, gV i = gV k ↔ (M₁.edgeRel τb jb i ↔ M₁.edgeRel τb jb k) := by
    intro i k
    simp only [hgV]
    by_cases hi : M₁.edgeRel τb jb i <;> by_cases hk : M₁.edgeRel τb jb k <;> simp [hi, hk]
  have hEbA : {k | M₁.edgeRel τb jb k} ⊆ A := fun k hk ↦ hsub τb hτbw hjb hk
  have hEcA : {k | M₁.edgeRel τc jc k} ⊆ A := fun k hk ↦ hsub τc hτcw hjc hk
  have hjcb : ¬ M₁.edgeRel τb jb jc := fun h' ↦ hdisj jc h' ((M₁.edgeRel τc).refl jc)
  -- the two classes of `∼v`
  have hCb : ∀ i ∈ A, M₁.edgeRel τb jb i →
      {k | k ∈ A ∧ gV i = gV k} = {k | M₁.edgeRel τb jb k} := fun i _ hi ↦ Set.ext fun k ↦
    ⟨fun hk ↦ ((hgV_iff i k).mp hk.2).mp hi, fun hk ↦ ⟨hEbA hk, (hgV_iff i k).mpr
      ⟨fun _ ↦ hk, fun _ ↦ hi⟩⟩⟩
  have hCc : ∀ i ∈ A, ¬ M₁.edgeRel τb jb i →
      {k | k ∈ A ∧ gV i = gV k} = {k | M₁.edgeRel τc jc k} := fun i _ hi ↦ Set.ext fun k ↦
    ⟨fun hk ↦ (hcov k hk.1).resolve_left fun h' ↦ hi (((hgV_iff i k).mp hk.2).mpr h'),
      fun hk ↦ ⟨hEcA hk, (hgV_iff i k).mpr ⟨fun h' ↦ absurd h' hi,
        fun h' ↦ absurd hk (hdisj k h')⟩⟩⟩
  have hcl1 : ∀ (e : E(T.contract {t.val})) (j' : Fin d),
      (Quotient.mk (M₁.edgeRel e) '' {k | M₁.edgeRel e j' k}).ncard = 1 := fun e j' ↦ by
    rw [Set.ncard_eq_one]
    exact ⟨Quotient.mk _ j', Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨j', (M₁.edgeRel e).refl j', rfl⟩, fun _ ⟨k, hk, hk'⟩ ↦
        hk' ▸ Quotient.sound ((M₁.edgeRel e).symm hk)⟩⟩
  have hgV1 : ∀ C : Set (Fin d), C.Nonempty → (∀ k ∈ C, ∀ k' ∈ C, gV k = gV k') →
      (gV '' C).ncard = 1 := fun C ⟨k₀, hk₀⟩ hC ↦ by
    rw [Set.ncard_eq_one]
    exact ⟨gV k₀, Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨k₀, hk₀, rfl⟩, fun _ ⟨k, hk, hk'⟩ ↦ hk' ▸ hC k hk k₀ hk₀⟩⟩
  have hc : SlotConditions M₁ hw τa i₀ (fun _ ↦ ()) gV gV :=
    { tu := fun _ _ _ _ _ ↦ rfl
      tv := fun _ _ _ _ h' ↦ h'
      conn := fun i hi k hk ↦ .rel _ _ ⟨hi, hk, .inl rfl⟩
      au := fun _ _ _ _ _ ↦ rfl
      bv := fun e he hne i hi k hk hik ↦ by
        rcases (hI e).mp he with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact (hgV_iff i k).mpr ⟨fun h' ↦ (M₁.edgeRel e).trans h' hik,
            fun h' ↦ (M₁.edgeRel e).trans h' ((M₁.edgeRel e).symm hik)⟩
        · by_cases hic : M₁.edgeRel e jc i
          · exact (hgV_iff i k).mpr ⟨fun h' ↦ absurd hic (hdisj i h'),
              fun h' ↦ absurd ((M₁.edgeRel e).trans hic hik) (hdisj k h')⟩
          · rw [eq_of_isDanglingEdge hdng₁ (hdc i hi hic) hik]
      rhv := fun i hi ↦ by
        by_cases hib : M₁.edgeRel τb jb i
        · rw [hCb i hi hib, finsum_inc_ne_eq hbc hab hac hI, hcl1,
            ncard_image_mk_of_isDanglingEdge hdng₁ fun k hk ↦ hdc k (hEbA hk) (hdisj k hk),
            hgV1 _ ⟨jb, (M₁.edgeRel τb).refl jb⟩ fun k hk k' hk' ↦
              (hgV_iff k k').mpr ⟨fun _ ↦ hk', fun _ ↦ hk⟩, hw3]
          push_cast
          omega
        · have hic := (hcov i hi).resolve_left hib
          rw [hCc i hi hib, finsum_inc_ne_eq hbc hab hac hI, hcl1,
            ncard_image_mk_of_isDanglingEdge hdng₁ fun k hk ↦ hdb k (hEcA hk)
              fun h' ↦ hdisj k h' hk,
            hgV1 _ ⟨jc, (M₁.edgeRel τc).refl jc⟩ fun k hk k' hk' ↦
              (hgV_iff k k').mpr ⟨fun h' ↦ absurd hk (hdisj k h'),
                fun h' ↦ absurd hk' (hdisj k' h')⟩, hw3]
          push_cast
          omega }
  have hgVA : (gV '' A).ncard = 2 := by
    have : gV '' A = {true, false} := by
      ext b
      constructor
      · intro _
        cases b
        · exact .inr rfl
        · exact .inl rfl
      · rintro (rfl | rfl)
        · exact ⟨jb, hjb, by simp [hgV]⟩
        · exact ⟨jc, hjc, by simp [hgV, hjcb]⟩
    rw [this, Set.ncard_pair (by decide)]
  have hCA : {k | k ∈ A ∧ (fun _ : Fin d ↦ ()) i₀ = (fun _ : Fin d ↦ ()) k} = A :=
    Set.ext fun k ↦ and_iff_left rfl
  have hcount : (gV '' A).ncard + 1 = ((fun _ : Fin d ↦ ()) '' A).ncard + (gV '' A).ncard := by
    rw [Set.Nonempty.image_const ⟨i₀, (M₁.vertexRel _).refl i₀⟩, Set.ncard_singleton]
    omega
  have hgen' := genus_slot hτaw hc hcount
  have hlive : ∀ i ∈ A, SlotLiveT M₁ hw τa i₀ (fun _ ↦ ()) gV gV i := by
    intro i hi
    by_cases hib : M₁.edgeRel τb jb i
    · refine .inr ⟨jb, hjb, (hgV_iff i jb).mpr ⟨fun _ ↦ (M₁.edgeRel τb).refl jb, fun _ ↦ hib⟩,
        τb, hτbw, Ne.symm hab, hndb, fun k hk hik e he hne ↦ ?_, fun _ _ h' ↦ .inl h'⟩
      have hkb : M₁.edgeRel τb jb k := ((hgV_iff i k).mp hik).mp hib
      rcases (hI e).mp he with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact .inl ⟨rfl, hkb⟩
      · exact .inr (hdc k hk (hdisj k hkb))
    · have hic := (hcov i hi).resolve_left hib
      refine .inr ⟨jc, hjc, (hgV_iff i jc).mpr ⟨fun h' ↦ absurd h' hib, fun h' ↦ absurd h' hjcb⟩,
        τc, hτcw, Ne.symm hac, hndc, fun k hk hik e he hne ↦ ?_, fun _ _ h' ↦ .inl h'⟩
      have hkb : ¬ M₁.edgeRel τb jb k := fun h' ↦ hib (((hgV_iff i k).mp hik).mpr h')
      rcases (hI e).mp he with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact .inr (hdb k hk hkb)
      · exact .inl ⟨rfl, (hcov k hk).resolve_left hkb⟩
  have : Fintype E((T.contract {t.val}).regrow w {τa.val}) :=
    @Fintype.ofFinite _ (finite_edgeSet_regrow (S := {τa.val}) M₁ hw).to_subtype
  have hP := isPossiblyFullDim_slot L hM h hg hH φ hτaw hc hw3 hcm₁ hch₁ hcount
    ⟨i₀, (M₁.vertexRel _).refl i₀, by
      rw [hCA, hgVA]
      have : 1 ≤ (Quotient.mk (M₁.edgeRel τa) '' A).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, ja, hja, rfl⟩
      omega⟩
    (fun _ _ _ ↦ ⟨ja, hja, rfl, hnda⟩)
    (fun i hi _ ↦ by
      by_cases hib : M₁.edgeRel τb jb i
      · exact ⟨jb, hjb, (hgV_iff i jb).mpr ⟨fun _ ↦ (M₁.edgeRel τb).refl jb, fun _ ↦ hib⟩,
          τb, hτbw, Ne.symm hab, hndb⟩
      · exact ⟨jc, hjc, (hgV_iff i jc).mpr ⟨fun h' ↦ absurd h' hib, fun h' ↦ absurd h' hjcb⟩,
          τc, hτcw, Ne.symm hac, hndc⟩)
    (fun i hi ↦ .inl (hlive i hi))
  obtain ⟨hIn, hVia⟩ := CompatibleMember.regrowVia_spec L hM h hg hH φ _ hP
  refine ⟨CompatibleMember.regrowVia L hM h hg hH φ _ hP, φ.trans (isoRegrowLimit hw),
    ⟨some w, some_mem_vertexSet_regrow.mpr hw⟩, hIn, hVia, regrow_inc_none.mpr ⟨hw, .inl rfl⟩,
    ?_, ?_⟩
  · ext s
    rw [Set.mem_inter_iff, side_regrowVia_some L hM h hg hH φ hφ, Set.mem_singleton_iff]
    refine ⟨fun h' ↦ Subtype.ext h'.1.2, fun h' ↦ ?_⟩
    rw [h']
    exact ⟨⟨hτaw, rfl⟩, hτaw⟩
  · intro P hP'
    have hA' : ((φ.trans (isoRegrowLimit hw)).toGraphIso.vertexEquiv A₀).val =
        ⟨(isoRegrowLimit (M₀ := M₁) (S := {τa.val}) hw).tree.vertexEquiv ⟨w, hw⟩,
          Quotient.mk _ i₀⟩ := by
      rw [Iso.toGraphIso_vertexEquiv_apply, Iso.graphVertex_trans, hφA]
      rfl
    set yb : E((regrowDatum (slotRegrowSetoids (fun _ ↦ ()) gV gV hτaw hc)).graph) :=
      ⟨⟨regrowNewEdge _ hw, Quotient.mk _ jb⟩, mem_edgeSet_graph' _ _⟩
    set yc : E((regrowDatum (slotRegrowSetoids (fun _ ↦ ()) gV gV hτaw hc)).graph) :=
      ⟨⟨regrowNewEdge _ hw, Quotient.mk _ jc⟩, mem_edgeSet_graph' _ _⟩
    have hne : yb ≠ yc := by
      intro h'
      have h'' := Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).2)
      have := ((slot_rt_iff hτaw hc hjb).mp h'').2
      exact hjcb (((hgV_iff jb jc).mp this).mp ((M₁.edgeRel τb).refl jb))
    exact hP'.two_le_length hne
      ((mem_edgesAboveInto_regrowVia_iff L hM h hg hH φ _ hP _ hA' yb).mpr ⟨rfl, jb, rfl, hjb⟩)
      (SlotLiveT.spec hτaw hc hgen' hjb (hlive jb hjb)).1
      ((mem_edgesAboveInto_regrowVia_iff L hM h hg hH φ _ hP _ hA' yc).mpr ⟨rfl, jc, rfl, hjc⟩)
      (SlotLiveT.spec hτaw hc hgen' hjc (hlive jc hjc)).1

end T2Slots

section T2Facts

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} [T₀.Loopless] [Finite E(T₀)]
  {M₁ : GluingDatum T₀ d} {w : α} {hw : w ∈ V(T₀)} {i₀ : Fin d}

/-- DV19, §6.7, Case {w3-r1-nd3-t2}: the local structure at a vertex `A₁ = [w₀, i₀]` with
`r = 1` whose non-dangling edges are three classes `[τ_x, j_x]` over the three edges at `w₀`
(the hypotheses of `T2.slot_I`, `T2.slot_IIa`, `T2.slot_IIb`). -/
theorem T2.facts_of_ndEdges (hdng₁ : M₁.toDTMorphism.DanglingNoGlue) {A₁ : V(M₁.graph)}
    (hA : A₁.val = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩) (hr : M₁.toDTMorphism.r A₁ = 1)
    {τa τb τc : E(T₀)} (hab : τa ≠ τb) (hac : τa ≠ τc) (hbc : τb ≠ τc) {ja jb jc : Fin d}
    (hnd3 : M₁.graph.ndEdges A₁.val = {⟨⟨τa, Quotient.mk _ ja⟩, M₁.mem_edgeSet_graph' _⟩,
      ⟨⟨τb, Quotient.mk _ jb⟩, M₁.mem_edgeSet_graph' _⟩,
      ⟨⟨τc, Quotient.mk _ jc⟩, M₁.mem_edgeSet_graph' _⟩}) :
    (T₀.Inc τa.val w ∧ T₀.Inc τb.val w ∧ T₀.Inc τc.val w) ∧
    (ja ∈ wClass M₁ hw i₀ ∧ jb ∈ wClass M₁ hw i₀ ∧ jc ∈ wClass M₁ hw i₀) ∧
    (¬ M₁.graph.IsDanglingEdge ⟨τa, Quotient.mk _ ja⟩ ∧
      ¬ M₁.graph.IsDanglingEdge ⟨τb, Quotient.mk _ jb⟩ ∧
      ¬ M₁.graph.IsDanglingEdge ⟨τc, Quotient.mk _ jc⟩) ∧
    (∀ (e : E(T₀)) (k : Fin d), T₀.Inc e.val w → k ∈ wClass M₁ hw i₀ →
      ¬ M₁.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩ →
      (e = τa ∧ M₁.edgeRel τa ja k) ∨ (e = τb ∧ M₁.edgeRel τb jb k) ∨
        (e = τc ∧ M₁.edgeRel τc jc k)) ∧
    {k | M₁.edgeRel τa ja k}.ncard + {k | M₁.edgeRel τb jb k}.ncard +
      {k | M₁.edgeRel τc jc k}.ncard = 2 * (wClass M₁ hw i₀).ncard := by
  obtain ⟨⟨X, c⟩, hm⟩ := A₁
  obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.mp hA
  obtain rfl := eq_of_heq hc
  set xa : E(M₁.graph) := ⟨⟨τa, Quotient.mk _ ja⟩, M₁.mem_edgeSet_graph' _⟩
  set xb : E(M₁.graph) := ⟨⟨τb, Quotient.mk _ jb⟩, M₁.mem_edgeSet_graph' _⟩
  set xc : E(M₁.graph) := ⟨⟨τc, Quotient.mk _ jc⟩, M₁.mem_edgeSet_graph' _⟩
  have hxa : xa ∈ M₁.graph.ndEdges _ := hnd3 ▸ Set.mem_insert _ _
  have hxb : xb ∈ M₁.graph.ndEdges _ := hnd3 ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hxc : xc ∈ M₁.graph.ndEdges _ :=
    hnd3 ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  obtain ⟨hτa, hEa⟩ := mem_wClass_of_graph_inc (i₀ := i₀) (hw := hw) hxa.1
  obtain ⟨hτb, hEb⟩ := mem_wClass_of_graph_inc (i₀ := i₀) (hw := hw) hxb.1
  obtain ⟨hτc, hEc⟩ := mem_wClass_of_graph_inc (i₀ := i₀) (hw := hw) hxc.1
  have hneab : xa ≠ xb := fun h' ↦ hab (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
  have hneac : xa ≠ xc := fun h' ↦ hac (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
  have hnebc : xb ≠ xc := fun h' ↦ hbc (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
  refine ⟨⟨hτa, hτb, hτc⟩, ⟨hEa ja ((M₁.edgeRel _).refl ja), hEb jb ((M₁.edgeRel _).refl jb),
    hEc jc ((M₁.edgeRel _).refl jc)⟩, ⟨hxa.2, hxb.2, hxc.2⟩, ?_, ?_⟩
  · intro e k he hk hnd'
    have hmem : (⟨⟨e, Quotient.mk _ k⟩, M₁.mem_edgeSet_graph' _⟩ : E(M₁.graph)) ∈
        M₁.graph.ndEdges _ := ⟨graph_inc_of_mem_wClass he hk, hnd'⟩
    rw [hnd3] at hmem
    rcases hmem with h' | h' | h'
    all_goals
      obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.mp (congrArg Subtype.val h')
      have h''' := (M₁.edgeRel _).symm (Quotient.exact (eq_of_heq h''))
    · exact .inl ⟨rfl, h'''⟩
    · exact .inr (.inl ⟨rfl, h'''⟩)
    · exact .inr (.inr ⟨rfl, h'''⟩)
  · have hr54 := DTMorphism.r_eq_of_ndEdges_eq_triple _ hdng₁ hneab hneac hnebc hnd3
    rw [hr] at hr54
    have ka : M₁.toDTMorphism.edgeIndex xa = {k | M₁.edgeRel τa ja k}.ncard := edgeIndex_mk _ _ _
    have kb : M₁.toDTMorphism.edgeIndex xb = {k | M₁.edgeRel τb jb k}.ncard := edgeIndex_mk _ _ _
    have kc : M₁.toDTMorphism.edgeIndex xc = {k | M₁.edgeRel τc jc k}.ncard := edgeIndex_mk _ _ _
    have kA : M₁.toDTMorphism.vertexIndex ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, hm⟩ =
        (wClass M₁ hw i₀).ncard := M₁.vertexIndex_mk _ _ hm
    rw [ka, kb, kc, kA] at hr54
    omega

omit [Finite E(T₀)] in
/-- DV19, §6.7, Case {w3-r1-nd3-t2}: the local structure carried to a copy `M₁ ≅ M₀` by an
isomorphism `φ` that fixes the tree, its class at `w₀`: the non-dangling edges at `[w₀, i₀]` of
`M₁` are the classes `[τ_x, π_x j_x]` (`π_x` the permutation of `φ` at `τ_x`), with `r = 1`. -/
theorem T2.ndEdges_copy {M₀ : GluingDatum T₀ d} (φ : M₀.Iso M₁) (hφe : ∀ s, φ.tree.edgeEquiv s = s)
    {A₀ : V(M₀.graph)} (hφA : φ.graphVertex A₀.val = ⟨⟨w, hw⟩, Quotient.mk _ i₀⟩)
    (hr : M₀.toDTMorphism.r A₀ = 1) {τa τb τc : E(T₀)} {ja jb jc : Fin d}
    (hnd3 : M₀.graph.ndEdges A₀.val = {⟨⟨τa, Quotient.mk _ ja⟩, M₀.mem_edgeSet_graph' _⟩,
      ⟨⟨τb, Quotient.mk _ jb⟩, M₀.mem_edgeSet_graph' _⟩,
      ⟨⟨τc, Quotient.mk _ jc⟩, M₀.mem_edgeSet_graph' _⟩}) :
    M₁.toDTMorphism.r ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₁.mem_vertexSet_graph _⟩ = 1 ∧
    M₁.graph.ndEdges (⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₁.mem_vertexSet_graph _⟩ :
      V(M₁.graph)).val =
      {⟨⟨τa, Quotient.mk _ (φ.edgePerm τa ja)⟩, M₁.mem_edgeSet_graph' _⟩,
        ⟨⟨τb, Quotient.mk _ (φ.edgePerm τb jb)⟩, M₁.mem_edgeSet_graph' _⟩,
        ⟨⟨τc, Quotient.mk _ (φ.edgePerm τc jc)⟩, M₁.mem_edgeSet_graph' _⟩} := by
  have hA : φ.toGraphIso.vertexEquiv A₀ =
      ⟨⟨⟨w, hw⟩, Quotient.mk _ i₀⟩, M₁.mem_vertexSet_graph _⟩ :=
    Subtype.ext ((Iso.toGraphIso_vertexEquiv_apply φ A₀).trans hφA)
  have himg : ∀ (τ : E(T₀)) (j : Fin d),
      φ.toGraphIso.edgeEquiv ⟨⟨τ, Quotient.mk _ j⟩, M₀.mem_edgeSet_graph' _⟩ =
        ⟨⟨τ, Quotient.mk _ (φ.edgePerm τ j)⟩, M₁.mem_edgeSet_graph' _⟩ := fun τ j ↦
    Subtype.ext ((Iso.toGraphIso_edgeEquiv_apply φ _).trans (φ.graphEdge_mk_of_eq (hφe τ) j))
  refine ⟨hA ▸ φ.r_toGraphIso A₀ ▸ hr, ?_⟩
  rw [← hA, Iso.ndEdges_vertexEquiv, hnd3, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton, himg, himg, himg]

end T2Facts

section T2Members

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d} {u v : V(T)}

/-- DV19, §6.7, Case {w3-r1-nd3-t2} (E): for `|e_a| < |A₀|`, the member of Position II.a with side
`{φ₀(e_a)}`, whose picture has an edge of size `|e_a| + 1`. -/
theorem T2.exists_IIa (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ea eb ec : M₀.graph.ndEdges A₀.val)
    (ht : M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap eb ∧
      M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap ec ∧
      M₀.toDTMorphism.edgeMap eb ≠ M₀.toDTMorphism.edgeMap ec)
    (hlt : M₀.edgeIndex ea.val + 1 ≤ M₀.vertexIndex A₀) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s' | (T.contract {t.val}).Inc s'.val (contractVertex {t.val} u).val} =
          {M₀.toDTMorphism.edgeMap ea} ∧
        ∀ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P →
          ∃ l, (M₀.edgeIndex ea.val + 1, l) ∈ P.edgeData := by
  classical
  have hcmM := hM.isChangeMinimal
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 1 := by
    have hC := h.change_add_degree huv hg hcmM
    rw [hw] at hC
    push_cast at hC
    omega
  have hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ (contractVertex {t.val} u).val →
      M₀.toDTMorphism.IsChangeMinimalAt y := fun y hy ↦
    h.isChangeMinimalAt_of_ne huv hcmM fun h' ↦ hy (congrArg Subtype.val h')
  obtain ⟨⟨x, c⟩, hAm⟩ := A₀
  change x = contractVertex {t.val} u at hA₀
  subst hA₀
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  obtain ⟨⟨⟨τa, ca⟩, hma⟩, hna⟩ := ea
  obtain ⟨⟨⟨τb, cb⟩, hmb⟩, hnb⟩ := eb
  obtain ⟨⟨⟨τc, cc⟩, hmc⟩, hnc⟩ := ec
  obtain ⟨ja, rfl⟩ := Quotient.exists_rep ca
  obtain ⟨jb, rfl⟩ := Quotient.exists_rep cb
  obtain ⟨jc, rfl⟩ := Quotient.exists_rep cc
  change τa ≠ τb ∧ τa ≠ τc ∧ τb ≠ τc at ht
  obtain ⟨hab, hac, hbc⟩ := ht
  change M₀.edgeIndex ⟨⟨τa, Quotient.mk _ ja⟩, hma⟩ + 1 ≤ M₀.vertexIndex _ at hlt
  have hka : M₀.edgeIndex ⟨⟨τa, Quotient.mk _ ja⟩, hma⟩ = {k | M₀.edgeRel τa ja k}.ncard :=
    edgeIndex_mk _ _ _
  rw [hka, M₀.vertexIndex_mk _ _ hAm] at hlt
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  have hnd3 : M₀.graph.ndEdges (⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAm⟩ :
      V(M₀.graph)).val = {⟨⟨τa, Quotient.mk _ ja⟩, M₀.mem_edgeSet_graph' _⟩,
        ⟨⟨τb, Quotient.mk _ jb⟩, M₀.mem_edgeSet_graph' _⟩,
        ⟨⟨τc, Quotient.mk _ jc⟩, M₀.mem_edgeSet_graph' _⟩} := by
    have hne₁ : (⟨⟨τa, Quotient.mk _ ja⟩, hma⟩ : E(M₀.graph)) ≠ ⟨⟨τb, Quotient.mk _ jb⟩, hmb⟩ :=
      fun h' ↦ hab (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
    have hne₂ : (⟨⟨τa, Quotient.mk _ ja⟩, hma⟩ : E(M₀.graph)) ≠ ⟨⟨τc, Quotient.mk _ jc⟩, hmc⟩ :=
      fun h' ↦ hac (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
    have hne₃ : (⟨⟨τb, Quotient.mk _ jb⟩, hmb⟩ : E(M₀.graph)) ≠ ⟨⟨τc, Quotient.mk _ jc⟩, hmc⟩ :=
      fun h' ↦ hbc (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ (rfl | rfl | rfl)
      · exact hna
      · exact hnb
      · exact hnc
    · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hne₁, hne₂⟩), Set.ncard_pair hne₃]
  obtain ⟨⟨hτa, hτb, hτc⟩, ⟨hja, hjb, hjc⟩, ⟨hnda, hndb, hndc⟩, hF1, hsum⟩ :=
    T2.facts_of_ndEdges (hw := hwV) (i₀ := i₀) hdng₀ rfl hr hab hac hbc hnd3
  obtain ⟨τ₅, hτ₅w, hτ₅a, hτ₅b, hI₅⟩ := exists_third_edge hw hτa hτb hab
  have hI : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔
      (e = τa ∨ e = τb ∨ e = τc) := by
    have h5 : τc = τ₅ := by
      rcases (hI₅ τc).mp hτc with h' | h' | h'
      · exact absurd h'.symm hac
      · exact absurd h'.symm hbc
      · exact h'
    subst h5
    exact hI₅
  have hAc : (wClass M₀ hwV i₀).ncard =
      {j | M₀.vertexRel (contractVertex {t.val} u) i₀ j}.ncard := rfl
  obtain ⟨j, hj, hjE⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := {k | M₀.edgeRel τa ja k}) (t := wClass M₀ hwV i₀) (by omega)
  obtain ⟨N, f, x, hIn, hVia, hx, hside, hpic⟩ := T2.slot_IIa L hM h hg hH (Iso.refl M₀)
    (fun _ ↦ rfl) ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAm⟩
    (Iso.refl_graphVertex M₀ ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩) hw hcm₀ hch₀ hdng₀ hab
    hac hbc hI hja hjb hjc hnda hndb hF1 hsum hj hjE
  refine ⟨N, f, x, hIn, hVia, hx, hside, fun P hP ↦ ?_⟩
  obtain ⟨l, hl⟩ := hpic P hP
  refine ⟨l, ?_⟩
  change (M₀.edgeIndex ⟨⟨τa, Quotient.mk _ ja⟩, hma⟩ + 1, l) ∈ P.edgeData
  rwa [hka]

/-- DV19, §6.7, Case {w3-r1-nd3-t2} (E): for `|e_b|, |e_c| < |A₀|`, the member of Position II.b
with side `{φ₀(e_a)}`, whose picture has one edge, of size `|e_a| - 1`. It is built in the copy of
`M₀` relabelled on the branches of `τ_b` and `τ_c` (`relabelBranch`) so that a point of `E_a`
lies in neither `E_b` nor `E_c`. -/
theorem T2.exists_IIb (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ea eb ec : M₀.graph.ndEdges A₀.val)
    (ht : M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap eb ∧
      M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap ec ∧
      M₀.toDTMorphism.edgeMap eb ≠ M₀.toDTMorphism.edgeMap ec)
    (hb : M₀.edgeIndex eb.val < M₀.vertexIndex A₀)
    (hc : M₀.edgeIndex ec.val < M₀.vertexIndex A₀) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s' | (T.contract {t.val}).Inc s'.val (contractVertex {t.val} u).val} =
          {M₀.toDTMorphism.edgeMap ea} ∧
        ∀ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P →
          (∃ l, (M₀.edgeIndex ea.val - 1, l) ∈ P.edgeData) ∧ P.length ≤ 1 := by
  classical
  have hcmM := hM.isChangeMinimal
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 1 := by
    have hC := h.change_add_degree huv hg hcmM
    rw [hw] at hC
    push_cast at hC
    omega
  have hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ (contractVertex {t.val} u).val →
      M₀.toDTMorphism.IsChangeMinimalAt y := fun y hy ↦
    h.isChangeMinimalAt_of_ne huv hcmM fun h' ↦ hy (congrArg Subtype.val h')
  obtain ⟨⟨x, c⟩, hAm⟩ := A₀
  change x = contractVertex {t.val} u at hA₀
  subst hA₀
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  obtain ⟨⟨⟨τa, ca⟩, hma⟩, hna⟩ := ea
  obtain ⟨⟨⟨τb, cb⟩, hmb⟩, hnb⟩ := eb
  obtain ⟨⟨⟨τc, cc⟩, hmc⟩, hnc⟩ := ec
  obtain ⟨ja, rfl⟩ := Quotient.exists_rep ca
  obtain ⟨jb, rfl⟩ := Quotient.exists_rep cb
  obtain ⟨jc, rfl⟩ := Quotient.exists_rep cc
  change τa ≠ τb ∧ τa ≠ τc ∧ τb ≠ τc at ht
  obtain ⟨hab, hac, hbc⟩ := ht
  change M₀.edgeIndex ⟨⟨τb, Quotient.mk _ jb⟩, hmb⟩ < M₀.vertexIndex _ at hb
  change M₀.edgeIndex ⟨⟨τc, Quotient.mk _ jc⟩, hmc⟩ < M₀.vertexIndex _ at hc
  have hka : M₀.edgeIndex ⟨⟨τa, Quotient.mk _ ja⟩, hma⟩ = {k | M₀.edgeRel τa ja k}.ncard :=
    edgeIndex_mk _ _ _
  rw [edgeIndex_mk, M₀.vertexIndex_mk _ _ hAm] at hb hc
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  have hnd3 : M₀.graph.ndEdges (⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAm⟩ :
      V(M₀.graph)).val = {⟨⟨τa, Quotient.mk _ ja⟩, M₀.mem_edgeSet_graph' _⟩,
        ⟨⟨τb, Quotient.mk _ jb⟩, M₀.mem_edgeSet_graph' _⟩,
        ⟨⟨τc, Quotient.mk _ jc⟩, M₀.mem_edgeSet_graph' _⟩} := by
    have hne₁ : (⟨⟨τa, Quotient.mk _ ja⟩, hma⟩ : E(M₀.graph)) ≠ ⟨⟨τb, Quotient.mk _ jb⟩, hmb⟩ :=
      fun h' ↦ hab (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
    have hne₂ : (⟨⟨τa, Quotient.mk _ ja⟩, hma⟩ : E(M₀.graph)) ≠ ⟨⟨τc, Quotient.mk _ jc⟩, hmc⟩ :=
      fun h' ↦ hac (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
    have hne₃ : (⟨⟨τb, Quotient.mk _ jb⟩, hmb⟩ : E(M₀.graph)) ≠ ⟨⟨τc, Quotient.mk _ jc⟩, hmc⟩ :=
      fun h' ↦ hbc (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ (rfl | rfl | rfl)
      · exact hna
      · exact hnb
      · exact hnc
    · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hne₁, hne₂⟩), Set.ncard_pair hne₃]
  obtain ⟨⟨hτa, hτb, hτc⟩, ⟨hja, hjb, hjc⟩, ⟨hnda, hndb, hndc⟩, hF1, hsum⟩ :=
    T2.facts_of_ndEdges (hw := hwV) (i₀ := i₀) hdng₀ rfl hr hab hac hbc hnd3
  obtain ⟨τ₅, hτ₅w, hτ₅a, hτ₅b, hI₅⟩ := exists_third_edge hw hτa hτb hab
  have hI : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔
      (e = τa ∨ e = τb ∨ e = τc) := by
    have h5 : τc = τ₅ := by
      rcases (hI₅ τc).mp hτc with h' | h' | h'
      · exact absurd h'.symm hac
      · exact absurd h'.symm hbc
      · exact h'
    subst h5
    exact hI₅
  have hAc : (wClass M₀ hwV i₀).ncard =
      {j | M₀.vertexRel (contractVertex {t.val} u) i₀ j}.ncard := rfl
  -- points of `A₀` outside `E_b` and `E_c`, and the far ends of `τ_b`, `τ_c`
  obtain ⟨jb', hjb'A, hjb'E⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := {k | M₀.edgeRel τb jb k}) (t := wClass M₀ hwV i₀) (by omega)
  obtain ⟨jc', hjc'A, hjc'E⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := {k | M₀.edgeRel τc jc k}) (t := wClass M₀ hwV i₀) (by omega)
  obtain ⟨yb, hyb⟩ := hτb
  obtain ⟨yc, hyc⟩ := hτc
  set wv : V(T.contract {t.val}) := ⟨w, hwV⟩ with hwvdef
  have hwyb : (T.contract {t.val}).IsLink τb.val wv.val
      (⟨yb, hyb.right_mem⟩ : V(T.contract {t.val})).val := hyb
  have hwyc : (T.contract {t.val}).IsLink τc.val wv.val
      (⟨yc, hyc.right_mem⟩ : V(T.contract {t.val})).val := hyc
  -- a swap of two points of `A₀` keeps `∼w₀`
  have hswap : ∀ (N₀ : GluingDatum (T.contract {t.val}) d), N₀.vertexRel wv = M₀.vertexRel wv →
      ∀ a ∈ wClass M₀ hwV i₀, ∀ b ∈ wClass M₀ hwV i₀, ∀ i,
        N₀.vertexRel wv i (Equiv.swap a b i) := by
    intro N₀ hN a ha b hb i
    rw [hN]
    by_cases hia : i = a
    · subst hia
      rw [Equiv.swap_apply_left]
      exact rel_of_mem_wClass ha hb
    · by_cases hib : i = b
      · subst hib
        rw [Equiv.swap_apply_right]
        exact rel_of_mem_wClass hb ha
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
  have hσb := hswap M₀ rfl ja hja jb' hjb'A
  set M₁ := M₀.relabelBranch hwyb hσb with hM₁
  have hσc := hswap M₁ (relabelBranch_vertexRel_left hwyb hσb) ja hja jc' hjc'A
  set M₂ := M₁.relabelBranch hwyc hσc with hM₂
  set φ : M₀.Iso M₂ := (relabelBranchIso hwyb hσb).trans (relabelBranchIso hwyc hσc) with hφdef
  have hφe : ∀ s, φ.tree.edgeEquiv s = s := fun s ↦ by
    change ((relabelBranchIso hwyb hσb).tree.trans (relabelBranchIso hwyc hσc).tree).edgeEquiv s = s
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, relabelBranchIso_tree_edgeEquiv,
      relabelBranchIso_tree_edgeEquiv]
  have hφv : ∀ y, φ.tree.vertexEquiv y = y := fun y ↦ by
    change ((relabelBranchIso hwyb hσb).tree.trans
      (relabelBranchIso hwyc hσc).tree).vertexEquiv y = y
    rw [Graph.Iso.trans_vertexEquiv, Equiv.trans_apply, relabelBranchIso_tree_vertexEquiv,
      relabelBranchIso_tree_vertexEquiv]
  have hφA : φ.graphVertex ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ =
      ⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩ := by
    rw [Iso.graphVertex_trans]
    change (relabelBranchIso hwyc hσc).graphVertex
      ((relabelBranchIso hwyb hσb).graphVertex ⟨wv, Quotient.mk _ i₀⟩) = _
    rw [relabelBranchIso_graphVertex_left, relabelBranchIso_graphVertex_left]
  -- the facts of `M₂`
  have hτaw' : (T.contract {t.val}).Inc τa.val wv.val := hτa
  have hτbw' : (T.contract {t.val}).Inc τb.val wv.val := ⟨_, hyb⟩
  have hτcw' : (T.contract {t.val}).Inc τc.val wv.val := ⟨_, hyc⟩
  have hcm₂ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₂.toDTMorphism.IsChangeMinimalAt y := by
    intro y hy
    have h1 := φ.change_vertexEquiv y
    rw [hφv] at h1
    unfold DTMorphism.IsChangeMinimalAt
    rw [h1]
    exact hcm₀ y hy
  have hch₂ : M₂.toDTMorphism.change ⟨w, hwV⟩ = 1 := by
    have h1 := φ.change_vertexEquiv ⟨w, hwV⟩
    rw [hφv] at h1
    rw [h1]
    exact hch₀
  have hdng₂ : M₂.toDTMorphism.DanglingNoGlue := φ.danglingNoGlue hdng₀
  have hpa : φ.edgePerm τa ja = ja := by
    change (relabelBranchIso hwyc hσc).edgePerm ((relabelBranchIso hwyb hσb).tree.edgeEquiv τa)
      ((relabelBranchIso hwyb hσb).edgePerm τa ja) = ja
    rw [relabelBranchIso_tree_edgeEquiv, relabelBranchIso_edgePerm_of_inc hwyb hσb hτaw' hab,
      relabelBranchIso_edgePerm_of_inc hwyc hσc hτaw' hac]
    rfl
  have hpb : φ.edgePerm τb jb = Equiv.swap ja jb' jb := by
    change (relabelBranchIso hwyc hσc).edgePerm ((relabelBranchIso hwyb hσb).tree.edgeEquiv τb)
      ((relabelBranchIso hwyb hσb).edgePerm τb jb) = _
    rw [relabelBranchIso_tree_edgeEquiv, relabelBranchIso_edgePerm_self,
      relabelBranchIso_edgePerm_of_inc hwyc hσc hτbw' hbc]
    rfl
  have hpc : φ.edgePerm τc jc = Equiv.swap ja jc' jc := by
    change (relabelBranchIso hwyc hσc).edgePerm ((relabelBranchIso hwyb hσb).tree.edgeEquiv τc)
      ((relabelBranchIso hwyb hσb).edgePerm τc jc) = _
    rw [relabelBranchIso_tree_edgeEquiv, relabelBranchIso_edgePerm_of_inc hwyb hσb hτcw'
      (Ne.symm hbc), relabelBranchIso_edgePerm_self]
    rfl
  obtain ⟨hr₂, hnd3₂⟩ := T2.ndEdges_copy φ hφe hφA hr hnd3
  rw [hpa, hpb, hpc] at hnd3₂
  obtain ⟨-, ⟨hja₂, hjb₂, hjc₂⟩, ⟨hnda₂, hndb₂, -⟩, hF1₂, hsum₂⟩ :=
    T2.facts_of_ndEdges hdng₂ rfl hr₂ hab hac hbc hnd3₂
  -- the relations of `M₂` at `τ_a`, `τ_b`, `τ_c`
  have hRa : M₂.edgeRel τa = M₀.edgeRel τa := by
    rw [hM₂, relabelBranch_edgeRel_of_inc hwyc hσc hτaw' hac, hM₁,
      relabelBranch_edgeRel_of_inc hwyb hσb hτaw' hab]
  have hRb : M₂.edgeRel τb = (M₀.edgeRel τb).comap (Equiv.swap ja jb').symm := by
    rw [hM₂, relabelBranch_edgeRel_of_inc hwyc hσc hτbw' hbc, hM₁, relabelBranch_edgeRel_self]
  have hRc : M₂.edgeRel τc = (M₀.edgeRel τc).comap (Equiv.swap ja jc').symm := by
    rw [hM₂, relabelBranch_edgeRel_self, hM₁,
      relabelBranch_edgeRel_of_inc hwyb hσb hτcw' (Ne.symm hbc)]
  have hjEa : M₂.edgeRel τa ja ja := by
    rw [hRa]
  have hjEb : ¬ M₂.edgeRel τb (Equiv.swap ja jb' jb) ja := by
    rw [hRb, Setoid.comap_rel, Equiv.symm_apply_apply, Equiv.symm_swap, Equiv.swap_apply_left]
    exact hjb'E
  have hjEc : ¬ M₂.edgeRel τc (Equiv.swap ja jc' jc) ja := by
    rw [hRc, Setoid.comap_rel, Equiv.symm_apply_apply, Equiv.symm_swap, Equiv.swap_apply_left]
    exact hjc'E
  obtain ⟨N, f, x, hIn, hVia, hx, hside, hpic⟩ := T2.slot_IIb L hM h hg hH φ hφe
    ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAm⟩ hφA hw hcm₂ hch₂ hdng₂ hab hac hbc hI
    hja₂ hjb₂ hjc₂ hnda₂ hndb₂ hF1₂ hsum₂ hjEa hjEb hjEc
  refine ⟨N, f, x, hIn, hVia, hx, hside, fun P hP ↦ ?_⟩
  obtain ⟨⟨l, hl⟩, hlen⟩ := hpic P hP
  refine ⟨⟨l, ?_⟩, hlen⟩
  change (M₀.edgeIndex ⟨⟨τa, Quotient.mk _ ja⟩, hma⟩ - 1, l) ∈ P.edgeData
  rw [hka]
  rwa [hRa] at hl

/-- DV19, §6.7, Case {w3-r1-nd3-t2} (E): for `|e_b| + |e_c| = |A₀|`, the member of Position I
with side `{φ₀(e_a)}`, whose picture has two edges. It is built in the copy of `M₀` relabelled on
the branch of `τ_c` (`relabelBranch`) so that `E_c` becomes `A₀ \ E_b`. -/
theorem T2.exists_I (h : M₀.IsLimit M) (huv : T.IsLink t.val u.val v.val)
    (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) = m)
    (hw : (T.contract {t.val}).degree (contractVertex {t.val} u).val = 3)
    (A₀ : V(M₀.graph)) (hA₀ : M₀.toDTMorphism.vertexMap A₀ = contractVertex {t.val} u)
    (hr : M₀.toDTMorphism.r A₀ = 1) (hnd : M₀.graph.ndDegree A₀.val = 3)
    (L : M.Labelling m m) (ea eb ec : M₀.graph.ndEdges A₀.val)
    (ht : M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap eb ∧
      M₀.toDTMorphism.edgeMap ea ≠ M₀.toDTMorphism.edgeMap ec ∧
      M₀.toDTMorphism.edgeMap eb ≠ M₀.toDTMorphism.edgeMap ec)
    (hbc' : M₀.edgeIndex eb.val + M₀.edgeIndex ec.val = M₀.vertexIndex A₀) :
    ∃ (N : CompatibleMember L M₀) (f : M₀.Iso N.limit) (x : V(N.tree)),
      N.datum.InPStar g M₀ ∧ CompatibleVia L N.labelling f ∧ N.tree.Inc N.edge.val x.val ∧
        N.side f x ∩ {s' | (T.contract {t.val}).Inc s'.val (contractVertex {t.val} u).val} =
          {M₀.toDTMorphism.edgeMap ea} ∧
        ∀ P : LocalPicture M₀ A₀ m, N.HasPictureVia f A₀ P → 2 ≤ P.length := by
  classical
  have hcmM := hM.isChangeMinimal
  have hPM := (InCStar.inPStar ⟨hM, t, M₀, h, ⟨Iso.refl M₀⟩⟩).1
  have hdng₀ : M₀.toDTMorphism.DanglingNoGlue := h.danglingNoGlue hg hPM.2.2.2.1
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have hch₀ : M₀.toDTMorphism.change (contractVertex {t.val} u) = 1 := by
    have hC := h.change_add_degree huv hg hcmM
    rw [hw] at hC
    push_cast at hC
    omega
  have hcm₀ : ∀ y : V(T.contract {t.val}), y.val ≠ (contractVertex {t.val} u).val →
      M₀.toDTMorphism.IsChangeMinimalAt y := fun y hy ↦
    h.isChangeMinimalAt_of_ne huv hcmM fun h' ↦ hy (congrArg Subtype.val h')
  obtain ⟨⟨x, c⟩, hAm⟩ := A₀
  change x = contractVertex {t.val} u at hA₀
  subst hA₀
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  obtain ⟨⟨⟨τa, ca⟩, hma⟩, hna⟩ := ea
  obtain ⟨⟨⟨τb, cb⟩, hmb⟩, hnb⟩ := eb
  obtain ⟨⟨⟨τc, cc⟩, hmc⟩, hnc⟩ := ec
  obtain ⟨ja, rfl⟩ := Quotient.exists_rep ca
  obtain ⟨jb, rfl⟩ := Quotient.exists_rep cb
  obtain ⟨jc, rfl⟩ := Quotient.exists_rep cc
  change τa ≠ τb ∧ τa ≠ τc ∧ τb ≠ τc at ht
  obtain ⟨hab, hac, hbc⟩ := ht
  change M₀.edgeIndex ⟨⟨τb, Quotient.mk _ jb⟩, hmb⟩ +
    M₀.edgeIndex ⟨⟨τc, Quotient.mk _ jc⟩, hmc⟩ = M₀.vertexIndex _ at hbc'
  rw [edgeIndex_mk, edgeIndex_mk, M₀.vertexIndex_mk _ _ hAm] at hbc'
  set w := (contractVertex {t.val} u).val with hwdef
  have hwV : w ∈ V(T.contract {t.val}) := (contractVertex {t.val} u).prop
  have hnd3 : M₀.graph.ndEdges (⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAm⟩ :
      V(M₀.graph)).val = {⟨⟨τa, Quotient.mk _ ja⟩, M₀.mem_edgeSet_graph' _⟩,
        ⟨⟨τb, Quotient.mk _ jb⟩, M₀.mem_edgeSet_graph' _⟩,
        ⟨⟨τc, Quotient.mk _ jc⟩, M₀.mem_edgeSet_graph' _⟩} := by
    have hne₁ : (⟨⟨τa, Quotient.mk _ ja⟩, hma⟩ : E(M₀.graph)) ≠ ⟨⟨τb, Quotient.mk _ jb⟩, hmb⟩ :=
      fun h' ↦ hab (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
    have hne₂ : (⟨⟨τa, Quotient.mk _ ja⟩, hma⟩ : E(M₀.graph)) ≠ ⟨⟨τc, Quotient.mk _ jc⟩, hmc⟩ :=
      fun h' ↦ hac (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
    have hne₃ : (⟨⟨τb, Quotient.mk _ jb⟩, hmb⟩ : E(M₀.graph)) ≠ ⟨⟨τc, Quotient.mk _ jc⟩, hmc⟩ :=
      fun h' ↦ hbc (Sigma.mk.inj_iff.mp (congrArg Subtype.val h')).1
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ (rfl | rfl | rfl)
      · exact hna
      · exact hnb
      · exact hnc
    · rw [← ndDegree_eq_ncard_ndEdges, hnd, Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hne₁, hne₂⟩), Set.ncard_pair hne₃]
  obtain ⟨⟨hτa, hτb, hτc⟩, ⟨hja, hjb, hjc⟩, ⟨hnda, hndb, hndc⟩, hF1, hsum⟩ :=
    T2.facts_of_ndEdges (hw := hwV) (i₀ := i₀) hdng₀ rfl hr hab hac hbc hnd3
  obtain ⟨τ₅, hτ₅w, hτ₅a, hτ₅b, hI₅⟩ := exists_third_edge hw hτa hτb hab
  have hI : ∀ e : E(T.contract {t.val}), (T.contract {t.val}).Inc e.val w ↔
      (e = τa ∨ e = τb ∨ e = τc) := by
    have h5 : τc = τ₅ := by
      rcases (hI₅ τc).mp hτc with h' | h' | h'
      · exact absurd h'.symm hac
      · exact absurd h'.symm hbc
      · exact h'
    subst h5
    exact hI₅
  obtain ⟨yc, hyc⟩ := hτc
  set wv : V(T.contract {t.val}) := ⟨w, hwV⟩ with hwvdef
  have hwyc : (T.contract {t.val}).IsLink τc.val wv.val
      (⟨yc, hyc.right_mem⟩ : V(T.contract {t.val})).val := hyc
  have hτaw' : (T.contract {t.val}).Inc τa.val wv.val := hτa
  have hτbw' : (T.contract {t.val}).Inc τb.val wv.val := hτb
  have hτcw' : (T.contract {t.val}).Inc τc.val wv.val := ⟨_, hyc⟩
  have hEbA : {k | M₀.edgeRel τb jb k} ⊆ wClass M₀ hwV i₀ := fun k hk ↦
    (mem_wClass_iff_of_rel (M₀.refinement wv τb hτbw' hk)).mp hjb
  have hEcA : {k | M₀.edgeRel τc jc k} ⊆ wClass M₀ hwV i₀ := fun k hk ↦
    (mem_wClass_iff_of_rel (M₀.refinement wv τc hτcw' hk)).mp hjc
  have hAc : (wClass M₀ hwV i₀).ncard =
      {j | M₀.vertexRel (contractVertex {t.val} u) i₀ j}.ncard := rfl
  obtain ⟨σ, hσA, hσO, hσC⟩ := exists_perm_mapsTo_sdiff hEbA hEcA (by omega)
  have hσ : ∀ i, M₀.vertexRel wv i (σ i) := fun i ↦ by
    by_cases hi : i ∈ wClass M₀ hwV i₀
    · exact rel_of_mem_wClass hi (hσA i hi)
    · rw [hσO i hi]
  set M₁ := M₀.relabelBranch hwyc hσ with hM₁
  set φ : M₀.Iso M₁ := relabelBranchIso hwyc hσ with hφdef
  have hφe : ∀ s, φ.tree.edgeEquiv s = s := relabelBranchIso_tree_edgeEquiv hwyc hσ
  have hφv : ∀ y, φ.tree.vertexEquiv y = y := relabelBranchIso_tree_vertexEquiv hwyc hσ
  have hφA : φ.graphVertex ⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩ =
      ⟨⟨w, hwV⟩, Quotient.mk _ i₀⟩ := relabelBranchIso_graphVertex_left hwyc hσ i₀
  have hcm₁ : ∀ y : V(T.contract {t.val}), y.val ≠ w → M₁.toDTMorphism.IsChangeMinimalAt y := by
    intro y hy
    have h1 := φ.change_vertexEquiv y
    rw [hφv] at h1
    unfold DTMorphism.IsChangeMinimalAt
    rw [h1]
    exact hcm₀ y hy
  have hch₁ : M₁.toDTMorphism.change ⟨w, hwV⟩ = 1 := by
    have h1 := φ.change_vertexEquiv ⟨w, hwV⟩
    rw [hφv] at h1
    rw [h1]
    exact hch₀
  have hdng₁ : M₁.toDTMorphism.DanglingNoGlue := φ.danglingNoGlue hdng₀
  have hpa : φ.edgePerm τa ja = ja := by
    rw [hφdef, relabelBranchIso_edgePerm_of_inc hwyc hσ hτaw' hac]
    rfl
  have hpb : φ.edgePerm τb jb = jb := by
    rw [hφdef, relabelBranchIso_edgePerm_of_inc hwyc hσ hτbw' hbc]
    rfl
  have hpc : φ.edgePerm τc jc = σ jc := by
    rw [hφdef, relabelBranchIso_edgePerm_self]
  obtain ⟨hr₁, hnd3₁⟩ := T2.ndEdges_copy φ hφe hφA hr hnd3
  rw [hpa, hpb, hpc] at hnd3₁
  obtain ⟨-, ⟨hja₁, hjb₁, hjc₁⟩, ⟨hnda₁, hndb₁, hndc₁⟩, hF1₁, -⟩ :=
    T2.facts_of_ndEdges hdng₁ rfl hr₁ hab hac hbc hnd3₁
  have hRb : M₁.edgeRel τb = M₀.edgeRel τb := relabelBranch_edgeRel_of_inc hwyc hσ hτbw' hbc
  have hRc : M₁.edgeRel τc = (M₀.edgeRel τc).comap σ.symm := relabelBranch_edgeRel_self hwyc hσ
  have hcls : ∀ k, M₁.edgeRel τc (σ jc) k ↔
      k ∈ wClass M₀ hwV i₀ \ {k | M₀.edgeRel τb jb k} := by
    intro k
    rw [hRc, Setoid.comap_rel, Equiv.symm_apply_apply]
    exact hσC k
  have hA₁ : wClass M₁ hwV i₀ = wClass M₀ hwV i₀ := by
    ext k
    change M₁.vertexRel wv i₀ k ↔ M₀.vertexRel wv i₀ k
    rw [hM₁, relabelBranch_vertexRel_left]
  have hdisj : ∀ k, M₁.edgeRel τb jb k → ¬ M₁.edgeRel τc (σ jc) k := fun k hk h' ↦ by
    rw [hRb] at hk
    exact ((hcls k).mp h').2 hk
  have hcov : ∀ k ∈ wClass M₁ hwV i₀, M₁.edgeRel τb jb k ∨ M₁.edgeRel τc (σ jc) k := by
    intro k hk
    rw [hA₁] at hk
    by_cases hkb : M₀.edgeRel τb jb k
    · exact .inl (hRb ▸ hkb)
    · exact .inr ((hcls k).mpr ⟨hk, hkb⟩)
  obtain ⟨N, f, x, hIn, hVia, hx, hside, hpic⟩ := T2.slot_I L hM h hg hH φ hφe
    ⟨⟨contractVertex {t.val} u, Quotient.mk _ i₀⟩, hAm⟩ hφA hw hcm₁ hch₁ hdng₁ hab hac hbc hI
    hja₁ hjb₁ hjc₁ hnda₁ hndb₁ hF1₁ hndc₁ hdisj hcov
  exact ⟨N, f, x, hIn, hVia, hx, hside, hpic⟩

end T2Members

end W3

end GluingDatum

end DV19

/-! ### Sanity examples -/

namespace DV19

namespace GluingDatum

section Examples

/-- `splitLabel` inside `A` is the label `g`. -/
example : splitLabel (⊤ : Setoid (Fin 2)) {0} (fun _ ↦ ()) 0 = .inl () := by
  simp [splitLabel]

/-- `splitLabel` outside `A` is the class under `r` (here `A = ∅`). -/
example {d : ℕ} (r : Setoid (Fin d)) (i : Fin d) :
    splitLabel r (∅ : Set (Fin d)) (fun _ ↦ ()) i = .inr (Quotient.mk r i) := by
  simp [splitLabel]

/-- `splitSetoid`: two points on different sides of `A` are never related. -/
example : ¬ splitSetoid (⊤ : Setoid (Fin 2)) {0} (fun _ ↦ ()) 0 1 := by
  rw [splitSetoid_iff]
  simp

/-- `splitSetoid` with `A = ∅` (degenerate) is `r`. -/
example {d : ℕ} (r : Setoid (Fin d)) (i j : Fin d) :
    splitSetoid r (∅ : Set (Fin d)) (fun _ ↦ ()) i j ↔ r i j := by
  rw [splitSetoid_iff]
  simp

/-- `splitSetoid` inside `A` is given by the labels. -/
example : splitSetoid (⊥ : Setoid (Fin 3)) {0, 1} (fun _ ↦ ()) 0 1 := by
  rw [splitSetoid_iff]
  simp

variable {α β : Type*} {T₀ : Graph α β} {d : ℕ} {M₀ : GluingDatum T₀ d} {w : α}
  {hw : w ∈ V(T₀)} {aE : E(T₀)} {i₀ : Fin d}

/-- `wClass` contains the point it is the class of. -/
example : i₀ ∈ W3.wClass M₀ hw i₀ := (M₀.vertexRel _).refl i₀

/-- `wClass` is a class: two of its points are related at `w₀`. -/
example {i j : Fin d} (hi : i ∈ W3.wClass M₀ hw i₀) (hj : j ∈ W3.wClass M₀ hw i₀) :
    M₀.vertexRel ⟨w, hw⟩ i j := W3.rel_of_mem_wClass hi hj

/-- `SlotConditions` with constant labels: everything but RH at `v` is automatic. -/
example (hrhv : ∀ i ∈ W3.wClass M₀ hw i₀,
      ((((fun _ : Fin d ↦ ()) '' {j | j ∈ W3.wClass M₀ hw i₀ ∧ () = ()}).ncard +
        ∑ᶠ (e : E(T₀)) (_ : T₀.Inc e.val w ∧ e ≠ aE),
          (Quotient.mk (M₀.edgeRel e) '' {j | j ∈ W3.wClass M₀ hw i₀ ∧ () = ()}).ncard : ℕ) :
        ℤ) - 2 ≥
        ({j | j ∈ W3.wClass M₀ hw i₀ ∧ () = ()}.ncard : ℤ) * ((T₀.degree w : ℤ) - 2)) :
    W3.SlotConditions M₀ hw aE i₀ (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ()) :=
  { tu := fun _ _ _ _ _ ↦ rfl
    tv := fun _ _ _ _ _ ↦ rfl
    conn := fun _ hi _ hk ↦ .rel _ _ ⟨hi, hk, .inl rfl⟩
    au := fun _ _ _ _ _ ↦ rfl
    bv := fun _ _ _ _ _ _ _ _ ↦ rfl
    rhv := hrhv }

/-- `SlotConditions` fails for injective labels at `u` and `v` when `A₀` has two points: `A₀`
would not be connected by `∼u ⊔ ∼v`. -/
example {j : Fin d} (hj : j ∈ W3.wClass M₀ hw i₀) (hji : j ≠ i₀) :
    ¬ W3.SlotConditions M₀ hw aE i₀ id id id := by
  intro hc
  have key := hc.conn i₀ ((M₀.vertexRel _).refl i₀) j hj
  have : ∀ a b, Relation.EqvGen (fun a b : Fin d ↦ a ∈ W3.wClass M₀ hw i₀ ∧
      b ∈ W3.wClass M₀ hw i₀ ∧ (id a = id b ∨ id a = id b)) a b → a = b := by
    intro a b h
    induction h with
    | rel a b hab => exact hab.2.2.elim id id
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hji (this _ _ key).symm

/-- `SlotDanglingT` holds when every sheet of `α` over `A₀` dangles and `∼t₁ = ∼u` there. -/
example (h : ∀ k ∈ W3.wClass M₀ hw i₀, M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k⟩)
    (i : Fin d) :
    W3.SlotDanglingT M₀ hw aE i₀ (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ()) i :=
  .inl fun k hk _ ↦ ⟨rfl, h k hk⟩

/-- `SlotDanglingT` fails at `i₀` for constant labels when a sheet of `α` and one of another
edge `e` at `w₀` over `i₀` do not dangle. -/
example (hα : ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ i₀⟩) {e : E(T₀)}
    (he : T₀.Inc e.val w) (hne : e ≠ aE) (hnd : ¬ M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ i₀⟩) :
    ¬ W3.SlotDanglingT M₀ hw aE i₀ (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ()) i₀ := by
  rintro (h | h)
  · exact hα (h i₀ ((M₀.vertexRel _).refl i₀) rfl).2
  · exact hnd ((h i₀ ((M₀.vertexRel _).refl i₀) rfl).2 e he hne)

/-- `SlotLiveT` holds for constant labels when `α` has exactly one non-dangling class over
`A₀`. -/
example {j : Fin d} (hj : j ∈ W3.wClass M₀ hw i₀)
    (hnd : ¬ M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ j⟩)
    (hall : ∀ k ∈ W3.wClass M₀ hw i₀, M₀.edgeRel aE j k ∨
      M₀.graph.IsDanglingEdge ⟨aE, Quotient.mk _ k⟩) (i : Fin d) :
    W3.SlotLiveT M₀ hw aE i₀ (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ ()) i :=
  .inl ⟨j, hj, rfl, hnd, fun k hk _ ↦ hall k hk, fun _ _ _ ↦ .inl rfl⟩

/-- `SlotLiveT` fails when no sheet over `A₀` of an edge at `w₀` is non-dangling. -/
example (hall : ∀ (e : E(T₀)) (k : Fin d), T₀.Inc e.val w → k ∈ W3.wClass M₀ hw i₀ →
      M₀.graph.IsDanglingEdge ⟨e, Quotient.mk _ k⟩) (haE : T₀.Inc aE.val w) {XU XV XT : Type*}
    (gU : Fin d → XU) (gV : Fin d → XV) (gT : Fin d → XT) (i : Fin d) :
    ¬ W3.SlotLiveT M₀ hw aE i₀ gU gV gT i := by
  rintro (⟨j, hj, -, hnd, -⟩ | ⟨j, hj, -, e₀, he₀, -, hnd, -⟩)
  · exact hnd (hall aE j haE hj)
  · exact hnd (hall e₀ j he₀ hj)

/-- `slotRegrowSetoids`: above the new edge, the relation inside `A₀` is given by `gT`. -/
example [T₀.Loopless] [Finite E(T₀)] {XU XV XT : Type*} {gU : Fin d → XU} {gV : Fin d → XV}
    {gT : Fin d → XT} (haE : T₀.Inc aE.val w) (hc : W3.SlotConditions M₀ hw aE i₀ gU gV gT)
    {k : Fin d} (hk : k ∈ W3.wClass M₀ hw i₀) :
    (W3.slotRegrowSetoids gU gV gT haE hc).rt i₀ k ↔ gT i₀ = gT k :=
  (W3.slot_rt_iff haE hc ((M₀.vertexRel _).refl i₀)).trans (and_iff_right hk)

/-- `slotRegrowSetoids`: away from `A₀`, `∼u` is `∼α` (here at a point `i ∉ A₀`). -/
example [T₀.Loopless] [Finite E(T₀)] {XU XV XT : Type*} {gU : Fin d → XU} {gV : Fin d → XV}
    {gT : Fin d → XT} (haE : T₀.Inc aE.val w) (hc : W3.SlotConditions M₀ hw aE i₀ gU gV gT)
    {i k : Fin d} (hi : i ∉ W3.wClass M₀ hw i₀) :
    (W3.slotRegrowSetoids gU gV gT haE hc).ru i k ↔ M₀.edgeRel aE i k :=
  W3.slot_ru_iff_of_not_mem haE hc hi

end Examples

end GluingDatum

end DV19
