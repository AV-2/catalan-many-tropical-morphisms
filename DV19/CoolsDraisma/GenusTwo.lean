/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.CoolsDraisma.Basic
public import DV19.Background.Subdivide
public import DV19.ForMathlib.Graph.Star
public import DV19.ForMathlib.Graph.DeleteVertex
public import DV19.ForMathlib.Matrix.Rank

/-!
# Genus two ([CD18], the base of the induction)

[CD18], proof of Thm 2 (L909–L920): "For `g = 2` there are two possible combinatorial types, and
the statements to be proved are well known for both (the marked points `w` on `T` have
equivalence class `{1, 2}` for `∼_w`) [figure genustwo.pdf]. In each of the two cases, the open
cone equals `ℝ^E_{>0}`." The two types are the theta graph and the dumbbell; the figure gives a
gluing datum of degree 2 for each, with `dim C_φ = 3`. The dumbbell is a cactus, so the induction
needs only the theta graph here; we prove both, as the paper does.

The proof works with DT-morphisms directly, not with gluing data. Both morphisms start from the
subdivision `G = H.subdivide s t` (ForMathlib/Graph/Subdivide), whose combinatorial type is `H`
(Background/Subdivide); they are the quotients by the hyperelliptic involution.
* Theta (`DV19.CoolsDraisma.thetaMorphism`): `G` folds onto the star with three leaves
  (ForMathlib/Graph/Star). The two old vertices go to the centre with index 1, each midpoint to
  its leaf with index 2.
* Dumbbell (`DV19.CoolsDraisma.dumbbellMorphism`): the target `DV19.CoolsDraisma.foldLoops` is
  `G` without the second half of each loop, a path on five vertices; every vertex has index 2,
  the halves of a loop index 1 and the halves of the bridge index 2.
In both cases the edge of `T` under the first half of an edge `e` of `H` lies under no other
chain, so `A_φ` has full rank 3 (`DV19.CoolsDraisma.hasFullDimensionalMorphism_of_subdivide`,
with `Matrix.rank_eq_card_height_of_forall_ne_zero_iff`). The classification of the two types
(`DV19.CoolsDraisma.genusTwo_cases`) counts: two vertices, three edges, and equally many loops,
at most one, at each vertex.

## Main statements

* `DV19.CoolsDraisma.hasFullDimensionalMorphism_of_genus_eq_two`.
-/

@[expose] public section

open Graph

namespace DV19

namespace DTMorphism

variable {α β α' β' : Type*} {G : Graph α β} {T : Graph α' β'} [G.Loopless] [T.Loopless]

/-- An entry of `A_φ` is nonzero exactly when some edge of the chain maps to the edge of `T`: it
is a sum of the positive numbers `1 / m_φ(e)`. -/
theorem edgeLengthMatrix_ne_zero_iff [Finite E(G)] (φ : DTMorphism G T)
    (h : E(combinatorialType G)) (t : E(T)) :
    φ.edgeLengthMatrix h t ≠ 0 ↔ ∃ f : E(G), f.val ∈ h.val ∧ φ.edgeMap f = t := by
  classical
  have := Fintype.ofFinite E(G)
  rw [edgeLengthMatrix, finsum_congr fun f ↦ finsum_eq_if, finsum_eq_sum_of_fintype]
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    exact hne (Finset.sum_eq_zero fun f _ ↦ ite_eq_right fun hf ↦ hno f hf.1 hf.2)
  · rintro ⟨f, hf, hft⟩
    refine ne_of_gt (Finset.sum_pos' (fun g _ ↦ ?_) ⟨f, Finset.mem_univ _, ?_⟩)
    · split_ifs
      · positivity
      · exact le_rfl
    · rw [ite_eq_left ⟨hf, hft⟩]
      exact div_pos one_pos (Nat.cast_pos.mpr (φ.edgeIndex_pos f))

end DTMorphism

namespace CoolsDraisma

variable {α β : Type} {H : Graph α β} [Finite V(H)] [Finite E(H)] {s t : β → α}

omit [Finite V(H)] [Finite E(H)] in
theorem mem_edgeSet_subdivide (hst : ∀ e ∈ E(H), H.IsLink e (s e) (t e)) (e : E(H)) (b : Bool) :
    (e.val, b) ∈ E(H.subdivide s t) := by
  rw [edgeSet_subdivide hst]
  exact e.prop

/-- [CD18], base case: if the subdivision of `H` carries a DT-morphism `φ` of degree `k` to a
finite tree, and each edge `e` of `H` has an edge `c e` of the tree onto which only halves of `e`
map, `(e, false)` among them, then `A_φ` has full rank `|E(H)|`; so `H` has a full-dimensional
morphism of degree `k` when `|E(H)| = 3 g(H) - 3`. -/
theorem hasFullDimensionalMorphism_of_subdivide (hst : ∀ e ∈ E(H), H.IsLink e (s e) (t e))
    (hH : H.Connected) (h3 : ∀ x ∈ V(H), 3 ≤ H.degree x) {α'' β'' : Type} {T : Graph α'' β''}
    [T.Loopless] [Finite V(T)] [Finite E(T)] (hT : T.IsTree) {k : ℕ}
    (φ : DTMorphism (H.subdivide s t) T) (hφ : φ.HasDegree k) (c : E(H) → E(T))
    (hc₁ : ∀ e : E(H), φ.edgeMap ⟨(e.val, false), mem_edgeSet_subdivide hst e false⟩ = c e)
    (hc₂ : ∀ (e : E(H)) (f : E(H.subdivide s t)), φ.edgeMap f = c e → f.val.1 = e.val)
    (hE : (E(H).ncard : ℤ) = 3 * H.genus - 3) : HasFullDimensionalMorphism H k := by
  classical
  have hTf : Fintype E(T) := Fintype.ofFinite _
  set ι := isoCombinatorialTypeSubdivide hst hH h3
  refine ⟨α ⊕ β, β × Bool, α'', β'', H.subdivide s t, T, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hTf, φ, hT, hH.subdivide hst, hφ, ⟨ι⟩, ?_⟩
  have : Finite E(combinatorialType (H.subdivide s t)) := Finite.of_equiv _ ι.edgeEquiv
  have : Fintype E(combinatorialType (H.subdivide s t)) := Fintype.ofFinite _
  have hval : ∀ e : E(H), (ι.edgeEquiv e).val = {(e.val, false), (e.val, true)} := fun _ ↦ rfl
  rw [φ.finrank_span_cone_eq_rank,
    Matrix.rank_eq_card_height_of_forall_ne_zero_iff _ (fun h ↦ c (ι.edgeEquiv.symm h)) ?_,
    ← hE, ← Nat.card_eq_fintype_card, Nat.card_congr ι.edgeEquiv.symm, Nat.card_coe_set_eq]
  intro i j
  rw [φ.edgeLengthMatrix_ne_zero_iff]
  obtain ⟨e, rfl⟩ := ι.edgeEquiv.surjective i
  obtain ⟨e', rfl⟩ := ι.edgeEquiv.surjective j
  rw [Equiv.symm_apply_apply, ι.edgeEquiv.injective.eq_iff, hval]
  constructor
  · rintro ⟨f, hf, hfc⟩
    have h₁ := hc₂ e f hfc
    have h₂ : f.val.1 = e'.val := by rcases hf with h | h <;> rw [h]
    exact Subtype.ext (h₂.symm.trans h₁)
  · intro hee
    subst hee
    exact ⟨⟨(e'.val, false), mem_edgeSet_subdivide hst e' false⟩, Or.inl rfl, hc₁ e'⟩

section Theta

variable (hst : ∀ e ∈ E(H), H.IsLink e (s e) (t e)) {u w : α} (hV : V(H) = {u, w})
  (hloop : ∀ e ∈ E(H), s e ≠ t e)

include hst hV hloop in
omit [Finite V(H)] [Finite E(H)] in
/-- In the theta graph every edge meets both vertices. -/
theorem theta_ends {e : β} (he : e ∈ E(H)) {x : α} (hx : x ∈ V(H)) : s e = x ∨ t e = x := by
  have hs : s e ∈ V(H) := (hst e he).left_mem
  have ht : t e ∈ V(H) := (hst e he).right_mem
  have hne := hloop e he
  rw [hV] at hs ht hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht hx
  rcases hs with h1 | h1 <;> rcases ht with h2 | h2 <;> rcases hx with h3 | h3 <;>
    simp_all

include hst hV hloop in
omit [Finite V(H)] [Finite E(H)] in
/-- In the theta graph exactly one half of each edge meets a given vertex. -/
theorem theta_existsUnique_half {e : β} (he : e ∈ E(H)) {x : α} (hx : x ∈ V(H)) :
    ∃ b : Bool, cond b (t e) (s e) = x ∧ ∀ b' : Bool, cond b' (t e) (s e) = x → b' = b := by
  rcases theta_ends hst hV hloop he hx with h | h
  · refine ⟨false, h, fun b' hb' ↦ ?_⟩
    cases b'
    · rfl
    · exact absurd (h.trans hb'.symm) (hloop e he)
  · refine ⟨true, h, fun b' hb' ↦ ?_⟩
    cases b'
    · exact absurd (hb'.trans h.symm) (hloop e he)
    · rfl

/-- [CD18], `g = 2`, the theta graph (figure genustwo.pdf, left): the subdivided theta graph folds
onto the star with three leaves. The two old vertices go to the centre with index 1, the midpoint
of the edge `e` goes to the leaf `e` with index 2, and every half has index 1. -/
def thetaMorphism (h3 : ∀ x ∈ V(H), H.degree x = 3) (hE : E(H).ncard = 3) :
    DTMorphism (H.subdivide s t) (star E(H)) where
  vertexMap a := ⟨Sum.elim (fun _ ↦ none) some a.val, by
    obtain ⟨a, ha⟩ := a
    rcases ha with ⟨x, -, rfl⟩ | ⟨e, he, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨e, he, rfl⟩⟩
  edgeMap f := ⟨f.val.1, by
    rw [edgeSet_star]
    exact (Set.ext_iff.mp (edgeSet_subdivide hst) f.val).mp f.prop⟩
  map_isLink f a b h := by
    obtain ⟨hl, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := h
    · exact ⟨hl.edge_mem, Or.inl ⟨by simp [ha], by simp [hb]⟩⟩
    · exact ⟨hl.edge_mem, Or.inr ⟨by simp [ha], by simp [hb]⟩⟩
  vertexIndex a := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2) a.val
  edgeIndex _ := 1
  vertexIndex_pos a := by
    obtain ⟨a | a, -⟩ := a <;> simp
  edgeIndex_pos _ := one_pos
  balancing := by
    classical
    rintro ⟨a, ha⟩ ⟨e, he⟩ hinc
    have heH : e ∈ E(H) := by simpa using he
    rcases a with x | e₀
    · have hx : x ∈ V(H) := by simpa using ha
      obtain ⟨b, hb, hbu⟩ := theta_existsUnique_half hst hV hloop heH hx
      rw [finsum_cond_eq_sum_of_cond_iff _
        (t := {⟨(e, b), mem_edgeSet_subdivide hst ⟨e, heH⟩ b⟩}) ?_, Finset.sum_singleton]
      · rfl
      · intro f _
        rw [Finset.mem_singleton]
        constructor
        · rintro ⟨hfi, hfe⟩
          obtain ⟨⟨e₁, b₁⟩, hf⟩ := f
          have h₁ : e₁ = e := congrArg Subtype.val hfe
          subst h₁
          exact Subtype.ext (Prod.ext rfl (hbu b₁ ((subdivide_inc_inl hst).mp hfi).2))
        · rintro rfl
          exact ⟨(subdivide_inc_inl hst).mpr ⟨heH, hb⟩, rfl⟩
    · have h₀ : e = e₀ := (star_inc_some.mp hinc).1
      subst h₀
      rw [finsum_cond_eq_sum_of_cond_iff _
        (t := {⟨(e, false), mem_edgeSet_subdivide hst ⟨e, heH⟩ false⟩,
          ⟨(e, true), mem_edgeSet_subdivide hst ⟨e, heH⟩ true⟩}) ?_,
        Finset.sum_pair (by simp)]
      · rfl
      · intro f _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hfi, -⟩
          obtain ⟨⟨e₁, b₁⟩, hf⟩ := f
          obtain ⟨rfl, -⟩ := (subdivide_inc_inr hst).mp hfi
          cases b₁
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;> exact ⟨(subdivide_inc_inr hst).mpr ⟨rfl, heH⟩, rfl⟩
  rh := by
    rintro ⟨x | e, ha⟩
    · have hx : x ∈ V(H) := by simpa using ha
      dsimp only [Sum.elim_inl]
      rw [degree_subdivide_inl hst, h3 x hx, degree_star_none, hE]
      norm_num
    · have he : e ∈ E(H) := by simpa using ha
      dsimp only [Sum.elim_inr]
      rw [degree_subdivide_inr hst he, degree_star_some he]
      norm_num

end Theta

section ThetaDegree

variable (hst : ∀ e ∈ E(H), H.IsLink e (s e) (t e)) {u w : α} (hV : V(H) = {u, w})
  (hloop : ∀ e ∈ E(H), s e ≠ t e)

omit [Finite V(H)] in
/-- The fold of the theta graph has degree 2: the two old vertices lie over the centre, with
index 1, and one midpoint of index 2 over each leaf. -/
theorem thetaMorphism_hasDegree (huw : u ≠ w) (h3 : ∀ x ∈ V(H), H.degree x = 3)
    (hE : E(H).ncard = 3) : (thetaMorphism hst hV hloop h3 hE).HasDegree 2 := by
  classical
  rintro ⟨v, hv⟩
  rw [DTMorphism.degreeAt]
  rcases v with _ | e
  · have hu : u ∈ V(H) := hV ▸ Set.mem_insert _ _
    have hw : w ∈ V(H) := hV ▸ Set.mem_insert_of_mem _ rfl
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := {⟨Sum.inl u, by simpa using hu⟩,
      ⟨Sum.inl w, by simpa using hw⟩}) ?_,
      Finset.sum_pair fun h ↦ huw (Sum.inl_injective (congrArg Subtype.val h))]
    · rfl
    · rintro ⟨a, ha⟩ _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        rcases a with x | e
        · have hx : x ∈ V(H) := by simpa using ha
          rw [hV] at hx
          rcases hx with rfl | hx
          · exact Or.inl rfl
          · rw [Set.mem_singleton_iff] at hx
            subst hx
            exact Or.inr rfl
        · exact (Option.some_ne_none e (congrArg Subtype.val h)).elim
      · rintro (h | h) <;> (rw [h]; rfl)
  · have he : e ∈ E(H) := by
      rcases hv with h | ⟨e', he', h⟩
      · exact (Option.some_ne_none _ h).elim
      · exact Option.some_injective _ h ▸ he'
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := {⟨Sum.inr e, by simpa using he⟩}) ?_,
      Finset.sum_singleton]
    · rfl
    · rintro ⟨a, ha⟩ _
      rw [Finset.mem_singleton]
      constructor
      · intro h
        rcases a with x | e'
        · exact (Option.some_ne_none e (congrArg Subtype.val h).symm).elim
        · have : e' = e := Option.some_injective _ (congrArg Subtype.val h)
          subst this
          rfl
      · intro h
        rw [h]
        rfl

include hst hV hloop in
/-- [CD18], `g = 2`, the theta graph. -/
theorem hasFullDimensionalMorphism_theta (hH : H.Connected) (huw : u ≠ w)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hE : E(H).ncard = 3) (hg : H.genus = 2) :
    HasFullDimensionalMorphism H 2 :=
  hasFullDimensionalMorphism_of_subdivide hst hH (fun x hx ↦ (h3 x hx).ge) isTree_star
    (thetaMorphism hst hV hloop h3 hE) (thetaMorphism_hasDegree hst hV hloop huw h3 hE)
    (fun e ↦ ⟨e.val, by simp⟩) (fun _ ↦ rfl) (fun _ _ h ↦ congrArg Subtype.val h)
    (by rw [hE, hg]; norm_num)

end ThetaDegree

section Dumbbell

/-- [CD18], `g = 2`, the dumbbell (figure genustwo.pdf, right): the subdivision of `H` with the
second half `(e, true)` of every loop `e` deleted. For the dumbbell it is a path on five vertices.
-/
def foldLoops (H : Graph α β) (s t : β → α) : Graph (α ⊕ β) (β × Bool) :=
  (H.subdivide s t).deleteEdges {f | f.2 = true ∧ s f.1 = t f.1}

omit [Finite V(H)] [Finite E(H)] in
theorem foldLoops_isLink {f : β × Bool} {x y : α ⊕ β} :
    (foldLoops H s t).IsLink f x y ↔
      (H.subdivide s t).IsLink f x y ∧ ¬ (f.2 = true ∧ s f.1 = t f.1) :=
  Iff.rfl

instance : (foldLoops H s t).Loopless :=
  ⟨fun f x h ↦ (H.subdivide s t).not_isLoopAt f x (foldLoops_isLink.mp h).1⟩

instance : Finite V(foldLoops H s t) :=
  inferInstanceAs (Finite V(H.subdivide s t))

instance : Finite E(foldLoops H s t) :=
  Finite.Set.subset E(H.subdivide s t) Set.sdiff_subset

open scoped Classical in
/-- The fold on halves: the second half of a loop goes to its first half. -/
noncomputable def foldHalf (s t : β → α) (f : β × Bool) : β × Bool :=
  if s f.1 = t f.1 then (f.1, false) else f

/-- The second half of a loop folds onto the first. -/
example : foldHalf (fun _ : ℕ ↦ (0 : ℕ)) (fun _ ↦ 0) (5, true) = (5, false) := by
  simp [foldHalf]

/-- Degenerate: a half of an edge that is not a loop stays. -/
example : foldHalf (fun _ : ℕ ↦ (0 : ℕ)) (fun _ ↦ 1) (5, true) = (5, true) := by
  simp [foldHalf]

omit [Finite V(H)] [Finite E(H)] in
theorem isLink_foldLoops_foldHalf {f : β × Bool} {x y : α ⊕ β}
    (h : (H.subdivide s t).IsLink f x y) : (foldLoops H s t).IsLink (foldHalf s t f) x y := by
  unfold foldHalf
  split_ifs with hl
  · refine ⟨⟨h.1, ?_⟩, by simp⟩
    have hc : cond f.2 (t f.1) (s f.1) = s f.1 := by
      cases f.2
      · rfl
      · exact hl.symm
    have h2 := h.2
    rw [hc] at h2
    exact h2
  · exact ⟨h, fun h' ↦ hl h'.2⟩

omit [Finite V(H)] [Finite E(H)] in
theorem subdivide_inc_iff_of_eq {e : β} (hse : s e = t e) (b : Bool) {a : α ⊕ β} :
    (H.subdivide s t).Inc (e, b) a ↔ (H.subdivide s t).Inc (e, false) a := by
  rw [subdivide_inc_iff, subdivide_inc_iff]
  cases b
  · rfl
  · simp only [Bool.cond_true, Bool.cond_false, hse]

variable (hst : ∀ e ∈ E(H), H.IsLink e (s e) (t e))

open scoped Classical in
/-- [CD18], `g = 2`, the dumbbell: the subdivided dumbbell folds its two loops. Every vertex has
index 2; a half of a loop has index 1 and a half of the bridge index 2. -/
noncomputable def dumbbellMorphism (h3 : ∀ x ∈ V(H), H.degree x = 3)
    (hloopAt : ∀ x ∈ V(H), ∃ e ∈ E(H), s e = x ∧ t e = x) :
    DTMorphism (H.subdivide s t) (foldLoops H s t) where
  vertexMap a := ⟨a.val, a.prop⟩
  edgeMap f := ⟨foldHalf s t f.val, by
    obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet f.prop
    exact (isLink_foldLoops_foldHalf h).edge_mem⟩
  map_isLink _ _ _ h := isLink_foldLoops_foldHalf h
  vertexIndex _ := 2
  edgeIndex f := if s f.val.1 = t f.val.1 then 1 else 2
  vertexIndex_pos _ := two_pos
  edgeIndex_pos f := by split_ifs <;> norm_num
  balancing := by
    classical
    rintro ⟨a, ha⟩ ⟨⟨e, b⟩, hg⟩ hinc
    obtain ⟨y, hy⟩ := hinc
    have hinc' : (H.subdivide s t).Inc (e, b) a := ⟨y, hy.1⟩
    have hnF : ¬ (b = true ∧ s e = t e) := hy.2
    have heH : e ∈ E(H) := ((subdivide_inc_iff.mp hinc').1).edge_mem
    by_cases hse : s e = t e
    · have hb : b = false := by
        cases b
        · rfl
        · exact absurd ⟨rfl, hse⟩ hnF
      subst hb
      rw [finsum_cond_eq_sum_of_cond_iff _
        (t := {⟨(e, false), mem_edgeSet_subdivide hst ⟨e, heH⟩ false⟩,
          ⟨(e, true), mem_edgeSet_subdivide hst ⟨e, heH⟩ true⟩}) ?_,
        Finset.sum_pair (by simp)]
      · simp [hse]
      · rintro ⟨⟨e₁, b₁⟩, hf⟩ _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨-, hfe⟩
          have h' : foldHalf s t (e₁, b₁) = (e, false) := congrArg Subtype.val hfe
          have he₁ : e₁ = e := by
            unfold foldHalf at h'
            split_ifs at h' <;> exact (Prod.ext_iff.mp h').1
          subst he₁
          cases b₁
          · exact Or.inl rfl
          · exact Or.inr rfl
        · have hfold : ∀ b' : Bool, foldHalf s t (e, b') = (e, false) := fun b' ↦ by
            simp [foldHalf, hse]
          rintro (h | h) <;> obtain ⟨⟩ := h <;>
            exact ⟨(subdivide_inc_iff_of_eq hse _).mpr hinc', Subtype.ext (hfold _)⟩
    · rw [finsum_cond_eq_sum_of_cond_iff _
        (t := {⟨(e, b), mem_edgeSet_subdivide hst ⟨e, heH⟩ b⟩}) ?_, Finset.sum_singleton]
      · simp [hse]
      · rintro ⟨⟨e₁, b₁⟩, hf⟩ _
        rw [Finset.mem_singleton]
        constructor
        · rintro ⟨-, hfe⟩
          have h' : foldHalf s t (e₁, b₁) = (e, b) := congrArg Subtype.val hfe
          unfold foldHalf at h'
          split_ifs at h' with h₁
          · obtain ⟨rfl, -⟩ := Prod.ext_iff.mp h'
            exact absurd h₁ hse
          · exact Subtype.ext h'
        · rintro h
          obtain ⟨⟩ := h
          exact ⟨hinc', Subtype.ext (by simp [foldHalf, hse])⟩
  rh := by
    rintro ⟨x | e, ha⟩
    · have hx : x ∈ V(H) := by simpa using ha
      obtain ⟨e, he, hsx, htx⟩ := hloopAt x hx
      have hsum := (H.subdivide s t).incidenceCount_deleteEdges_add_ncard_inter
        {f | f.2 = true ∧ s f.1 = t f.1} (Sum.inl x) (finite_incidenceSet _ _)
      have h1 : 0 < ((H.subdivide s t).incidenceSet (Sum.inl x) ∩
          {f | f.2 = true ∧ s f.1 = t f.1}).ncard :=
        (Set.ncard_pos ((finite_incidenceSet _ _).inter_of_left _)).mpr
          ⟨(e, true), (subdivide_inc_inl hst).mpr ⟨he, htx⟩, rfl, hsx.trans htx.symm⟩
      have h2 : (H.subdivide s t).incidenceCount (Sum.inl x) = 3 := by
        rw [← degree_eq_incidenceCount, degree_subdivide_inl hst, h3 x hx]
      have hdeg : (foldLoops H s t).degree (Sum.inl x) ≤ 2 := by
        rw [degree_eq_incidenceCount]
        unfold foldLoops
        omega
      dsimp only
      rw [degree_subdivide_inl hst, h3 x hx]
      push_cast
      omega
    · have he : e ∈ E(H) := by simpa using ha
      have hdeg : (foldLoops H s t).degree (Sum.inr e) ≤ 2 := by
        have := degree_le_of_le (deleteEdges_le (G := H.subdivide s t)
          (F := {f | f.2 = true ∧ s f.1 = t f.1})) (Sum.inr e)
        rw [degree_subdivide_inr hst he] at this
        exact this
      dsimp only
      rw [degree_subdivide_inr hst he]
      push_cast
      omega

omit [Finite V(H)] in
/-- The fold of the dumbbell has degree 2: it is a bijection on vertices, all of index 2. -/
theorem dumbbellMorphism_hasDegree (h3 : ∀ x ∈ V(H), H.degree x = 3)
    (hloopAt : ∀ x ∈ V(H), ∃ e ∈ E(H), s e = x ∧ t e = x) :
    (dumbbellMorphism hst h3 hloopAt).HasDegree 2 := by
  classical
  rintro ⟨v, hv⟩
  rw [DTMorphism.degreeAt, finsum_cond_eq_sum_of_cond_iff _ (t := {⟨v, hv⟩}) ?_,
    Finset.sum_singleton]
  · rfl
  · rintro ⟨a, ha⟩ _
    rw [Finset.mem_singleton]
    exact ⟨fun h ↦ Subtype.ext (congrArg Subtype.val h),
      fun h ↦ Subtype.ext (congrArg Subtype.val h)⟩

include hst in
/-- The folded dumbbell is a tree: it is connected, with `6 - 2 = 4` edges on `2 + 3` vertices. -/
theorem isTree_foldLoops (hH : H.Connected) (hV2 : V(H).ncard = 2) (hE3 : E(H).ncard = 3)
    (hloops : {e | e ∈ E(H) ∧ s e = t e}.ncard = 2) : (foldLoops H s t).IsTree := by
  rw [isTree_iff_connected_and_genus_eq_zero]
  refine ⟨?_, ?_⟩
  · have hG := hH.subdivide hst
    rw [connected_iff_forall_reachable] at hG ⊢
    refine ⟨hG.1, fun x y hx hy ↦ ?_⟩
    exact (hG.2 hx hy).of_forall_isLink id
      (fun f u v h ↦ (isLink_foldLoops_foldHalf h).reachable) hx
  · have hinter : E(H.subdivide s t) ∩ {f | f.2 = true ∧ s f.1 = t f.1} =
        (fun e ↦ (e, true)) '' {e | e ∈ E(H) ∧ s e = t e} := by
      ext ⟨e, b⟩
      rw [edgeSet_subdivide hst]
      cases b <;> simp
    have hc := Set.ncard_inter_add_ncard_sdiff_eq_ncard E(H.subdivide s t)
      {f | f.2 = true ∧ s f.1 = t f.1} (Set.toFinite _)
    rw [hinter, Set.ncard_image_of_injective _ fun a b h ↦ (Prod.ext_iff.mp h).1, hloops,
      ncard_edgeSet_subdivide hst, hE3] at hc
    have hEf : E(foldLoops H s t) =
        E(H.subdivide s t) \ {f | f.2 = true ∧ s f.1 = t f.1} := rfl
    have hVf : V(foldLoops H s t) = V(H.subdivide s t) := rfl
    rw [genus_def, hEf, hVf, ncard_vertexSet_subdivide, hV2, hE3]
    omega

include hst in
/-- [CD18], `g = 2`, the dumbbell. -/
theorem hasFullDimensionalMorphism_dumbbell (hH : H.Connected)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hg : H.genus = 2) (hV2 : V(H).ncard = 2)
    (hE3 : E(H).ncard = 3) (hloops : {e | e ∈ E(H) ∧ s e = t e}.ncard = 2)
    (hloopAt : ∀ x ∈ V(H), ∃ e ∈ E(H), s e = x ∧ t e = x) :
    HasFullDimensionalMorphism H 2 := by
  have hc : ∀ e : E(H), (e.val, false) ∈ E(foldLoops H s t) := fun e ↦
    ⟨mem_edgeSet_subdivide hst e false, fun h ↦ Bool.false_ne_true h.1⟩
  refine hasFullDimensionalMorphism_of_subdivide hst hH (fun x hx ↦ (h3 x hx).ge)
    (isTree_foldLoops hst hH hV2 hE3 hloops) (dumbbellMorphism hst h3 hloopAt)
    (dumbbellMorphism_hasDegree hst h3 hloopAt) (fun e ↦ ⟨(e.val, false), hc e⟩)
    (fun e ↦ Subtype.ext ?_) (fun e f h ↦ ?_) (by rw [hE3, hg]; norm_num)
  · change foldHalf s t (e.val, false) = (e.val, false)
    unfold foldHalf
    split_ifs <;> rfl
  · have h' : foldHalf s t f.val = (e.val, false) := congrArg Subtype.val h
    unfold foldHalf at h'
    split_ifs at h' <;> exact (Prod.ext_iff.mp h').1

end Dumbbell

omit [Finite V(H)] [Finite E(H)] in
/-- The two ends of a loop are its vertex. -/
theorem eq_and_eq_of_isLoopAt (hst : ∀ e ∈ E(H), H.IsLink e (s e) (t e)) {e : β} {x : α}
    (h : H.IsLoopAt e x) : s e = x ∧ t e = x := by
  rcases (hst e h.edge_mem).eq_and_eq_or_eq_and_eq h with h' | h'
  exacts [h', h']

/-- [CD18], `g = 2` (L909–L920): a trivalent graph of genus 2 has two vertices and three edges,
and either no loop (the theta graph) or one loop at each vertex (the dumbbell): the two vertices
meet the same non-loop edges, so they carry equally many loops, at most one each. -/
theorem genusTwo_cases (h3 : ∀ x ∈ V(H), H.degree x = 3) (hg : H.genus = 2) :
    V(H).ncard = 2 ∧ E(H).ncard = 3 ∧
      ((∀ e x, ¬ H.IsLoopAt e x) ∨ ∀ x ∈ V(H), (H.loopSet x).ncard = 1) := by
  have hs := H.sum_toFinset_degree
  rw [Finset.sum_congr rfl fun x hx ↦ h3 x ((Set.toFinite _).mem_toFinset.mp hx),
    Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ (Set.toFinite V(H))] at hs
  rw [genus_def] at hg
  have hV : V(H).ncard = 2 := by omega
  have hE : E(H).ncard = 3 := by omega
  refine ⟨hV, hE, ?_⟩
  obtain ⟨u, w, huw, hVuw⟩ := Set.ncard_eq_two.mp hV
  have hother : ∀ {a b : α}, a ∈ V(H) → b ∈ V(H) → a ≠ b → ∀ {e : β} {y : α},
      H.IsLink e a y → ¬ H.IsLoopAt e a → y = b := by
    intro a b ha hb hab e y hy hl
    have hyV := hy.right_mem
    rw [hVuw] at ha hb hyV
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hyV
    have hya : y ≠ a := fun h ↦ hl (h ▸ hy)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hyV with rfl | rfl <;>
      simp_all
  have hu : u ∈ V(H) := hVuw ▸ Set.mem_insert _ _
  have hw : w ∈ V(H) := hVuw ▸ Set.mem_insert_of_mem _ rfl
  have hn : ∀ {a b : α}, a ∈ V(H) → b ∈ V(H) → a ≠ b →
      H.incidenceSet a \ H.loopSet a ⊆ H.incidenceSet b \ H.loopSet b := by
    rintro a b ha hb hab e ⟨⟨y, hy⟩, hl⟩
    obtain rfl := hother ha hb hab hy hl
    exact ⟨⟨a, hy.symm⟩, fun h ↦ hab (h.right_unique hy.symm).symm⟩
  have hnuw := (hn hu hw huw).antisymm (hn hw hu huw.symm)
  have hdu := H.degree_eq_nonloopIncidenceCount_add u
  have hdw := H.degree_eq_nonloopIncidenceCount_add w
  rw [nonloopIncidenceCount_def] at hdu hdw
  rw [hnuw] at hdu
  have hu3 := h3 u hu
  have hw3 := h3 w hw
  by_cases h0 : (H.loopSet u).ncard = 0
  · left
    have hwl : (H.loopSet w).ncard = 0 := by omega
    intro e x hx
    have hxV : x ∈ V(H) := hx.left_mem
    rw [hVuw] at hxV
    rcases hxV with rfl | hxV
    · exact (Set.eq_empty_iff_forall_notMem.mp ((Set.ncard_eq_zero (H.finite_loopSet _)).mp h0))
        e hx
    · rw [Set.mem_singleton_iff] at hxV
      subst hxV
      exact (Set.eq_empty_iff_forall_notMem.mp ((Set.ncard_eq_zero (H.finite_loopSet _)).mp
        hwl)) e hx
  · right
    intro x hx
    rw [hVuw] at hx
    rcases hx with rfl | hx
    · omega
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      omega

variable (H) in
/-- [CD18], proof of Thm 2, case `g = 2` (L909–L920). A connected trivalent `H` of genus 2 (the
theta graph or the dumbbell) is the combinatorial type of a full-dimensional DT-morphism of
degree 2. -/
theorem hasFullDimensionalMorphism_of_genus_eq_two (hH : H.Connected)
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hg : H.genus = 2) :
    HasFullDimensionalMorphism H 2 := by
  obtain ⟨hV2, hE3, hcase⟩ := genusTwo_cases h3 hg
  have : Nonempty α := ⟨hH.nonempty.some⟩
  obtain ⟨s, t, hst⟩ := H.exists_ends
  obtain ⟨u, w, huw, hVuw⟩ := Set.ncard_eq_two.mp hV2
  rcases hcase with hl | hl
  · -- Case: the theta graph.
    refine hasFullDimensionalMorphism_theta hst hVuw (fun e he h ↦ ?_) hH huw h3 hE3 hg
    have := hst e he
    rw [h] at this
    exact hl e (t e) this
  · -- Case: the dumbbell.
    have hloopAt : ∀ x ∈ V(H), ∃ e ∈ E(H), s e = x ∧ t e = x := by
      intro x hx
      obtain ⟨e, he⟩ := Set.ncard_eq_one.mp (hl x hx)
      have hex : H.IsLoopAt e x := by
        rw [← mem_loopSet, he]
        rfl
      exact ⟨e, hex.edge_mem, eq_and_eq_of_isLoopAt hst hex⟩
    have hu : u ∈ V(H) := hVuw ▸ Set.mem_insert _ _
    have hw : w ∈ V(H) := hVuw ▸ Set.mem_insert_of_mem _ rfl
    have hset : {e | e ∈ E(H) ∧ s e = t e} = H.loopSet u ∪ H.loopSet w := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_union, mem_loopSet]
      constructor
      · rintro ⟨he, hse⟩
        have hl' : H.IsLoopAt e (s e) := by
          have := hst e he
          rwa [← hse] at this
        have hsV : s e ∈ V(H) := (hst e he).left_mem
        rw [hVuw] at hsV
        rcases hsV with h | h
        · rw [h] at hl'
          exact Or.inl hl'
        · rw [Set.mem_singleton_iff] at h
          rw [h] at hl'
          exact Or.inr hl'
      · rintro (h | h) <;>
          exact ⟨h.edge_mem, (eq_and_eq_of_isLoopAt hst h).1.trans
            (eq_and_eq_of_isLoopAt hst h).2.symm⟩
    have hdisj : Disjoint (H.loopSet u) (H.loopSet w) := by
      rw [Set.disjoint_left]
      intro e heu hew
      exact huw ((heu.left_eq_or_eq hew).elim id id)
    have hloops : {e | e ∈ E(H) ∧ s e = t e}.ncard = 2 := by
      rw [hset, Set.ncard_union_eq hdisj (H.finite_loopSet u) (H.finite_loopSet w), hl u hu,
        hl w hw]
    exact hasFullDimensionalMorphism_dumbbell hst hH h3 hg hV2 hE3 hloops hloopAt

end CoolsDraisma

end DV19
