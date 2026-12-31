/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Deformation.ShareFace
public import DV19.PartII.GenusTwo
public import DV19.PartII.Theorem1
public import DV19.PartII.ConnectedCodimOneSwap
public import DV19.PartII.CaterpillarCount
public import DV19.PartII.GenusTwoForms

/-!
# Connected through codimension 1 (Var26, Theorem 1, last sentence)

Var26, Theorem 1: for even `g = 2n` and `d = n + 1` the space `TM(d, g)` of tropical morphisms is
connected through codimension 1. The space is a union of finitely many cones, one for each
isomorphism class of full-dimensional gluing datums, all of dimension `3g - 3`, glued along the
cones of their limits. Such a space is connected through codimension 1 if any two of its cones of
full dimension are joined by a chain of them in which neighbours share a face of codimension 1.

**The topological space (Var26, Def. 3.1) is not built here.** We state what the sentence says about
the cones: two full-dimensional datums *share a facet* (`DV19.GluingDatum.ShareFace`) if a limit
of the one at one edge and a limit of the other at one edge are isomorphic and still have genus
`g`; these limits are the faces of codimension 1 of the completed cones (Var26, §3.1; the faces on
which a cycle is contracted do not belong to the space). Then any two are joined by a chain
(`DV19.FDRep.reflTransGen_adj`).

## The proof of the paper (Var26, proof of Theorem 1, last paragraph, and Prop. 3.12)

1. Over one type `H`: a path from a general point of the cone of `M` to any point of the closed cone
   of `H` lifts to a chain (`DV19.MarkedRep.exists_chain_of_nonneg`).
2. From `H` to a type `H'` that differs by a Whitehead move: walk to a general point at which only
   the length of the moved edge is `0`, and use the balancing there
   (`DV19.MarkedRep.exists_chain_of_isWhiteheadMove`). So every datum is joined to one over the
   caterpillar of loops.
3. Over the caterpillar of loops: exchange two neighbouring entries of the ballot sequence
   (`DV19.MarkedCaterpillar.exists_shareFace_of_swap`, `DV19.IsSlopeSeq.reflTransGen_swap`,
   `DV19.MarkedRep.reflTransGen_caterpillar`).
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

/-- A full-dimensional `M` of genus `2n` has a limit at one edge that keeps the genus, so it shares
a facet with itself, and with every datum that is isomorphic to it. (Each edge of the base tree
whose contraction loses a cycle belongs to a loop of `H(M)`: at most `2n` of the `6n - 3`.) -/
theorem IsFD.exists_shareFace_self {α β : Type*} {T : Graph α β} [T.Loopless] [Fintype E(T)]
    {n : ℕ} (hn : 1 ≤ n) {M : GluingDatum T (n + 1)} (hM : M.IsFD (2 * n)) :
    ∃ t, M.ShareFace t M t := by
  obtain ⟨P, ψ, -⟩ := hM.exists_markedRep_equiv
    (H := combinatorialType M.graph) (Graph.Iso.refl _)
  obtain ⟨t, M₀, h, hg⟩ := IsFD.exists_isLimit_genus_eq hn P.isFD
  have hP : P.datum.ShareFace t P.datum t := ⟨M₀, M₀, h, hg, h, hg, ⟨Iso.refl _⟩⟩
  exact ⟨_, hP.of_iso ψ.symm ψ.symm⟩

end GluingDatum

/-- **A full-dimensional gluing datum** of genus `2n` and degree `n + 1`, on a tree with the
vertices `Fin (6n - 2)` and the edges `Fin (6n - 3)`, so that they form a type: `DV19.MarkedRep`
without the marking. Its isomorphism classes are the elements of `𝔽𝔻_{2n}`, that is, the cones of
full dimension of the space (`DV19.GluingDatum.IsFD.exists_fdRep_iso`: every tree is allowed). -/
structure FDRep (n : ℕ) where
  /-- The base tree. -/
  tree : Graph (Fin (6 * n - 2)) (Fin (6 * n - 3))
  /-- The base tree has no loops. -/
  [loopless : tree.Loopless]
  /-- The edges of the base tree, as a `Fintype`. -/
  [fintypeEdge : Fintype E(tree)]
  /-- The gluing datum. -/
  datum : GluingDatum tree (n + 1)
  /-- It is full-dimensional of genus `2n`. -/
  isFD : datum.IsFD (2 * n)

attribute [instance] FDRep.loopless FDRep.fintypeEdge

/-- Nothing is lost by the choice of the tree: a full-dimensional datum of genus `2n` and degree
`n + 1` over any tree is isomorphic to one of `DV19.FDRep`. -/
theorem GluingDatum.IsFD.exists_fdRep_iso {α β : Type*} {T : Graph α β} [T.Loopless]
    [Fintype E(T)] {n : ℕ} {M : GluingDatum T (n + 1)} (hM : M.IsFD (2 * n)) :
    ∃ P : FDRep n, Nonempty (M.Iso P.datum) := by
  obtain ⟨P, ψ, -⟩ := hM.exists_markedRep_equiv
    (H := combinatorialType M.graph) (Graph.Iso.refl _)
  exact ⟨{ tree := P.tree, datum := P.datum, isFD := P.isFD }, ⟨ψ⟩⟩

namespace FDRep

variable {n : ℕ}

/-- **Neighbours:** the cones of `P` and `Q` share a facet, a face of codimension 1: a limit of `P`
at one edge of its base tree and a limit of `Q` at one edge of its base tree are isomorphic, and
both keep the genus (`DV19.GluingDatum.ShareFace`). -/
def Adj (P Q : FDRep n) : Prop :=
  ∃ s t, P.datum.ShareFace s Q.datum t

theorem Adj.symm {P Q : FDRep n} (h : Adj P Q) : Adj Q P :=
  let ⟨s, t, h⟩ := h
  ⟨t, s, h.symm⟩

/-- Isomorphic data are neighbours. -/
theorem adj_of_iso (hn : 1 ≤ n) {P Q : FDRep n} (h : Nonempty (P.datum.Iso Q.datum)) :
    Adj P Q := by
  obtain ⟨ψ⟩ := h
  obtain ⟨t, ht⟩ := P.isFD.exists_shareFace_self hn
  exact ⟨t, _, ht.of_iso (GluingDatum.Iso.refl _) ψ⟩

/-- A chain of neighbours can be walked backwards. -/
theorem reflTransGen_adj_symm {P Q : FDRep n} (h : Relation.ReflTransGen Adj P Q) :
    Relation.ReflTransGen Adj Q P := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head h.symm ih

end FDRep

/-! ### 1 and 2: over one type, and from one type to the next -/

namespace MarkedRep

variable {α β : Type} {H K : Graph α β} {n : ℕ}

/-- The datum without its marking. -/
def toFDRep (P : MarkedRep H n) : FDRep n where
  tree := P.tree
  datum := P.datum
  isFD := P.isFD

/-- **Step 1.** Every point `y ≥ 0` of the closed cone of `H` lies in the closed cone of some `Q`
over `H` that is joined to `P` by a chain. As `DV19.GluingDatum.exists_isFD_eq_mulVec_of_isFD`,
whose proof walks along a segment and passes from one cone to the next at a facet; there all
lengths are positive, so the limit keeps the genus. -/
theorem exists_chain_of_nonneg [Finite V(H)] [Finite E(H)] (P : MarkedRep H n) {y : E(H) → ℝ}
    (hy : ∀ x, 0 ≤ y x) :
    ∃ (Q : MarkedRep H n) (z : E(Q.tree) → ℝ),
      Relation.ReflTransGen FDRep.Adj P.toFDRep Q.toFDRep ∧ (∀ t, 0 ≤ z t) ∧
        ∀ x, y x = ∑ t, Q.datum.toDTMorphism.edgeLengthMatrix (Q.marking.edgeEquiv x) t * z t :=
  exists_reflTransGen_of_nonneg (fun Q Q₂ ↦ FDRep.Adj Q.toFDRep Q₂.toFDRep)
      (fun _ _ t t₂ h ↦ ⟨t, t₂, h⟩) P hy |>.imp fun _ ⟨z, hQ, hz⟩ ↦
    ⟨z, hQ.lift toFDRep fun _ _ h ↦ h, hz⟩

/-- **Step 2.** If `K` arises from `H` by a Whitehead move at the edge `h`, every `P` over `H` is
joined by a chain to some `Q` over `K`.

Proof: step 1 for a point `y` with `y h = 0` whose other lengths are positive and general. One
target length is `0` there, and the limit at this edge has the type `H / h`, with one 4-valent
vertex. By `DV19.GluingDatum.star_nontrivalent` it has members of all three Types, and `K` is one of
them. -/
theorem exists_chain_of_isWhiteheadMove [Finite V(H)] [Finite E(H)] (hn : 2 ≤ n)
    (hm : IsWhiteheadMove H K) (P : MarkedRep H n) :
    ∃ Q : MarkedRep K n, Relation.ReflTransGen FDRep.Adj P.toFDRep Q.toFDRep := by
  obtain ⟨Q₁, Q₂, t, t₂, hQ, h⟩ := exists_reflTransGen_of_isWhiteheadMove
    (fun Q Q₂ ↦ FDRep.Adj Q.toFDRep Q₂.toFDRep) hn hm (fun _ _ t t₂ h ↦ ⟨t, t₂, h⟩) P
  exact ⟨Q₂, (hQ.lift toFDRep fun _ _ h ↦ h).tail ⟨t, t₂, h⟩⟩

end MarkedRep

/-! ### 3: over the caterpillar of loops -/

/-- A marked branch that is isomorphic, with the markings, to a marked caterpillar morphism has
its slopes as indices on the path edges. -/
private theorem edgeIndex_of_slopes {n : ℕ} (hn : 2 ≤ n) (C : MarkedCaterpillar n)
    (R : MarkedRep (caterpillarOfLoops (2 * n)) n) (ψ : C.datum.Iso R.datum)
    (hψ : ∀ x, ψ.typeEdgeEquiv (C.marking.edgeEquiv x) = R.marking.edgeEquiv x) (j : ℕ)
    (hj : CatEdge.path j ∈ E(caterpillarOfLoops (2 * n))) (ε : E(R.datum.graph))
    (hε : ε.val ∈ (R.marking.edgeEquiv ⟨CatEdge.path j, hj⟩).val) :
    R.datum.toDTMorphism.edgeIndex ε = C.slopes j := by
  have hR : R.datum.IsFD ((2 * n : ℕ) : ℤ) := by
    push_cast
    exact R.isFD
  obtain ⟨εC, hεC⟩ := GluingDatum.exists_mem_of_combinatorialType
    (C.marking.edgeEquiv ⟨CatEdge.path j, hj⟩)
  have himg : (ψ.toGraphIso.edgeEquiv εC).val ∈
      (R.marking.edgeEquiv ⟨CatEdge.path j, hj⟩).val := by
    rw [← hψ, GluingDatum.Iso.typeEdgeEquiv_apply, ψ.toGraphIso_edgeEquiv_apply]
    exact Set.mem_image_of_mem _ hεC
  obtain ⟨_, -, huniq⟩ := hR.caterpillar_existsUnique_edge (by omega) R.marking
    ⟨CatEdge.path j, hj⟩ (fun k ↦ by simp)
  rw [(huniq ε hε).trans (huniq _ himg).symm, ← C.edgeIndex_eq_slopes hn hj hεC]
  exact ψ.edgeIndex_toGraphIso εC

/-- **Var26, Prop. 3.12, one swap.** Let the slopes of `P` and `Q` agree except at `i`, where `P`
goes up and `Q` goes down: in the ballot sequences the entries `i`, `i + 1` are `1, -1` for `P` and
`-1, 1` for `Q`. Then the limits at the edge below `h_i` are isomorphic. -/
theorem MarkedCaterpillar.exists_shareFace_of_swap {n : ℕ} (hn : 2 ≤ n) (P Q : MarkedCaterpillar n)
    {i : ℕ} (hi : 2 ≤ i) (hi' : i + 2 ≤ 2 * n) (h : ∀ j, j ≠ i → P.slopes j = Q.slopes j)
    (hP : P.slopes i = P.slopes (i - 1) + 1) (hQ : Q.slopes i + 1 = Q.slopes (i - 1)) :
    ∃ s t, P.datum.ShareFace s Q.datum t := by
  classical
  obtain ⟨hPs, -, -⟩ := P.isSlopeSeq_slopes hn
  obtain ⟨hQs, -, -⟩ := Q.isSlopeSeq_slopes hn
  set s := P.slopes (i - 1) with hsdef
  have hQi : Q.slopes (i - 1) = s := (h (i - 1) (by omega)).symm
  have hs : 2 ≤ s := by
    have := hQs.2.2.1 i (by omega) (by omega)
    omega
  have hnext : P.slopes (i + 1) = s := by
    have h1 := hPs.2.2.2 (i + 1) (by omega) (by omega)
    have h2 := hQs.2.2.2 (i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h1 h2
    rw [← h (i + 1) (by omega)] at h2
    omega
  obtain ⟨R, ψ, hψ⟩ := P.isFD.exists_markedRep_equiv P.marking
  have hidx := edgeIndex_of_slopes hn P R ψ hψ
  obtain ⟨Y, t, t₂, hface, hne, hsame⟩ := R.exists_shareFace_ne_of_swap hn hi hi' hs
    fun j hj ε hε ↦ by
      rw [hidx j hj ε (hε hj)]
      exact ⟨fun h ↦ by rw [h], fun h ↦ by rw [h, hP], fun h ↦ by rw [h, hnext]⟩
  obtain ⟨C, χ, hχ⟩ := Y.isFD.exists_markedCaterpillar_equiv hn Y.marking
  have hχ' : ∀ x, χ.symm.typeEdgeEquiv (C.marking.edgeEquiv x) = Y.marking.edgeEquiv x :=
    fun x ↦ by rw [← hχ x, GluingDatum.Iso.typeEdgeEquiv_symm_apply]
  have hidxY := edgeIndex_of_slopes hn C Y χ.symm hχ'
  obtain ⟨hCs, -, -⟩ := C.isSlopeSeq_slopes hn
  -- `C` has the slopes of `P` off `i`
  have hoff : ∀ j, j ≠ i → C.slopes j = P.slopes j := by
    intro j hj
    by_cases hj' : 1 ≤ j ∧ j + 1 ≤ 2 * n
    · have hjE : CatEdge.path j ∈ E(caterpillarOfLoops (2 * n)) := hj'
      obtain ⟨ε, ε', hε, hε', heq⟩ := hsame j hj hjE
      rw [← hidxY j hjE ε' hε', ← hidx j hjE ε hε]
      exact heq
    · simp only [MarkedCaterpillar.slopes, hj', ↓reduceDIte]
  have hCi : C.slopes i = Q.slopes i := by
    have h1 := hCs.2.2.2 i hi (by omega)
    rw [hoff (i - 1) (by omega), ← hsdef] at h1
    rcases h1 with h1 | h1
    · -- the slopes of `P`: then `Y` is `R`
      have hCP : C.slopes = P.slopes := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · rw [h1, hP]
        · exact hoff j hj
      obtain ⟨φ, hφ⟩ := (MarkedCaterpillar.equiv_iff_slopes_eq hn C P).mpr hCP
      refine (hne ⟨ψ.symm.trans (φ.symm.trans χ.symm), fun x ↦ ?_⟩).elim
      have e1 : ψ.symm.typeEdgeEquiv (R.marking.edgeEquiv x) = P.marking.edgeEquiv x := by
        rw [← hψ x, GluingDatum.Iso.typeEdgeEquiv_symm_apply]
      have e2 : φ.symm.typeEdgeEquiv (P.marking.edgeEquiv x) = C.marking.edgeEquiv x := by
        rw [← hφ x, GluingDatum.Iso.typeEdgeEquiv_symm_apply]
      rw [GluingDatum.Iso.typeEdgeEquiv_trans, GluingDatum.Iso.typeEdgeEquiv_trans, e1, e2,
        hχ']
    · omega
  have hCQ : C.slopes = Q.slopes := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · exact hCi
    · exact (hoff j hj).trans (h j hj)
  obtain ⟨φ, -⟩ := (MarkedCaterpillar.equiv_iff_slopes_eq hn C Q).mpr hCQ
  exact ⟨_, _, hface.of_iso ψ.symm (χ.trans φ)⟩

/-- **Any ballot sequence is reached from any other by swaps of neighbouring entries** (Var26, proof
of Prop. 3.12), in terms of the slopes: one step changes one slope from `s (i - 1) + 1` to
`s (i - 1) - 1` or back. `s` and `s'` are normalised to agree at the places that mean nothing. -/
theorem IsSlopeSeq.reflTransGen_swap {g : ℕ} {s s' : ℕ → ℕ} (hs : IsSlopeSeq g s)
    (hs' : IsSlopeSeq g s') (h : ∀ i, i = 0 ∨ g ≤ i → s i = s' i) :
    Relation.ReflTransGen (fun a b ↦ IsSlopeSeq g a ∧ IsSlopeSeq g b ∧
      ∃ i, 2 ≤ i ∧ i + 2 ≤ g ∧ (∀ j, j ≠ i → a j = b j) ∧
        (a i = a (i - 1) + 1 ∧ b i + 1 = b (i - 1) ∨ b i = b (i - 1) + 1 ∧ a i + 1 = a (i - 1)))
      s s' :=
  hs.exists_swap_chain hs' h

/-- **Step 3.** Any two datums over the caterpillar of loops are joined by a chain. -/
theorem MarkedRep.reflTransGen_caterpillar {n : ℕ} (hn : 2 ≤ n)
    (P Q : MarkedRep (caterpillarOfLoops (2 * n)) n) :
    Relation.ReflTransGen FDRep.Adj P.toFDRep Q.toFDRep := by
  have hn1 : 1 ≤ n := by omega
  -- each datum is a marked caterpillar, and each marked caterpillar a datum of `FDRep`
  have hcat : ∀ R : MarkedRep (caterpillarOfLoops (2 * n)) n,
      ∃ C : MarkedCaterpillar n, Nonempty (C.datum.Iso R.datum) := by
    intro R
    obtain ⟨C, ψ, -⟩ := R.isFD.exists_markedCaterpillar_equiv hn R.marking
    exact ⟨C, ⟨ψ.symm⟩⟩
  have hrep : ∀ C : MarkedCaterpillar n, ∃ F : FDRep n, Nonempty (C.datum.Iso F.datum) :=
    fun C ↦ C.isFD.exists_fdRep_iso
  obtain ⟨CP, ⟨ψP⟩⟩ := hcat P
  obtain ⟨CQ, ⟨ψQ⟩⟩ := hcat Q
  obtain ⟨hP, hP0, hPend⟩ := CP.isSlopeSeq_slopes hn
  obtain ⟨hQ, hQ0, hQend⟩ := CQ.isSlopeSeq_slopes hn
  have hchain := hP.reflTransGen_swap hQ fun i hi ↦ by
    rcases hi with rfl | hi
    · rw [hP0, hQ0]
    · rw [hPend i hi, hQend i hi]
  -- walk along the chain of slope sequences
  have key : ∀ b, Relation.ReflTransGen (IsSlopeSeq.Swap (2 * n)) CP.slopes b →
      ∀ (C : MarkedCaterpillar n), C.slopes = b → ∀ F : FDRep n,
        Nonempty (C.datum.Iso F.datum) → Relation.ReflTransGen FDRep.Adj P.toFDRep F := by
    intro b hb
    induction hb with
    | refl =>
      intro C hC F ⟨χ⟩
      obtain ⟨φ, -⟩ := (MarkedCaterpillar.equiv_iff_slopes_eq hn C CP).mpr hC
      exact .single (FDRep.adj_of_iso hn1 ⟨ψP.symm.trans (φ.symm.trans χ)⟩)
    | @tail a b ha hab ih =>
      intro C hC F ⟨χ⟩
      -- the slopes stay normalised along the chain
      have hnorm : ∀ c, Relation.ReflTransGen (IsSlopeSeq.Swap (2 * n)) CP.slopes c →
          c 0 = 1 ∧ ∀ i, 2 * n ≤ i → c i = 1 := by
        intro c hc
        induction hc with
        | refl => exact ⟨hP0, hPend⟩
        | tail _ h ih =>
          obtain ⟨-, -, i, hi2, hig, hne, -⟩ := h
          refine ⟨?_, fun j hj ↦ ?_⟩
          · rw [← hne 0 (by omega)]
            exact ih.1
          · rw [← hne j (by omega)]
            exact ih.2 j hj
      have hab' := hab
      obtain ⟨has, -, i, hi2, hig, hne, hdir⟩ := hab'
      obtain ⟨c, hc⟩ := Quotient.exists_rep
        ((MarkedCaterpillar.quotientEquivSlopeSeq hn).symm ⟨a, has, hnorm a ha⟩)
      have hca : c.slopes = a := by
        have := congrArg (MarkedCaterpillar.quotientEquivSlopeSeq hn) hc
        rw [Equiv.apply_symm_apply] at this
        exact congrArg Subtype.val this
      obtain ⟨G, ⟨χc⟩⟩ := hrep c
      refine (ih c hca G ⟨χc⟩).tail ?_
      have hadj : ∃ s t, c.datum.ShareFace s C.datum t := by
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact MarkedCaterpillar.exists_shareFace_of_swap hn c C hi2 hig
            (by rw [hca, hC]; exact hne) (by rwa [hca]) (by rwa [hC])
        · obtain ⟨s, t, h⟩ := MarkedCaterpillar.exists_shareFace_of_swap hn C c hi2 hig
            (by rw [hca, hC]; exact fun j hj ↦ (hne j hj).symm) (by rwa [hC]) (by rwa [hca])
          exact ⟨t, s, h.symm⟩
      obtain ⟨s, t, h⟩ := hadj
      exact ⟨_, _, h.of_iso χc χ⟩
  refine key CQ.slopes ?_ CQ rfl Q.toFDRep ⟨ψQ⟩
  exact hchain

/-- **Genus 2:** the only two datums are the one over the theta graph and the one over the dumbbell
(`DV19.GluingDatum.IsFD.nonempty_iso_theta_or_dumbbell`), and they share a facet: contracting an
edge of the theta graph and contracting the bridge of the dumbbell give two loops at one vertex. -/
theorem GenusTwo.exists_shareFace_theta_dumbbell :
    ∃ s t, CoreSanity.thetaDatum.ShareFace s GenusTwo.dumbbellDatum t := by
  classical
  -- a limit of the theta datum at the first edge of the tripod
  have h0 : (0 : Fin 3) ∈ E(CoreSanity.tripod) := by simp
  obtain ⟨M₀, h₀, hg₀⟩ : ∃ M₀ : GluingDatum (CoreSanity.tripod.contract {0}) 2,
      M₀.IsLimit (t := ⟨0, h0⟩) CoreSanity.thetaDatum ∧
        M₀.graph.genus = CoreSanity.thetaDatum.graph.genus := by
    obtain ⟨t, M₁, h₁, hg₁⟩ := GluingDatum.IsFD.exists_isLimit_genus_eq (n := 1) le_rfl
      (M := CoreSanity.thetaDatum) (by simpa using GenusTwo.isFD_thetaDatum)
    obtain ⟨M₂, h₂, hg₂, -⟩ := GluingDatum.exists_isLimit_of_iso
      (GenusTwo.thetaAut (Equiv.swap (t.val : Fin 3) 0)) t h₁ hg₁
    have key : ∃ e : E(CoreSanity.tripod), e.val = 0 ∧
        ∃ M₀ : GluingDatum (CoreSanity.tripod.contract {e.val}) 2,
          M₀.IsLimit CoreSanity.thetaDatum ∧
            M₀.graph.genus = CoreSanity.thetaDatum.graph.genus := by
      refine ⟨_, ?_, M₂, h₂, hg₂⟩
      change (Equiv.swap (t.val : Fin 3) 0) t.val = 0
      exact Equiv.swap_apply_left _ _
    obtain ⟨⟨e, he⟩, rfl, h⟩ := key
    exact h
  -- the limit of the dumbbell at its bridge
  have h1 : (1 : Fin 3) ∈ E(GenusTwo.pathTree) := by simp
  obtain ⟨N₀, h₀', hg₀'⟩ : ∃ N₀ : GluingDatum (GenusTwo.pathTree.contract {1}) 2,
      N₀.IsLimit (t := ⟨1, h1⟩) GenusTwo.dumbbellDatum ∧
        N₀.graph.genus = GenusTwo.dumbbellDatum.graph.genus := by
    have habove : GenusTwo.dumbbellDatum.edgesAbove ⟨1, h1⟩ =
        {⟨⟨1, h1⟩, Quotient.mk _ 0⟩} := by
      have hsub : Subsingleton (Quotient (GenusTwo.dumbbellDatum.edgeRel ⟨1, h1⟩)) := by
        refine ⟨fun a b ↦ Quotient.inductionOn₂ a b fun i j ↦ Quotient.sound ?_⟩
        exact Or.inl rfl
      ext ⟨s, q⟩
      constructor
      · rintro (rfl : s = _)
        rw [Set.mem_singleton_iff, Subsingleton.elim q (Quotient.mk _ 0)]
      · intro h
        rw [Set.mem_singleton_iff] at h
        exact congrArg Sigma.fst h
    have hg : (GenusTwo.dumbbellDatum.graph.contract
        (GenusTwo.dumbbellDatum.edgesAbove ⟨1, h1⟩)).genus =
          GenusTwo.dumbbellDatum.graph.genus := by
      rw [habove]
      exact genus_contract_singleton fun x ↦ GenusTwo.dumbbellDatum.graph.not_isLoopAt _ x
    obtain ⟨N₀, h⟩ := GenusTwo.dumbbellDatum.exists_isLimit ⟨1, h1⟩ hg
    exact ⟨N₀, h, h.contractIso.genus_eq.trans hg⟩
  -- the two trees, both a path with two edges
  let f : Fin 3 → V(CoreSanity.tripod.contract {0}) := fun i ↦
    contractVertex {0} ⟨![0, 2, 3] i, by simp⟩
  let g : Fin 3 → V(GenusTwo.pathTree.contract {1}) := fun i ↦
    contractVertex {1} ⟨![1, 0, 3] i, by simp⟩
  let p : Fin 4 → Fin 3 := ![0, 0, 1, 2]
  let q : Fin 4 → Fin 3 := ![1, 0, 0, 2]
  have hp : ∀ a b, CoreSanity.tripod.ContractLink {0} a b → p a = p b := by
    rintro a b ⟨e, rfl, h⟩
    rcases CoreSanity.tripod_isLink.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hq : ∀ a b, GenusTwo.pathTree.ContractLink {1} a b → q a = q b := by
    rintro a b ⟨e, rfl, h⟩
    rcases (ofEnds_isLink.mp h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only at h1 h2 <;> subst h1 h2 <;> rfl
  have hmkp : ∀ a, Quot.mk (CoreSanity.tripod.ContractLink {0}) (![0, 2, 3] (p a)) =
      Quot.mk _ a := by
    intro a
    fin_cases a
    · rfl
    · exact Quot.sound ⟨0, rfl, CoreSanity.tripod_isLink.mpr (.inl ⟨rfl, rfl⟩)⟩
    · rfl
    · rfl
  have hmkq : ∀ a, Quot.mk (GenusTwo.pathTree.ContractLink {1}) (![1, 0, 3] (q a)) =
      Quot.mk _ a := by
    intro a
    fin_cases a
    · rfl
    · rfl
    · exact Quot.sound ⟨1, rfl, ofEnds_isLink.mpr (.inl ⟨rfl, rfl⟩)⟩
    · rfl
  have hf : Function.Bijective f := by
    refine ⟨fun i j h ↦ ?_, fun ⟨_, a, _, ha⟩ ↦ ⟨p a, Subtype.ext ((hmkp a).trans ha)⟩⟩
    have key : ∀ i : Fin 3, p (![0, 2, 3] i) = i :=
      show ∀ i : Fin 3, (![0, 0, 1, 2] : Fin 4 → Fin 3) ((![0, 2, 3] : Fin 3 → Fin 4) i) = i
        by decide
    have h' : p (![0, 2, 3] i) = p (![0, 2, 3] j) :=
      congrArg (Quot.lift p hp) (congrArg Subtype.val h)
    rwa [key, key] at h'
  have hg : Function.Bijective g := by
    refine ⟨fun i j h ↦ ?_, fun ⟨_, a, _, ha⟩ ↦ ⟨q a, Subtype.ext ((hmkq a).trans ha)⟩⟩
    have key : ∀ i : Fin 3, q (![1, 0, 3] i) = i :=
      show ∀ i : Fin 3, (![1, 0, 0, 2] : Fin 4 → Fin 3) ((![1, 0, 3] : Fin 3 → Fin 4) i) = i
        by decide
    have h' : q (![1, 0, 3] i) = q (![1, 0, 3] j) :=
      congrArg (Quot.lift q hq) (congrArg Subtype.val h)
    rwa [key, key] at h'
  let eT : Fin 2 → E(CoreSanity.tripod.contract {0}) := fun k ↦ ⟨![1, 2] k, by
    refine ⟨by simp, fun h ↦ ?_⟩
    fin_cases k <;> exact absurd h (by decide)⟩
  let eP : Fin 2 → E(GenusTwo.pathTree.contract {1}) := fun k ↦ ⟨![0, 2] k, by
    refine ⟨by simp, fun h ↦ ?_⟩
    fin_cases k <;> exact absurd h (by decide)⟩
  have heT : Function.Bijective eT := by
    refine ⟨fun i j h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have := congrArg Subtype.val h
      revert this
      fin_cases i <;> fin_cases j <;> simp [eT]
    · have h0 : e ≠ 0 := fun h ↦ he.2 h
      obtain rfl | rfl : e = 1 ∨ e = 2 := by omega
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have heP : Function.Bijective eP := by
    refine ⟨fun i j h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have := congrArg Subtype.val h
      revert this
      fin_cases i <;> fin_cases j <;> simp [eP]
    · have h1 : e ≠ 1 := fun h ↦ he.2 h
      obtain rfl | rfl : e = 0 ∨ e = 2 := by omega
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  let τV := (Equiv.ofBijective f hf).symm.trans (Equiv.ofBijective g hg)
  let τE := (Equiv.ofBijective eT heT).symm.trans (Equiv.ofBijective eP heP)
  have hτV : ∀ i, τV (f i) = g i := fun i ↦ by
    change g ((Equiv.ofBijective f hf).symm (f i)) = g i
    rw [Equiv.ofBijective_symm_apply_apply]
  have hτE : ∀ k, τE (eT k) = eP k := fun k ↦ by
    change eP ((Equiv.ofBijective eT heT).symm (eT k)) = eP k
    rw [Equiv.ofBijective_symm_apply_apply]
  -- the links, both read on `Fin 3`
  have hlinkT : ∀ (k : Fin 2) (i j : Fin 3),
      (CoreSanity.tripod.contract {0}).IsLink (eT k).val (f i).val (f j).val ↔
        i = 0 ∧ j = k.succ ∨ i = k.succ ∧ j = 0 := by
    intro k i j
    have hpf : ∀ (a : Fin 4) (i : Fin 3),
        Quot.mk (CoreSanity.tripod.ContractLink {0}) a = (f i).val ↔ p a = i := by
      intro a i
      constructor
      · intro h
        have := congrArg (Quot.lift p hp) h
        refine this.trans ?_
        fin_cases i <;> rfl
      · rintro rfl
        exact (hmkp a).symm
    rw [contract_isLink]
    constructor
    · rintro ⟨⟨u, v, h, hu, hv⟩, -⟩
      rw [hpf] at hu hv
      subst hu hv
      rcases CoreSanity.tripod_isLink.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        fin_cases k <;> simp [eT, p]
    · intro h
      refine ⟨?_, (eT k).prop.2⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨0, (![1, 2] k : Fin 3).succ, CoreSanity.tripod_isLink.mpr (.inl ⟨rfl, rfl⟩),
          (hpf _ _).mpr rfl, (hpf _ _).mpr ?_⟩
        fin_cases k <;> rfl
      · refine ⟨(![1, 2] k : Fin 3).succ, 0, CoreSanity.tripod_isLink.mpr (.inr ⟨rfl, rfl⟩),
          (hpf _ _).mpr ?_, (hpf _ _).mpr rfl⟩
        fin_cases k <;> rfl
  have hlinkP : ∀ (k : Fin 2) (i j : Fin 3),
      (GenusTwo.pathTree.contract {1}).IsLink (eP k).val (g i).val (g j).val ↔
        i = 0 ∧ j = k.succ ∨ i = k.succ ∧ j = 0 := by
    intro k i j
    have hpg : ∀ (a : Fin 4) (i : Fin 3),
        Quot.mk (GenusTwo.pathTree.ContractLink {1}) a = (g i).val ↔ q a = i := by
      intro a i
      constructor
      · intro h
        have := congrArg (Quot.lift q hq) h
        refine this.trans ?_
        fin_cases i <;> rfl
      · rintro rfl
        exact (hmkq a).symm
    rw [contract_isLink]
    constructor
    · rintro ⟨⟨u, v, h, hu, hv⟩, -⟩
      rw [hpg] at hu hv
      subst hu hv
      rcases ofEnds_isLink.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        fin_cases k <;> simp only [eP] at h1 h2 <;> subst h1 h2 <;> simp [q]
    · intro h
      refine ⟨?_, (eP k).prop.2⟩
      have hl : GenusTwo.pathTree.IsLink (eP k).val ((![0, 2] k : Fin 3).castSucc)
          ((![0, 2] k : Fin 3).succ) := ofEnds_isLink.mpr (.inl ⟨rfl, rfl⟩)
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k
      · exact ⟨_, _, hl.symm, (hpg _ _).mpr rfl, (hpg _ _).mpr rfl⟩
      · exact ⟨_, _, hl, (hpg _ _).mpr rfl, (hpg _ _).mpr rfl⟩
      · exact ⟨_, _, hl, (hpg _ _).mpr rfl, (hpg _ _).mpr rfl⟩
      · exact ⟨_, _, hl.symm, (hpg _ _).mpr rfl, (hpg _ _).mpr rfl⟩
  let τ : (CoreSanity.tripod.contract {0}).Iso (GenusTwo.pathTree.contract {1}) :=
    ⟨τV, τE, fun e x y ↦ by
      obtain ⟨k, rfl⟩ := heT.2 e
      obtain ⟨i, rfl⟩ := hf.2 x
      obtain ⟨j, rfl⟩ := hf.2 y
      rw [hτE, hτV, hτV, hlinkT, hlinkP]⟩
  have hvM : ∀ v, M₀.vertexRel v 0 1 := by
    intro v
    obtain ⟨i, rfl⟩ := hf.2 v
    let y : V(CoreSanity.tripod) := ⟨![1, 2, 3] i, by simp⟩
    have hy : contractVertex {0} y = f i := by
      refine Subtype.ext ?_
      fin_cases i
      · exact (Quot.sound ⟨0, rfl, CoreSanity.tripod_isLink.mpr (.inl ⟨rfl, rfl⟩)⟩).symm
      · rfl
      · rfl
    have hrel : CoreSanity.thetaDatum.vertexRel y 0 1 := by
      refine CoreSanity.thetaV_apply.mpr (.inl ?_)
      change (![1, 2, 3] i : Fin 4) ≠ 0
      fin_cases i <;> decide
    rw [h₀.vertexRel_eq]
    exact (le_iSup₂ (f := fun y (_ : contractVertex {0} y = f i) ↦
      CoreSanity.thetaDatum.vertexRel y) y hy) hrel
  have hvN : ∀ v, N₀.vertexRel v 0 1 := by
    intro v
    obtain ⟨y, hy⟩ : ∃ y : V(GenusTwo.pathTree), contractVertex {1} y = v := by
      obtain ⟨_, a, ha, rfl⟩ := v
      exact ⟨⟨a, ha⟩, rfl⟩
    rw [h₀'.vertexRel_eq]
    exact (le_iSup₂ (f := fun y (_ : contractVertex {1} y = v) ↦
      GenusTwo.dumbbellDatum.vertexRel y) y hy) trivial
  have heM : ∀ e, ¬ M₀.edgeRel e 0 1 := by
    intro e h
    rw [h₀.edgeRel_eq] at h
    exact zero_ne_one (α := Fin 2) h
  have heN : ∀ k, ¬ N₀.edgeRel (eP k) 0 1 := by
    intro k h
    rw [h₀'.edgeRel_eq] at h
    change (![0, 2] k : Fin 3) = 1 ∨ (0 : Fin 2) = 1 at h
    revert h
    revert k
    decide
  refine ⟨⟨0, h0⟩, ⟨1, h1⟩, M₀, N₀, h₀, hg₀, h₀', hg₀',
    ⟨GluingDatum.GenusTwoInternal.isoOfFinTwo τ (fun v ↦ iff_of_true (hvM v) (hvN _))
      fun e ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ := heT.2 e
  refine iff_of_false (heM _) ?_
  change ¬ N₀.edgeRel (τE (eT k)) 0 1
  rw [hτE]
  exact heN k

namespace FDRep

variable {n : ℕ}

/-- **Var26, Theorem 1: connected through codimension 1.** Any two full-dimensional gluing datums of
genus `2n` and degree `n + 1` are joined by a chain of such datums in which neighbours share a
facet. -/
theorem reflTransGen_adj (hn : 1 ≤ n) (P Q : FDRep n) : Relation.ReflTransGen Adj P Q := by
  rcases hn.lt_or_eq with hn2 | rfl
  · -- genus at least 4: both to the caterpillar of loops by Whitehead moves, then swaps
    have hn2 : 2 ≤ n := hn2
    have hCL := caterpillarOfLoops_connected hn2
    have key : ∀ P : FDRep n, ∃ P' : MarkedRep (caterpillarOfLoops (2 * n)) n,
        Relation.ReflTransGen Adj P P'.toFDRep := by
      intro P
      set H := combinatorialType P.datum.graph with hH
      let R : MarkedRep H n :=
        { tree := P.tree, datum := P.datum, isFD := P.isFD, marking := Graph.Iso.refl _ }
      have : Finite V(H) := by rw [hH]; infer_instance
      have : Finite E(H) := by rw [hH]; infer_instance
      obtain ⟨hHc, h3, hg⟩ := R.graph_facts
      obtain ⟨K, hHK, ⟨φ⟩⟩ := exists_reflTransGen_isWhiteheadMove_iso hHc h3 hCL
        (fun x hx ↦ caterpillarOfLoops_degree (by omega) hx)
        (hg.trans (by rw [caterpillarOfLoops_genus (by omega)]; push_cast; ring))
      have walk : ∀ K', Relation.ReflTransGen IsWhiteheadMove H K' →
          ∃ Q : MarkedRep K' n, Relation.ReflTransGen Adj P Q.toFDRep := by
        intro K' hm
        induction hm with
        | refl => exact ⟨R, .refl⟩
        | @tail K₁ K₂ hm₁ hm ih =>
          obtain ⟨Q₁, hQ₁⟩ := ih
          obtain ⟨hV, hE⟩ := reflTransGen_isWhiteheadMove_sets hm₁
          have : Finite V(K₁) := by rw [hV]; infer_instance
          have : Finite E(K₁) := by rw [hE]; infer_instance
          obtain ⟨Q₂, hQ₂⟩ := Q₁.exists_chain_of_isWhiteheadMove hn2 hm
          exact ⟨Q₂, hQ₁.trans hQ₂⟩
      obtain ⟨Q, hQ⟩ := walk K hHK
      exact ⟨Q.mapIso φ, hQ⟩
    obtain ⟨P', hP⟩ := key P
    obtain ⟨Q', hQ⟩ := key Q
    exact hP.trans ((MarkedRep.reflTransGen_caterpillar hn2 P' Q').trans
      (reflTransGen_adj_symm hQ))
  · -- genus 2: the theta graph and the dumbbell
    obtain ⟨s, t, h⟩ := GenusTwo.exists_shareFace_theta_dumbbell
    have hP : P.datum.IsFD 2 := by simpa using P.isFD
    have hQ : Q.datum.IsFD 2 := by simpa using Q.isFD
    rcases hP.nonempty_iso_theta_or_dumbbell with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩ <;>
      rcases hQ.nonempty_iso_theta_or_dumbbell with ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩
    · exact .single (adj_of_iso le_rfl ⟨φ.trans ψ.symm⟩)
    · exact .single ⟨_, _, h.of_iso φ.symm ψ.symm⟩
    · exact .single ⟨_, _, h.symm.of_iso φ.symm ψ.symm⟩
    · exact .single (adj_of_iso le_rfl ⟨φ.trans ψ.symm⟩)

end FDRep

/-! ### Sanity checks -/

/-- The slopes `2, 3, 2` and `2, 1, 2` for genus `4` are both slope sequences and differ by one swap
at `i = 2`; `2, 3, 4` is none. -/
example : IsSlopeSeq 4 (fun j ↦ if j = 2 then 3 else 2) ∧
    IsSlopeSeq 4 (fun j ↦ if j = 2 then 1 else 2) ∧ ¬ IsSlopeSeq 4 (fun j ↦ j + 1) := by
  refine ⟨⟨by simp, by simp, fun i _ _ ↦ by dsimp only; split_ifs <;> omega, fun i h2 h3 ↦ ?_⟩,
    ⟨by simp, by simp, fun i _ _ ↦ by dsimp only; split_ifs <;> omega, fun i h2 h3 ↦ ?_⟩,
    fun h ↦ absurd h.2.1 (by simp)⟩
  all_goals
    obtain rfl | rfl : i = 2 ∨ i = 3 := by omega
    all_goals simp

end DV19
