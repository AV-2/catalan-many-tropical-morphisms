/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.Contract
public import DV19.ForMathlib.Graph.OfEnds
public import DV19.ForMathlib.Graph.IsoDegree
public import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# The trivalent blow-up of a graph

DV19, Lemma 6 (Background/ModuliSpace): a finite connected graph with all valencies at least 3 is,
up to isomorphism, a contraction of a finite connected trivalent graph of the same genus
(`Graph.exists_trivalent_iso_contract`).

Write the graph as `ofEnds ends` on `Fin n`, `Fin m` (`Graph.exists_nonempty_iso_ofEnds_fin`). A
half-edge is a pair `(e, b)`, sitting at the end `(ends e).1` for `b = false` and `(ends e).2` for
`b = true` (`Graph.halfEdgeEnd`); there are `val x` of them at `x`, a loop giving two
(`Graph.card_halfEdgeEnd_eq_degree`). Number them at each `x` by `Fin (n x + 3)`,
`n x = val x - 3` (`Graph.exists_halfEdge_numbering`). Blow `x` up into the path of slots
`(x, 0) – (x, 1) – ⋯ – (x, n x)`, attach the half-edge number `j` to the slot `min (j - 1) (n x)`
(`Graph.blowupSlot`), and let the old edge `e` join the slots of its two half-edges
(`Graph.blowupEnds`, `Graph.blowup`). Every slot is trivalent (`Graph.degree_blowup`), the genus
does not change (`Graph.genus_blowup`), and contracting the path edges gives back the old graph
(`Graph.nonempty_iso_contract_blowup`), so the blow-up is connected (`Graph.Connected.of_contract`).

## Main definitions

* `Graph.halfEdgeEnd`, `Graph.blowupSlot`, `Graph.blowupEnds`, `Graph.blowup`.

## Main statements

* `Graph.degree_blowup`, `Graph.genus_blowup`, `Graph.nonempty_iso_contract_blowup`,
  `Graph.Connected.of_contract`, `Graph.exists_trivalent_iso_contract`.
-/

@[expose] public section

open Finset

namespace Graph

variable {α β : Type*}

/-! ### Half-edges of a graph given by its ends -/

/-- The vertex at which the half-edge `(e, b)` of `ofEnds ends` sits: `(ends e).1` for
`b = false` and `(ends e).2` for `b = true`. -/
def halfEdgeEnd (ends : β → α × α) (h : β × Bool) : α :=
  cond h.2 (ends h.1).2 (ends h.1).1

@[simp]
theorem halfEdgeEnd_false (ends : β → α × α) (e : β) : halfEdgeEnd ends (e, false) = (ends e).1 :=
  rfl

@[simp]
theorem halfEdgeEnd_true (ends : β → α × α) (e : β) : halfEdgeEnd ends (e, true) = (ends e).2 :=
  rfl

/-- There are as many half-edges at `x` as the valency of `x`: a loop gives two. -/
theorem card_halfEdgeEnd_eq_degree [Fintype β] [DecidableEq α] (ends : β → α × α) (x : α) :
    Fintype.card {h : β × Bool // halfEdgeEnd ends h = x} = (ofEnds ends).degree x := by
  rw [Fintype.card_subtype, card_filter, degree_ofEnds, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.sum_bool]
  exact add_comm _ _

/-- If all valencies of `ofEnds ends` are at least 3, the half-edges at each vertex `x` can be
numbered by `Fin (n x + 3)`, with `n x + 3` the valency of `x`. -/
theorem exists_halfEdge_numbering [Finite β] {ends : β → α × α}
    (hd : ∀ x, 3 ≤ (ofEnds ends).degree x) :
    ∃ (n : α → ℕ) (σ : β × Bool ≃ Σ x, Fin (n x + 3)), ∀ h, (σ h).1 = halfEdgeEnd ends h := by
  classical
  have := Fintype.ofFinite β
  have hcard : ∀ x, Fintype.card {h : β × Bool // halfEdgeEnd ends h = x} =
      (ofEnds ends).degree x - 3 + 3 := fun x ↦ by
    have := hd x
    exact (Fintype.card_congr (Equiv.refl _)).trans
      ((card_halfEdgeEnd_eq_degree ends x).trans (by omega))
  exact ⟨fun x ↦ (ofEnds ends).degree x - 3, (Equiv.sigmaFiberEquiv (halfEdgeEnd ends)).symm.trans
    (Equiv.sigmaCongrRight fun x ↦ Fintype.equivFinOfCardEq (hcard x)), fun _ ↦ rfl⟩

/-! ### The trivalent blow-up -/

/-- The slot of the path `0 – 1 – ⋯ – n` that the half-edge number `j` of `n + 3` is attached to:
`min (j - 1) n`, so that the half-edges `0, 1` go to the slot `0`, the last two to the slot `n`,
and each other one to a slot of its own. -/
def blowupSlot (n : ℕ) (j : Fin (n + 3)) : Fin (n + 1) :=
  ⟨min (j.val - 1) n, by omega⟩

/-- Each slot of the path `0 – 1 – ⋯ – n` meets three edges: two half-edges and one path edge at
an end slot (or three half-edges if `n = 0`), one half-edge and two path edges inside. -/
theorem blowupSlot_count (n : ℕ) (i : Fin (n + 1)) :
    ((∑ j : Fin (n + 3), if blowupSlot n j = i then 1 else 0) +
      ∑ k : Fin n, ((if k.castSucc = i then 1 else 0) + if k.succ = i then 1 else 0)) = 3 := by
  have hi := i.isLt
  simp only [Fin.ext_iff, blowupSlot, Fin.val_castSucc, Fin.val_succ]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if min (j - 1) n = (i : ℕ) then 1 else 0),
    Fin.sum_univ_eq_sum_range
      (fun k ↦ (if k = (i : ℕ) then 1 else 0) + if k + 1 = (i : ℕ) then 1 else 0),
    sum_range_succ, sum_range_succ', sum_add_distrib]
  have h₁ : ∑ j ∈ range (n + 1), (if min (j + 1 - 1) n = (i : ℕ) then 1 else 0) = 1 := by
    have : ∀ j ∈ range (n + 1), (if min (j + 1 - 1) n = (i : ℕ) then 1 else 0) =
        if j = (i : ℕ) then 1 else 0 := fun j hj ↦ by
      rw [mem_range] at hj
      rw [Nat.add_sub_cancel, min_eq_left (by omega)]
    rw [sum_congr rfl this, sum_ite_eq']
    simp [hi]
  have h₂ : ∑ k ∈ range n, (if k = (i : ℕ) then 1 else 0) = if (i : ℕ) < n then 1 else 0 := by
    rw [sum_ite_eq']
    simp
  have h₃ : ∑ k ∈ range n, (if k + 1 = (i : ℕ) then 1 else 0) =
      if (i : ℕ) = 0 then 0 else 1 := by
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_right_cancel_iff, sum_ite_eq', mem_range]
      simp [show i < n by omega]
  rw [h₁, h₂, h₃]
  split_ifs <;> omega

variable (n : α → ℕ)

/-- The ends of the edges of the trivalent blow-up, for a numbering `σ` of the half-edges: the old
edge `e` joins the slots of its two half-edges, and the path edge `⟨x, k⟩` joins the slots `k`
and `k + 1` over `x`. -/
def blowupEnds (σ : β × Bool → Σ x, Fin (n x + 3)) :
    β ⊕ (Σ x, Fin (n x)) → (Σ x, Fin (n x + 1)) × (Σ x, Fin (n x + 1))
  | .inl e => (⟨(σ (e, false)).1, blowupSlot _ (σ (e, false)).2⟩,
      ⟨(σ (e, true)).1, blowupSlot _ (σ (e, true)).2⟩)
  | .inr p => (⟨p.1, p.2.castSucc⟩, ⟨p.1, p.2.succ⟩)

/-- The trivalent blow-up: each vertex `x` becomes the path of slots `0 – 1 – ⋯ – n x`, and the
half-edge number `j` at `x` is attached to the slot `blowupSlot (n x) j`. Its vertices are the
slots `⟨x, i⟩`, its edges the old edges `inl e` and the path edges `inr ⟨x, k⟩`. -/
def blowup (σ : β × Bool → Σ x, Fin (n x + 3)) : Graph (Σ x, Fin (n x + 1)) (β ⊕ Σ x, Fin (n x)) :=
  ofEnds (blowupEnds n σ)

variable {n}

@[simp]
theorem vertexSet_blowup (σ : β × Bool → Σ x, Fin (n x + 3)) : V(blowup n σ) = Set.univ :=
  rfl

@[simp]
theorem edgeSet_blowup (σ : β × Bool → Σ x, Fin (n x + 3)) : E(blowup n σ) = Set.univ :=
  edgeSet_ofEnds

theorem blowup_isLink {σ : β × Bool → Σ x, Fin (n x + 3)} {f : β ⊕ Σ x, Fin (n x)}
    {u v : Σ x, Fin (n x + 1)} :
    (blowup n σ).IsLink f u v ↔ (u = (blowupEnds n σ f).1 ∧ v = (blowupEnds n σ f).2) ∨
      (u = (blowupEnds n σ f).2 ∧ v = (blowupEnds n σ f).1) :=
  Iff.rfl

/-- A sum over `Σ y, Fin (k y)` of the indicator of `⟨y, g y j⟩ = ⟨x, i⟩` only sees the fibre
over `x`. -/
private theorem sum_ite_sigma_mk_eq [Fintype α] [DecidableEq α] {k l : α → ℕ}
    (g : ∀ y, Fin (k y) → Fin (l y)) (x : α) (i : Fin (l x)) :
    (∑ s : Σ y, Fin (k y), if (⟨s.1, g s.1 s.2⟩ : Σ y, Fin (l y)) = ⟨x, i⟩ then 1 else 0) =
      ∑ j : Fin (k x), if g x j = i then 1 else 0 := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    exact sum_eq_zero fun j _ ↦ by simp [hy]
  · simp

/-- Summing over the half-edges `(e, false)`, `(e, true)` of all edges `e`. -/
private theorem sum_comp_halfEdge [Fintype β] {γ : Type*} [Fintype γ] (σ : β × Bool ≃ γ)
    (F : γ → ℕ) : ∑ e, (F (σ (e, false)) + F (σ (e, true))) = ∑ s, F s := by
  rw [← Equiv.sum_comp σ F, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.sum_bool]
  exact add_comm _ _

/-- The blow-up is trivalent. -/
theorem degree_blowup [Finite α] [Finite β] (σ : β × Bool ≃ Σ x, Fin (n x + 3))
    (v : Σ x, Fin (n x + 1)) : (blowup n σ).degree v = 3 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  obtain ⟨x, i⟩ := v
  rw [blowup, degree_ofEnds, Fintype.sum_sum_type]
  refine Eq.trans ?_ (blowupSlot_count (n x) i)
  congr 1
  · exact (sum_comp_halfEdge σ fun s ↦
      if (⟨s.1, blowupSlot (n s.1) s.2⟩ : Σ y, Fin (n y + 1)) = ⟨x, i⟩ then 1 else 0).trans
      (sum_ite_sigma_mk_eq (fun y ↦ blowupSlot (n y)) x i)
  · rw [sum_add_distrib, sum_add_distrib]
    exact congrArg₂ (· + ·) (sum_ite_sigma_mk_eq (fun y (k : Fin (n y)) ↦ k.castSucc) x i)
      (sum_ite_sigma_mk_eq (fun y (k : Fin (n y)) ↦ k.succ) x i)

/-- The blow-up has the genus `|E| - |V| + 1` of the old graph: it has `∑ n x` more edges and
`∑ n x` more vertices. -/
theorem genus_blowup [Fintype α] [Fintype β] (σ : β × Bool → Σ x, Fin (n x + 3)) :
    (blowup n σ).genus = (Fintype.card β : ℤ) - Fintype.card α + 1 := by
  rw [blowup, genus_ofEnds, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  push_cast
  omega

/-! ### Contracting the path edges of the blow-up -/

/-- The path edges link slots over the same vertex. -/
theorem fst_eq_of_contractLink_blowup {σ : β × Bool → Σ x, Fin (n x + 3)}
    {u v : Σ x, Fin (n x + 1)} (h : (blowup n σ).ContractLink (Set.range Sum.inr) u v) :
    u.1 = v.1 := by
  obtain ⟨_, ⟨⟨y, k⟩, rfl⟩, hl⟩ := h
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- The vertex of the old graph under a vertex of the blow-up with its path edges contracted. -/
def blowupProj (σ : β × Bool → Σ x, Fin (n x + 3)) :
    Quot ((blowup n σ).ContractLink (Set.range Sum.inr)) → α :=
  Quot.lift Sigma.fst fun _ _ h ↦ fst_eq_of_contractLink_blowup h

@[simp]
theorem blowupProj_mk (σ : β × Bool → Σ x, Fin (n x + 3)) (p : Σ x, Fin (n x + 1)) :
    blowupProj σ (Quot.mk _ p) = p.1 :=
  rfl

/-- Contracting the path edges identifies all the slots over a vertex. -/
theorem blowup_mk_eq_mk_zero {σ : β × Bool → Σ x, Fin (n x + 3)} {p : Σ x, Fin (n x + 1)}
    {x : α} (h : p.1 = x) :
    Quot.mk ((blowup n σ).ContractLink (Set.range Sum.inr)) p = Quot.mk _ ⟨x, 0⟩ := by
  obtain ⟨y, i⟩ := p
  subst h
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    have hl : (blowup n σ).IsLink (.inr ⟨y, k⟩) ⟨y, k.castSucc⟩ ⟨y, k.succ⟩ :=
      blowup_isLink.mpr (.inl ⟨rfl, rfl⟩)
    exact (mk_eq_mk_of_isLink (S := Set.range Sum.inr) ⟨⟨y, k⟩, rfl⟩ hl).symm

/-- Contracting the path edges of the blow-up gives back the old graph. -/
theorem nonempty_iso_contract_blowup {ends : β → α × α} {σ : β × Bool → Σ x, Fin (n x + 3)}
    (hσ : ∀ h, (σ h).1 = halfEdgeEnd ends h) :
    Nonempty ((ofEnds ends).Iso ((blowup n σ).contract (Set.range Sum.inr))) := by
  refine nonempty_iso_ofEnds
    (f := fun x ↦ Quot.mk ((blowup n σ).ContractLink (Set.range Sum.inr)) ⟨x, 0⟩)
    (g := Sum.inl) (fun x y h ↦ congrArg (blowupProj σ) h) Sum.inl_injective ?_ ?_ fun e ↦ ?_
  · ext X
    rw [vertexSet_contract, vertexSet_blowup, Set.image_univ]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, (blowup_mk_eq_mk_zero rfl).symm⟩
  · rw [edgeSet_contract, edgeSet_blowup, ← Set.compl_eq_univ_sdiff, Set.compl_range_inr]
  · rw [contract_isLink]
    exact ⟨⟨_, _, blowup_isLink.mpr (.inl ⟨rfl, rfl⟩), blowup_mk_eq_mk_zero (hσ (e, false)),
      blowup_mk_eq_mk_zero (hσ (e, true))⟩, fun ⟨_, hq⟩ ↦ Sum.inr_ne_inl hq⟩

end Graph

namespace Graph

variable {α β : Type*} {G : Graph α β} {S : Set β}

/-- A graph is connected if a contraction of it is: vertices with joined images are joined, the
vertices over one vertex of `G / S` being joined by edges of `S`. -/
theorem Connected.of_contract (h : (G.contract S).Connected) : G.Connected := by
  obtain ⟨_, x, hx, rfl⟩ := h.nonempty
  refine connected_iff_forall_reachable.mpr ⟨⟨x, hx⟩, fun a b ha hb ↦ ?_⟩
  have key := reachable_deleteEdges_contract_iff (G := G) (S := S) (D := ∅)
    (Set.empty_disjoint S) ha (b := b)
  rw [deleteEdges_empty, deleteEdges_empty] at key
  exact key.mp (h.reachable ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)

/-- A finite graph is isomorphic to a graph on `Fin n` with edges `Fin m`, given by its ends. -/
theorem exists_nonempty_iso_ofEnds_fin (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    ∃ (n m : ℕ) (ends : Fin m → Fin n × Fin n), Nonempty ((ofEnds ends).Iso G) := by
  obtain ⟨n, ⟨eV⟩⟩ := Finite.exists_equiv_fin V(G)
  obtain ⟨m, ⟨eE⟩⟩ := Finite.exists_equiv_fin E(G)
  have h : ∀ e : E(G), ∃ p : V(G) × V(G), G.IsLink e p.1 p.2 := fun e ↦ by
    obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet e.prop
    exact ⟨(⟨x, hl.left_mem⟩, ⟨y, hl.right_mem⟩), hl⟩
  choose p hp using h
  refine ⟨n, m, fun i ↦ (eV (p (eE.symm i)).1, eV (p (eE.symm i)).2),
    nonempty_iso_ofEnds (f := fun i ↦ (eV.symm i).val) (g := fun i ↦ (eE.symm i).val)
      (Subtype.val_injective.comp eV.symm.injective)
      (Subtype.val_injective.comp eE.symm.injective) ?_ ?_ fun i ↦ ?_⟩
  · ext x
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eV.symm i).prop, fun hx ↦ ⟨eV ⟨x, hx⟩, by simp⟩⟩
  · ext e
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eE.symm i).prop, fun he ↦ ⟨eE ⟨e, he⟩, by simp⟩⟩
  · simpa using hp (eE.symm i)

/-- A finite connected graph `H₀` all of whose valencies are at least 3 is, up to isomorphism, the
contraction `H / S` of a finite connected trivalent graph `H` of the same genus along a set `S` of
edges of `H` (the trivalent blow-up of `H₀` and its path edges). `H` lives in `Type`. -/
theorem exists_trivalent_iso_contract {α₀ β₀ : Type*} (H₀ : Graph α₀ β₀) [Finite V(H₀)]
    [Finite E(H₀)] (hc : H₀.Connected) (h3 : ∀ x ∈ V(H₀), 3 ≤ H₀.degree x) :
    ∃ (α β : Type) (H : Graph α β) (S : Set β), V(H).Finite ∧ E(H).Finite ∧ H.Connected ∧
      S ⊆ E(H) ∧ H.genus = H₀.genus ∧ (∀ x ∈ V(H), H.degree x = 3) ∧
      Nonempty ((H.contract S).Iso H₀) := by
  obtain ⟨n, m, ends, ⟨φ⟩⟩ := exists_nonempty_iso_ofEnds_fin H₀
  have hd : ∀ x, 3 ≤ (ofEnds ends).degree x := fun x ↦ by
    rw [← φ.degree_vertexEquiv ⟨x, Set.mem_univ x⟩]
    exact h3 _ (φ.vertexEquiv _).prop
  obtain ⟨k, σ, hσ⟩ := exists_halfEdge_numbering hd
  obtain ⟨ψ⟩ := nonempty_iso_contract_blowup (n := k) hσ
  refine ⟨_, _, blowup k σ, Set.range Sum.inr, Set.toFinite _, Set.toFinite _,
    Connected.of_contract (ψ.connected_iff.mpr (φ.connected_iff.mp hc)),
    by simp, ?_, fun v _ ↦ degree_blowup σ v, ⟨ψ.symm.trans φ⟩⟩
  have hφg : H₀.genus = (ofEnds ends).genus := by
    simp only [genus_def, ← Nat.card_coe_set_eq, Nat.card_congr φ.edgeEquiv,
      Nat.card_congr φ.vertexEquiv]
  rw [genus_blowup, ← genus_ofEnds (ends := ends), hφg]

end Graph

open Graph

/-! ### Sanity examples -/

section Examples

open Graph

/-- Degenerate: both half-edges of a loop sit at its vertex. -/
example : halfEdgeEnd (fun _ : Fin 1 ↦ ((0 : Fin 1), (0 : Fin 1))) (0, false) =
    halfEdgeEnd (fun _ : Fin 1 ↦ ((0 : Fin 1), (0 : Fin 1))) (0, true) :=
  rfl

/-- The two half-edges of an edge between two vertices sit at its two ends. -/
example : halfEdgeEnd (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : Fin 2))) (0, false) ≠
    halfEdgeEnd (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : Fin 2))) (0, true) := by
  decide

/-- Degenerate: at a trivalent vertex (`n = 0`) all three half-edges go to the one slot. -/
example : ∀ j : Fin 3, blowupSlot 0 j = 0 := by
  decide

/-- At a vertex of valency 5 (`n = 2`) the half-edges `0, 1` go to the slot `0`, `2` to the slot
`1`, and `3, 4` to the slot `2`. -/
example : (List.finRange 5).map (blowupSlot 2) = [0, 0, 1, 2, 2] := by
  decide

/-- Degenerate: blowing up a vertex of valency 3 changes nothing, so a loop stays a loop. -/
example : (blowup (fun _ : Fin 1 ↦ 0) (fun h : Fin 1 × Bool ↦ ⟨0, cond h.2 1 0⟩)).IsLink
    (.inl 0) ⟨0, 0⟩ ⟨0, 0⟩ :=
  blowup_isLink.mpr (.inl ⟨rfl, rfl⟩)

/-- A path edge of the blow-up joins two consecutive slots over the same vertex. -/
example : (blowup (fun _ : Fin 1 ↦ 1) (fun h : Fin 1 × Bool ↦ ⟨0, cond h.2 3 0⟩)).IsLink
    (.inr ⟨0, 0⟩) ⟨0, 0⟩ ⟨0, 1⟩ :=
  blowup_isLink.mpr (.inl ⟨rfl, rfl⟩)

/-- The path edge `⟨0, 0⟩` does not join the slot `0` to itself. -/
example : ¬ (blowup (fun _ : Fin 1 ↦ 1) (fun h : Fin 1 × Bool ↦ ⟨0, cond h.2 3 0⟩)).IsLink
    (.inr ⟨0, 0⟩) ⟨0, 0⟩ ⟨0, 0⟩ := by
  rw [blowup_isLink]
  decide

end Examples
