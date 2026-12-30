/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.SplitUnique
public import DV19.Deformation.WallIso
public import DV19.PartIII.Positions

/-!
# The split of `H(N)` at a wall of the second kind

Var26, §5.1 (L1194, L1229–1234). At a limit `M₀` that loses one edge of `H`
(`|E(H₀)| + 1 = |E(H)|`), a member `N` of `P*(M₀)` has one edge `h₁` of `H(N)` above its contracted
edge (`DV19.GluingDatum.IsLimit.existsUnique_subset_edgesAbove`). This file reads `H(N)` off the
limit and the split:
* F2b: `H(N) / h₁ ≅ H(M₀)`, the chain `c` going to the chains of `G₀` whose edges, carried by `f`
  and lifted to `G_N`, lie in `c` (`DV19.GluingDatum.CompatibleMember.exists_contract_iso`);
* F2a, F2c: `h₁` is not a loop, and with `N` split by `S` at the 4-valent vertex `A`, an edge
  `c ≠ h₁` of `H(N)` meets the end `u₁` of `h₁` on the side of `S` exactly when an edge of `G₀`
  at `A` in `S` is lifted into `c` (`DV19.GluingDatum.CompatibleMember.HasSplitVia.exists_ends`).

With the resolution uniqueness (`Graph.Iso.exists_iso_of_contract`) these fix `H(N)` as a marked
graph by the Type of `N`:
-/

@[expose] public section

open Graph

namespace DV19

/-! ### A path through a fibre, and its chains

Auxiliary, for F2c. A path `B 0 – e 0 – B 1 – ⋯ – B n` in `G` with further edges `lift x` attached
at the vertices `B (att x)`, and no other edges of `G̃` at its vertices: the fibre of a picture
(`DV19.GluingDatum.CompatibleMember.HasPictureVia`). -/

namespace NWallInternal

variable {α β X : Type*} {G : Graph α β} {n : ℕ} {B : Fin (n + 1) → α} {e : Fin n → β}
  {att : X → Fin (n + 1)} {lift : X → β}

/-- Along a stretch of the path whose inner vertices are divalent in `G̃`, the edges lie in one
chain. -/
theorem mem_chain_of_run (hl : ∀ j, G.IsLink (e j) (B j.castSucc) (B j.succ))
    (hed : ∀ j, e j ∈ E(G.deleteDangling)) (k j : Fin n) (hkj : k.val ≤ j.val)
    (hdiv : ∀ a : Fin (n + 1), k.val < a.val → a.val ≤ j.val →
      G.deleteDangling.degree (B a) = 2) :
    e j ∈ chain G (e k) := by
  have hnd : ∀ j, ¬ G.IsDanglingEdge (e j) := fun j ↦ by
    have := hed j
    rw [edgeSet_deleteDangling] at this
    exact this.2
  obtain ⟨d, hd⟩ : ∃ d, j.val = k.val + d := ⟨j.val - k.val, by omega⟩
  induction d generalizing j with
  | zero =>
    rw [show j = k from Fin.ext (by omega)]
    exact mem_chain_self (hed k)
  | succ d ih =>
    set j' : Fin n := ⟨k.val + d, by omega⟩
    have hjj : j'.succ = j.castSucc := Fin.ext (by simp [j']; omega)
    refine mem_chain_of_inc_of_mem (hdiv j.castSucc (by simp; omega) (by simp))
      (ih j' (by simp [j']) (fun a h1 h2 ↦ hdiv a h1 (by simp [j'] at h2; omega)) rfl)
      (deleteDangling_inc_iff.mpr ⟨hjj ▸ (hl j').inc_right, hnd j'⟩)
      (deleteDangling_inc_iff.mpr ⟨(hl j).inc_left, hnd j⟩)

/-- A stretch of the path between two vertices that are not divalent in `G̃`, with nothing
attached strictly between them, contains the chain of its first edge. -/
theorem chain_subset_of_segment (hl : ∀ j, G.IsLink (e j) (B j.castSucc) (B j.succ))
    (hcases : ∀ a ε, G.deleteDangling.Inc ε (B a) →
      (∃ j : Fin n, (j.castSucc = a ∨ j.succ = a) ∧ ε = e j) ∨ ∃ x, att x = a ∧ ε = lift x)
    (k : Fin n) (l : Fin (n + 1)) (hkl : k.val < l.val)
    (hk : G.deleteDangling.degree (B k.castSucc) ≠ 2) (hl' : G.deleteDangling.degree (B l) ≠ 2)
    (hnone : ∀ x, ¬ (k.val < (att x).val ∧ (att x).val < l.val)) :
    chain G (e k) ⊆ {ε | ∃ j : Fin n, k.val ≤ j.val ∧ j.val < l.val ∧ ε = e j} := by
  refine chain_subset_of_forall_chainStep ?_ ⟨k, le_rfl, hkl, rfl⟩
  rintro _ φ ⟨v, hv2, hεv, hφv⟩ ⟨j, hj₀, hj₁, rfl⟩
  obtain ⟨c, rfl, hc₀, hc₁⟩ : ∃ c : Fin (n + 1), v = B c ∧ k.val ≤ c.val ∧ c.val ≤ l.val := by
    rcases (deleteDangling_inc_iff.mp hεv).1.eq_or_eq_of_isLink (hl j) with h' | h'
    · exact ⟨_, h', by simp; omega, by simp; omega⟩
    · exact ⟨_, h', by simp; omega, by simp; omega⟩
  have hc₀' : k.val < c.val := lt_of_le_of_ne hc₀ fun h' ↦
    hk (by rwa [show k.castSucc = c from Fin.ext (by simp; omega)])
  have hc₁' : c.val < l.val := lt_of_le_of_ne hc₁ fun h' ↦
    hl' (by rwa [show l = c from Fin.ext h'.symm])
  rcases hcases c φ hφv with ⟨j', hj', rfl⟩ | ⟨x, hx, -⟩
  · refine ⟨j', ?_, ?_, rfl⟩ <;>
      rcases hj' with h' | h' <;> rw [Fin.ext_iff] at h' <;> simp at h' <;> omega
  · exact absurd ⟨hx ▸ hc₀', hx ▸ hc₁'⟩ (hnone x)

/-- An inner vertex of the path is on two of its edges. -/
theorem card_filter_inner (a : Fin (n + 1)) (h0 : 0 < a.val) (hn : a.val < n) :
    (Finset.univ.filter fun j : Fin n ↦ j.castSucc = a ∨ j.succ = a).card = 2 := by
  rw [Finset.card_eq_two]
  refine ⟨⟨a.val - 1, by omega⟩, ⟨a.val, hn⟩, by simp [Fin.ext_iff]; omega, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  omega

/-- The first vertex of a path with an edge is on one of its edges. -/
theorem card_filter_zero (hn : 0 < n) :
    (Finset.univ.filter fun j : Fin n ↦ j.castSucc = (0 : Fin (n + 1)) ∨ j.succ = 0).card =
      1 := by
  rw [Finset.card_eq_one]
  refine ⟨⟨0, hn⟩, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
  omega

open Finset in
/-- F2c on one side, for a path through a fibre. Let `e j₀` start at `B i₀` (`i₀ = j₀.castSucc`),
of valency 3 in `G̃`, with exactly two edges attached at or before `i₀`, and let the chain of
`e j₀` be the only edge of `H` made of edges of `Ab`, a set containing the path. Then an edge
`c ≠ chain (e j₀)` of `H` meets `B i₀` exactly when an edge attached at or before `i₀` lies in
`c`. If `i₀ > 0`, one edge `xa` is attached before `i₀`, at `B 0` (an attachment at an inner
vertex would cut off a second chain of `Ab`, `DV19.NWallInternal.chain_subset_of_segment`), and
its chain runs along the path to `B i₀` (`DV19.NWallInternal.mem_chain_of_run`). -/
theorem inc_iff_of_left [Finite V(G)] [Finite E(G)] [Fintype X] (hG : G.Connected)
    (hg : 2 ≤ G.genus) (he : Function.Injective e)
    (hl : ∀ j, G.IsLink (e j) (B j.castSucc) (B j.succ))
    (hed : ∀ j, e j ∈ E(G.deleteDangling)) (hlift : ∀ x, lift x ∈ E(G.deleteDangling))
    (hatt : ∀ x, G.Inc (lift x) (B (att x)))
    (hcases : ∀ a ε, G.deleteDangling.Inc ε (B a) →
      (∃ j : Fin n, (j.castSucc = a ∨ j.succ = a) ∧ ε = e j) ∨ ∃ x, att x = a ∧ ε = lift x)
    (hdeg : ∀ a, G.deleteDangling.degree (B a) =
      (univ.filter fun j : Fin n ↦ j.castSucc = a ∨ j.succ = a).card +
        (univ.filter fun x ↦ att x = a).card)
    {Ab : Set β} (heAb : ∀ j, e j ∈ Ab) (j₀ : Fin n)
    (hAb : ∀ c ∈ E(combinatorialType G), c ⊆ Ab → c = chain G (e j₀))
    (h3 : G.deleteDangling.degree (B j₀.castSucc) = 3)
    (hcount : (univ.filter fun x ↦ att x ≤ j₀.castSucc).card = 2)
    {c : Set β} (hc : c ∈ E(combinatorialType G)) (hc₁ : c ≠ chain G (e j₀)) :
    (combinatorialType G).Inc c (B j₀.castSucc) ↔ ∃ x, att x ≤ j₀.castSucc ∧ lift x ∈ c := by
  classical
  set i₀ := j₀.castSucc with hi₀
  have hnd : ∀ j, ¬ G.IsDanglingEdge (e j) := fun j ↦ by
    have := hed j
    rw [edgeSet_deleteDangling] at this
    exact this.2
  have hndl : ∀ x, ¬ G.IsDanglingEdge (lift x) := fun x ↦ by
    have := hlift x
    rw [edgeSet_deleteDangling] at this
    exact this.2
  have hessV : (essentialVertices G).Finite :=
    (Set.toFinite V(G)).subset fun _ h ↦ vertexSet_deleteDangling_subset h.1
  have hess₀ : B i₀ ∈ essentialVertices G :=
    ⟨(deleteDangling_inc_iff.mpr ⟨(hl j₀).inc_left, hnd j₀⟩).vertex_mem, by rw [h3]; decide⟩
  -- `c` is a chain, and meets `B i₀` through one of its edges
  obtain ⟨ε₀, hε₀, rfl⟩ := exists_eq_chain_of_mem_edgeSet hc
  have hcfin : (chain G ε₀).Finite := (Set.toFinite E(G)).subset (chain_subset_edgeSet _)
  rw [inc_combinatorialType_chain_iff hG hg hε₀]
  rw [show B i₀ ∈ chainEnds G (chain G ε₀) ↔ ∃ ε ∈ chain G ε₀, G.deleteDangling.Inc ε (B i₀) from
    ⟨exists_inc_of_mem_chainEnds, fun ⟨ε, hε, hi⟩ ↦ mem_chainEnds_of_inc hcfin hessV hε hess₀ hi⟩]
  have hne : ∀ j, j.castSucc = i₀ → e j ∉ chain G ε₀ := by
    intro j hj hmem
    obtain rfl : j = j₀ := Fin.castSucc_injective _ hj
    exact hc₁ (chain_eq_of_mem hmem).symm
  by_cases hz : j₀.val = 0
  · -- `i₀ = 0`: only `e j₀` and the attached edges meet `B i₀`
    constructor
    · rintro ⟨ε, hε, hi⟩
      rcases hcases i₀ ε hi with ⟨j, hj | hj, rfl⟩ | ⟨x, hx, rfl⟩
      · exact absurd hε (hne j hj)
      · exfalso
        rw [Fin.ext_iff] at hj
        simp [i₀] at hj
        omega
      · exact ⟨x, hx.le, hε⟩
    · rintro ⟨x, hx, hxc⟩
      have hxi : att x = i₀ := le_antisymm hx (by rw [Fin.le_def]; simp [i₀, hz])
      exact ⟨lift x, hxc, deleteDangling_inc_iff.mpr ⟨hxi ▸ hatt x, hndl x⟩⟩
  · -- `0 < i₀`
    have hpos : 0 < i₀.val := by simp [i₀]; omega
    have hlt : i₀.val < n := by simp [i₀]
    have h1 : (univ.filter fun x ↦ att x = i₀).card = 1 := by
      have := hdeg i₀
      rw [h3, card_filter_inner i₀ hpos hlt] at this
      omega
    have hsplit : (univ.filter fun x ↦ att x ≤ i₀) =
        (univ.filter fun x ↦ att x < i₀) ∪ (univ.filter fun x ↦ att x = i₀) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_union]
      exact le_iff_lt_or_eq
    have hdisj : Disjoint (univ.filter fun x ↦ att x < i₀) (univ.filter fun x ↦ att x = i₀) := by
      rw [Finset.disjoint_filter]
      intro x _ h h'
      exact absurd h (h' ▸ lt_irrefl _)
    have h1' : (univ.filter fun x ↦ att x < i₀).card = 1 := by
      have := Finset.card_union_of_disjoint hdisj
      rw [← hsplit, hcount, h1] at this
      omega
    obtain ⟨xa, hxa⟩ := Finset.card_eq_one.mp h1'
    have hxa' : ∀ x, att x < i₀ ↔ x = xa := fun x ↦ by
      have := congrArg (x ∈ ·) hxa
      simpa using this
    -- `xa` is attached at `B 0`
    have hxa0 : (att xa).val = 0 := by
      by_contra h0
      have hlt' := Fin.lt_def.mp ((hxa' xa).mpr rfl)
      set k : Fin n := ⟨(att xa).val, by omega⟩
      have hkc : k.castSucc = att xa := Fin.ext (by simp [k])
      have hk : G.deleteDangling.degree (B k.castSucc) ≠ 2 := by
        rw [hkc, hdeg, card_filter_inner _ (by omega) (by omega)]
        have : 0 < (univ.filter fun x ↦ att x = att xa).card := Finset.card_pos.mpr ⟨xa, by simp⟩
        omega
      have hsub := NWallInternal.chain_subset_of_segment hl hcases k i₀ (by simpa [k] using hlt')
        hk (by rw [h3]; decide) (fun x ⟨h₁, h₂⟩ ↦ by
          obtain rfl := (hxa' x).mp (Fin.lt_def.mpr h₂)
          simp [k] at h₁)
      have hcAb := hAb _ (chain_mem_edgeSet_combinatorialType hG hg (hed k)) fun ε hε ↦ by
        obtain ⟨j, -, -, rfl⟩ := hsub hε
        exact heAb j
      have hmem : e j₀ ∈ chain G (e k) := hcAb ▸ mem_chain_self (hed j₀)
      obtain ⟨j, -, hj, hjj⟩ := hsub hmem
      obtain rfl := he hjj
      simp [i₀] at hj
    have hn0 : 0 < n := by omega
    have hatt0 : ∀ x, (att x).val = 0 ↔ x = xa := fun x ↦
      ⟨fun h ↦ (hxa' x).mp (Fin.lt_def.mpr (by omega)), fun h ↦ h ▸ hxa0⟩
    -- `B 0` is divalent: the first edge of the path and `xa`
    have hdiv0 : G.deleteDangling.degree (B (⟨0, hn0⟩ : Fin n).castSucc) = 2 := by
      rw [show (⟨0, hn0⟩ : Fin n).castSucc = 0 from rfl, hdeg, card_filter_zero hn0]
      have : (univ.filter fun x ↦ att x = 0) = {xa} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton, ← hatt0, Fin.ext_iff,
          Fin.val_zero]
      rw [this, card_singleton]
    -- the inner vertices before `i₀` are divalent
    have hdiv : ∀ a : Fin (n + 1), 0 < a.val → a.val < i₀.val →
        G.deleteDangling.degree (B a) = 2 := by
      intro a h0 ha
      rw [hdeg, card_filter_inner a h0 (by omega)]
      have : (univ.filter fun x ↦ att x = a) = ∅ := by
        ext x
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hx
        have := (hatt0 x).mpr ((hxa' x).mp (by rw [hx]; exact Fin.lt_def.mpr ha))
        rw [hx] at this
        omega
      rw [this, card_empty]
    -- the chain of `xa` runs along the path to `B i₀`
    set j₁ : Fin n := ⟨i₀.val - 1, by omega⟩
    have hj₁succ : j₁.succ = i₀ := Fin.ext (by simp [j₁]; omega)
    have hrun : e j₁ ∈ chain G (e ⟨0, hn0⟩) :=
      NWallInternal.mem_chain_of_run hl hed _ _ (by simp [j₁]) fun a h1 h2 ↦
        hdiv a h1 (by simp [j₁] at h2; omega)
    have hxae : lift xa ∈ chain G (e ⟨0, hn0⟩) :=
      mem_chain_of_inc hdiv0 (deleteDangling_inc_iff.mpr ⟨(hl _).inc_left, hnd _⟩)
        (deleteDangling_inc_iff.mpr ⟨by
          rw [show (⟨0, hn0⟩ : Fin n).castSucc = att xa from Fin.ext (by simp [hxa0])]
          exact hatt xa, hndl xa⟩)
    constructor
    · rintro ⟨ε, hε, hi⟩
      rcases hcases i₀ ε hi with ⟨j, hj | hj, rfl⟩ | ⟨x, hx, rfl⟩
      · exact absurd hε (hne j hj)
      · obtain rfl : j = j₁ := Fin.succ_injective _ (hj.trans hj₁succ.symm)
        refine ⟨xa, ((hxa' xa).mpr rfl).le, ?_⟩
        rw [← chain_eq_of_mem hε, chain_eq_of_mem hrun]
        exact hxae
      · exact ⟨x, hx.le, hε⟩
    · rintro ⟨x, hx, hxc⟩
      rcases lt_or_eq_of_le hx with hlt' | heq
      · obtain rfl := (hxa' x).mp hlt'
        refine ⟨e j₁, ?_, deleteDangling_inc_iff.mpr ⟨hj₁succ ▸ (hl j₁).inc_right, hnd j₁⟩⟩
        rw [← chain_eq_of_mem hxc, chain_eq_of_mem hxae]
        exact hrun
      · exact ⟨lift x, hxc, deleteDangling_inc_iff.mpr ⟨heq ▸ hatt x, hndl x⟩⟩

open Finset in
/-- F2c on the other side: `DV19.NWallInternal.inc_iff_of_left` for the reversed path. The edge
`e j₁` ends at `B i₁` (`i₁ = j₁.succ`), and an edge `c ≠ chain (e j₁)` of `H` meets `B i₁`
exactly when an edge attached at or after `i₁` lies in `c`. -/
theorem inc_iff_of_right [Finite V(G)] [Finite E(G)] [Fintype X] (hG : G.Connected)
    (hg : 2 ≤ G.genus) (he : Function.Injective e)
    (hl : ∀ j, G.IsLink (e j) (B j.castSucc) (B j.succ))
    (hed : ∀ j, e j ∈ E(G.deleteDangling)) (hlift : ∀ x, lift x ∈ E(G.deleteDangling))
    (hatt : ∀ x, G.Inc (lift x) (B (att x)))
    (hcases : ∀ a ε, G.deleteDangling.Inc ε (B a) →
      (∃ j : Fin n, (j.castSucc = a ∨ j.succ = a) ∧ ε = e j) ∨ ∃ x, att x = a ∧ ε = lift x)
    (hdeg : ∀ a, G.deleteDangling.degree (B a) =
      (univ.filter fun j : Fin n ↦ j.castSucc = a ∨ j.succ = a).card +
        (univ.filter fun x ↦ att x = a).card)
    {Ab : Set β} (heAb : ∀ j, e j ∈ Ab) (j₁ : Fin n)
    (hAb : ∀ c ∈ E(combinatorialType G), c ⊆ Ab → c = chain G (e j₁))
    (h3 : G.deleteDangling.degree (B j₁.succ) = 3)
    (hcount : (univ.filter fun x ↦ j₁.succ ≤ att x).card = 2)
    {c : Set β} (hc : c ∈ E(combinatorialType G)) (hc₁ : c ≠ chain G (e j₁)) :
    (combinatorialType G).Inc c (B j₁.succ) ↔ ∃ x, j₁.succ ≤ att x ∧ lift x ∈ c := by
  have hj : (Fin.rev j₁).castSucc = Fin.rev j₁.succ := (Fin.rev_succ j₁).symm
  have key := inc_iff_of_left (B := fun a ↦ B a.rev) (e := fun j ↦ e j.rev)
    (att := fun x ↦ (att x).rev) (lift := lift) hG hg
    (fun i j h ↦ Fin.rev_injective (he h))
    (fun j ↦ by simp only [Fin.rev_castSucc, Fin.rev_succ]; exact (hl j.rev).symm)
    (fun j ↦ hed _) hlift (fun x ↦ by simp only [Fin.rev_rev]; exact hatt x)
    (fun a ε hε ↦ by
      rcases hcases (Fin.rev a) ε hε with ⟨j, hj' | hj', rfl⟩ | ⟨x, hx, rfl⟩
      · exact .inl ⟨j.rev, .inr (by rw [← Fin.rev_castSucc, hj', Fin.rev_rev]), by
          rw [Fin.rev_rev]⟩
      · exact .inl ⟨j.rev, .inl (by rw [← Fin.rev_succ, hj', Fin.rev_rev]), by
          rw [Fin.rev_rev]⟩
      · exact .inr ⟨x, by rw [hx, Fin.rev_rev], rfl⟩)
    (fun a ↦ by
      rw [hdeg (Fin.rev a)]
      congr 1
      · refine Finset.card_bij' (fun j _ ↦ j.rev) (fun j _ ↦ j.rev) ?_ ?_
          (fun j _ ↦ Fin.rev_rev j) (fun j _ ↦ Fin.rev_rev j)
        · intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          rcases hj with hj | hj
          · exact .inr (by rw [← Fin.rev_castSucc, hj, Fin.rev_rev])
          · exact .inl (by rw [← Fin.rev_succ, hj, Fin.rev_rev])
        · intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          rcases hj with hj | hj
          · exact .inr (by rw [← hj, Fin.rev_castSucc])
          · exact .inl (by rw [← hj, Fin.rev_succ])
      · congr 1
        ext x
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [← h, Fin.rev_rev]⟩)
    (fun j ↦ heAb _) j₁.rev (by simpa only [Fin.rev_rev] using hAb)
    (by rw [hj, Fin.rev_rev]; exact h3)
    (by simpa only [hj, Fin.rev_le_rev] using hcount) hc (by simpa only [Fin.rev_rev] using hc₁)
  simpa only [hj, Fin.rev_rev, Fin.rev_le_rev] using key

end NWallInternal

namespace GluingDatum

variable {α β : Type*} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

namespace CompatibleMember

variable {L : M.Labelling m m}

omit [(T.contract {t.val}).Loopless] in
/-- F2b (Var26, §5.1, L1194). At a wall of the second kind, `H(N) / h₁ ≅ H(M₀)` for the edge
`h₁` of `H(N)` above the contracted edge: the chain `c ≠ h₁` of `G_N` goes to the chain of `G₀`
made of the edges `e₀` whose image `f e₀` in the limit of `N`, lifted to `G_N`, lies in `c`.
`DV19.isChainLabel_contract` with the one chain `h₁` contracted, then the limit
(`DV19.GluingDatum.IsLimit.contractIso`) and `f`. -/
theorem exists_contract_iso (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    (N : CompatibleMember L M₀) (hN : N.datum.InPStar g M₀) (f : M₀.Iso N.limit)
    {h₁ : E(combinatorialType N.datum.graph)} (hh₁ : h₁.val ⊆ N.datum.edgesAbove N.edge) :
    ∃ Φ : ((combinatorialType N.datum.graph).contract {h₁.val}).Iso
        (combinatorialType M₀.graph),
      ∀ c, (Φ.edgeEquiv c).val = f.graphEdge ⁻¹' (N.isLimit.edgeOver ⁻¹' c.val) := by
  classical
  have hN₀ := N.isLimit
  have := hN₀.loopless_contract
  have : N.datum.graph.Loopless := N.datum.loopless_graph
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite V(N.tree.contract {N.edge.val}) := N.limit.finite_vertexSet.to_subtype
  have : Finite E(N.tree.contract {N.edge.val}) := N.limit.finite_edgeSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite V(N.datum.graph.contract (N.datum.edgesAbove N.edge)) :=
    Finite.of_equiv _ hN₀.contractIso.vertexEquiv.symm
  have : Finite E(N.datum.graph.contract (N.datum.edgesAbove N.edge)) :=
    Finite.of_equiv _ hN₀.contractIso.edgeEquiv.symm
  have hG := N.datum.connected_graph
  have hgN := N.genus_limit hM hg hN f
  have hg2 : 2 ≤ N.datum.graph.genus := by
    have := hN.1.2.1
    have := IsFD.two_le_genus hM
    have := hM.2.2
    omega
  have hgS := hN₀.genus_contract_eq hgN
  -- `h₁` is the only chain of `G` above the contracted edge
  have hcard : Nat.card E(combinatorialType N.limit.graph) + 1 =
      Nat.card E(combinatorialType N.datum.graph) := by
    have h1 := Nat.card_congr f.typeEdgeEquiv
    have h2 : Nat.card E(combinatorialType N.datum.graph) = m := by
      rw [Nat.card_congr N.labelling.source, Nat.card_fin]
    have h3 : Nat.card E(combinatorialType M.graph) = m := by
      rw [Nat.card_congr L.source, Nat.card_fin]
    omega
  obtain ⟨h₁', -, huniq⟩ := hN₀.existsUnique_subset_edgesAbove hgN hcard
  have hZ : ∀ c ∈ E(combinatorialType N.datum.graph), c ∈ ({h₁.val} : Set (Set _)) ↔
      c ⊆ N.datum.edgesAbove N.edge := by
    intro c hc
    refine ⟨fun hc' ↦ by rw [Set.mem_singleton_iff.mp hc']; exact hh₁, fun hcS ↦ ?_⟩
    have e1 := huniq ⟨c, hc⟩ hcS
    have e2 := huniq h₁ hh₁
    exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (e1.trans e2.symm))
  have hgZ := genus_contract_combinatorialType_eq hG hg2 hZ hgS
  have hc := isChainLabel_contract hG hg2 hgS hZ hgZ
  -- carried to `G₀` by the limit and `f`
  set χ : (N.datum.graph.contract (N.datum.edgesAbove N.edge)).Iso M₀.graph :=
    hN₀.contractIso.trans f.symm.toGraphIso with hχ
  have : Nonempty (Σ y : V(T.contract {t.val}), Quotient (M₀.vertexRel y)) := by
    obtain ⟨x, -⟩ := M₀.connected_graph.nonempty
    exact ⟨x⟩
  obtain ⟨σ₂, lab₂, hc₂, -, hlab₂⟩ := hc.exists_of_iso_deleteDangling (χ.deleteDangling hG.contract)
  refine ⟨hc₂.iso, fun c ↦ ?_⟩
  -- the edge of `G̃` over `e₀`
  have hover : ∀ e₀ (he₀ : e₀ ∈ E(M₀.graph.deleteDangling)),
      ∃ he : N.isLimit.edgeOver (f.graphEdge e₀) ∈
          E((N.datum.graph.contract (N.datum.edgesAbove N.edge)).deleteDangling),
        lab₂ e₀ = chain N.datum.graph (N.isLimit.edgeOver (f.graphEdge e₀)) := by
    intro e₀ he₀
    obtain ⟨⟨e, he⟩, hee⟩ := (χ.deleteDangling hG.contract).edgeEquiv.surjective ⟨e₀, he₀⟩
    have hval : e = N.isLimit.edgeOver (f.graphEdge e₀) := by
      have h1 := congrArg Subtype.val hee
      rw [Graph.Iso.deleteDangling_edgeEquiv, hχ, Graph.Iso.trans_edgeEquiv, Equiv.trans_apply,
        Iso.toGraphIso_edgeEquiv_apply] at h1
      obtain ⟨e', he'⟩ := hN₀.contractEdgeEquiv.surjective ⟨e, edgeSet_deleteDangling_subset he⟩
      rw [IsLimit.contractIso_edgeEquiv, ← he', Equiv.symm_apply_apply] at h1
      change _ = e₀ at h1
      rw [← h1, Iso.graphEdge_graphEdge_symm, ← IsLimit.contractEdgeEquiv_val, he']
    subst hval
    refine ⟨he, ?_⟩
    have := hlab₂ _ he
    rw [hee] at this
    exact this
  -- an edge of `G₀` is non-dangling exactly when its edge of `G` is
  have hnd : ∀ e₀, e₀ ∈ E(M₀.graph.deleteDangling) ↔
      N.isLimit.edgeOver (f.graphEdge e₀) ∈ E(N.datum.graph.deleteDangling) := by
    intro e₀
    rw [edgeSet_deleteDangling, edgeSet_deleteDangling]
    exact ⟨fun h ↦ ⟨N.datum.mem_edgeSet_graph' _, (hN₀.isDanglingEdge_edgeOver_iff hgN _).not.mpr
      ((f.isDanglingEdge_graphEdge_iff _).not.mpr h.2)⟩, fun h ↦ ⟨M₀.mem_edgeSet_graph' _,
      (f.isDanglingEdge_graphEdge_iff _).not.mp ((hN₀.isDanglingEdge_edgeOver_iff hgN _).not.mp
        h.2)⟩⟩
  rw [IsChainLabel.iso_edgeEquiv]
  ext e₀
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨he₀, hl⟩
    obtain ⟨-, hlab⟩ := hover e₀ he₀
    rw [← hl, hlab]
    exact mem_chain_self ((hnd e₀).mp he₀)
  · intro hmem
    have hc' := val_eq_chain_of_mem (h := ⟨c.val, c.prop.1⟩) hmem
    have he₀ : e₀ ∈ E(M₀.graph.deleteDangling) := (hnd e₀).mpr (by
      rw [show c.val = _ from hc'] at hmem
      exact hmem.1)
    obtain ⟨-, hlab⟩ := hover e₀ he₀
    exact ⟨he₀, hlab.trans hc'.symm⟩

/-- F2a and F2c (Var26, §5.1, L1229–1234). Let `N` be split by `S` at the 4-valent vertex `A`.
The edge `h₁` of `H(N)` above the contracted edge joins two distinct vertices `u₁` (on the side of
`S`) and `v₁`, and an edge `c ≠ h₁` of `H(N)` meets `u₁` exactly when an edge of `G₀` at `A` in
`S`, carried by `f` and lifted to `G_N`, lies in `c`; it meets `v₁` exactly when one outside `S`
does. Through the picture of `N` at `A` (`DV19.GluingDatum.CompatibleMember.exists_hasPictureVia`):
the fibre is a path, `h₁` runs between its two vertices with three non-dangling edges, and a
chain leaving the fibre through an edge attached at or before `u₁` runs along the path to `u₁`. -/
theorem HasSplitVia.exists_ends (hM : M.IsFD g) (hg : M₀.graph.genus = M.graph.genus)
    (hH : Nat.card E(combinatorialType M₀.graph) + 1 = Nat.card E(combinatorialType M.graph))
    {A : V(M₀.graph)} (hA : M₀.graph.ndDegree A.val = 4) {N : CompatibleMember L M₀}
    (hN : N.datum.InPStar g M₀) {f : M₀.Iso N.limit} {S : Set (M₀.graph.ndEdges A.val)}
    (hs : N.HasSplitVia f A S) {h₁ : E(combinatorialType N.datum.graph)}
    (hh₁ : h₁.val ⊆ N.datum.edgesAbove N.edge) :
    ∃ u₁ v₁, (combinatorialType N.datum.graph).IsLink h₁.val u₁ v₁ ∧ u₁ ≠ v₁ ∧
      ∀ c : E(combinatorialType N.datum.graph), c ≠ h₁ →
        ((combinatorialType N.datum.graph).Inc c.val u₁ ↔
          ∃ x ∈ S, N.isLimit.edgeOver (f.graphEdge x.val.val) ∈ c.val) ∧
        ((combinatorialType N.datum.graph).Inc c.val v₁ ↔
          ∃ x ∉ S, N.isLimit.edgeOver (f.graphEdge x.val.val) ∈ c.val) := by
  classical
  have hgN := N.genus_limit hM hg hN f
  have hg2N : 2 ≤ N.datum.graph.genus := by
    have := hN.1.2.1
    have := IsFD.two_le_genus hM
    have := hM.2.2
    omega
  have : Finite V(N.tree) := N.datum.finite_vertexSet.to_subtype
  have : Finite E(N.tree) := N.datum.finite_edgeSet.to_subtype
  have : Finite V(N.datum.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(N.datum.graph) := by rw [edgeSet_graph]; infer_instance
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : Fintype (M₀.graph.ndEdges A.val) := Fintype.ofFinite _
  have hG := N.datum.connected_graph
  -- the four edges at `A`
  have hcard4 : Fintype.card (M₀.graph.ndEdges A.val) = 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← ndDegree_eq_ncard_ndEdges, hA]
  set e4 : Fin 4 ≃ M₀.graph.ndEdges A.val := (Fintype.equivFinOfCardEq hcard4).symm
  have hndA : ¬ M₀.graph.IsDanglingVertex A.val := fun hd ↦ by
    rw [ndDegree_eq_zero_of_isDanglingVertex hd] at hA
    omega
  -- the picture of `N` at `A`, and its split (as in `existsUnique_hasSplitVia`)
  obtain ⟨P, hP⟩ := exists_hasPictureVia hM hg A hndA N hN f
  have h3 : ∀ k, Multiset.card (P.edgesAt k) + Nat.card {x // P.attach x = k} ≤ 3 := by
    obtain ⟨B, e', hB, he', hBr, her, hl, -, -, -, hatt⟩ := hP
    intro k
    rw [← HasPictureVia.ndDegree_eq hgN hB he' hBr her hl hatt k]
    exact ndDegree_le_three_of_card N.datum.connected_graph hg2N
      (by rw [hN.1.2.1]; exact hN.1.2.2.2.2.2.2) _
  obtain ⟨i₀, i₁, hlt, h₀, h₁', hmid, s, hs'⟩ := P.exists_split_of_le_three e4 h3
  have hS₀ := hasSplitVia_of_hasPictureVia hM hg N hN f P hP i₀ i₁ hlt h₀ h₁' hmid
  have hP' := hP
  obtain ⟨B, e', hB, he', hBr, her, hl, -, -, -, hatt⟩ := hP
  -- `h₁` is the only edge of `H(N)` above the contracted edge
  have hcard : Nat.card E(combinatorialType N.limit.graph) + 1 =
      Nat.card E(combinatorialType N.datum.graph) := by
    have h1 := Nat.card_congr f.typeEdgeEquiv
    have h2 : Nat.card E(combinatorialType N.datum.graph) = m := by
      rw [Nat.card_congr N.labelling.source, Nat.card_fin]
    have h3 : Nat.card E(combinatorialType M.graph) = m := by
      rw [Nat.card_congr L.source, Nat.card_fin]
    omega
  obtain ⟨w₁, -, huniq⟩ := N.isLimit.existsUnique_subset_edgesAbove hgN hcard
  have hAbove : ∀ c ∈ E(combinatorialType N.datum.graph), c ⊆ N.datum.edgesAbove N.edge →
      c = h₁.val := fun c hc hcA ↦
    congrArg Subtype.val ((huniq ⟨c, hc⟩ hcA).trans (huniq h₁ hh₁).symm)
  -- the data of the path
  have he_inj : Function.Injective fun j ↦ (e' j).val := fun i j h ↦ he' (Subtype.ext h)
  have hend' : ∀ j, ¬ N.datum.graph.IsDanglingEdge (e' j).val := fun j ↦
    ((her (e' j)).mp ⟨j, rfl⟩).2
  have hed : ∀ j, (e' j).val ∈ E(N.datum.graph.deleteDangling) := fun j ↦ by
    rw [edgeSet_deleteDangling]
    exact ⟨(e' j).prop, hend' j⟩
  have heAb : ∀ j, (e' j).val ∈ N.datum.edgesAbove N.edge := fun j ↦
    ((her (e' j)).mp ⟨j, rfl⟩).1.1
  have hlift : ∀ x : M₀.graph.ndEdges A.val,
      N.isLimit.edgeOver (f.graphEdge x.val.val) ∈ E(N.datum.graph.deleteDangling) := by
    intro x
    rw [edgeSet_deleteDangling]
    refine ⟨N.datum.mem_edgeSet_graph' _, ?_⟩
    rw [Set.mem_ofPred_eq, N.isLimit.isDanglingEdge_edgeOver_iff hgN,
      f.isDanglingEdge_graphEdge_iff]
    exact x.prop.2
  have hatt' : ∀ x : M₀.graph.ndEdges A.val,
      N.datum.graph.Inc (N.isLimit.edgeOver (f.graphEdge x.val.val)) (B (P.attach x)).val :=
    fun x ↦ N.inc_edgeOver_of_forall (hatt x)
  have hcases : ∀ a ε, N.datum.graph.deleteDangling.Inc ε (B a).val →
      (∃ j : Fin P.length, (j.castSucc = a ∨ j.succ = a) ∧ ε = (e' j).val) ∨
        ∃ x, P.attach x = a ∧ ε = N.isLimit.edgeOver (f.graphEdge x.val.val) := by
    intro a ε hε
    obtain ⟨hinc, hnd⟩ := deleteDangling_inc_iff.mp hε
    rcases HasPictureVia.inc_cases (ε := ⟨ε, hinc.edge_mem⟩) hgN hB hBr her hl hatt hinc hnd with
      ⟨j, hj, hεj⟩ | ⟨x, hx, hεx⟩
    · exact .inl ⟨j, hj, congrArg Subtype.val hεj⟩
    · exact .inr ⟨x, hx, hεx⟩
  have hdegP : ∀ a, N.datum.graph.deleteDangling.degree (B a).val =
      Multiset.card (P.edgesAt a) + Nat.card {x // P.attach x = a} := fun a ↦ by
    rw [degree_eq_incidenceCount]
    exact HasPictureVia.ndDegree_eq hgN hB he' hBr her hl hatt a
  have hdeg : ∀ a, N.datum.graph.deleteDangling.degree (B a).val =
      (Finset.univ.filter fun j : Fin P.length ↦ j.castSucc = a ∨ j.succ = a).card +
        (Finset.univ.filter fun x ↦ P.attach x = a).card := fun a ↦ by
    rw [hdegP, LocalPicture.edgesAt, Multiset.card_map, Finset.card_val,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- the indices
  have hlt' := Fin.lt_def.mp hlt
  have hi₁ := i₁.isLt
  set j₀ : Fin P.length := ⟨i₀.val, by omega⟩ with hj₀def
  have hj₀ : j₀.castSucc = i₀ := Fin.ext rfl
  set j₁ : Fin P.length := ⟨i₁.val - 1, by omega⟩ with hj₁def
  have hj₁ : j₁.succ = i₁ := Fin.ext (by simp [j₁]; omega)
  have hd₀ : N.datum.graph.deleteDangling.degree (B i₀).val = 3 := by rw [hdegP]; exact h₀
  have hd₁ : N.datum.graph.deleteDangling.degree (B i₁).val = 3 := by rw [hdegP]; exact h₁'
  have hcompl : ∀ x, ¬ P.attach x ≤ i₀ ↔ i₁ ≤ P.attach x := fun x ↦
    ⟨fun h ↦ (hmid x).resolve_left h, fun h h' ↦ absurd (lt_of_le_of_lt h' hlt) (not_lt.mpr h)⟩
  -- the inner vertices of the segment from `i₀` to `i₁` are divalent
  have hinner : ∀ a : Fin (P.length + 1), i₀.val < a.val → a.val < i₁.val →
      N.datum.graph.deleteDangling.degree (B a).val = 2 := by
    intro a h0 h1
    rw [hdeg, NWallInternal.card_filter_inner a (by omega) (by omega)]
    have : (Finset.univ.filter fun x ↦ P.attach x = a) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hx
      rcases hmid x with h' | h' <;> rw [hx, Fin.le_def] at h' <;> omega
    rw [this, Finset.card_empty]
  -- the segment is the chain `h₁`
  have hseg := NWallInternal.chain_subset_of_segment (G := N.datum.graph)
    (B := fun a ↦ (B a).val) (e := fun j ↦ (e' j).val) hl hcases j₀ i₁ hlt'
    (by rw [hj₀, hd₀]; decide) (by rw [hd₁]; decide) fun x ⟨h0, h1⟩ ↦ by
      rcases hmid x with h' | h' <;> rw [Fin.le_def] at h' <;> simp [j₀] at h0 <;> omega
  have hchain₀ : chain N.datum.graph (e' j₀).val = h₁.val :=
    hAbove _ (chain_mem_edgeSet_combinatorialType hG hg2N (hed j₀)) fun ε hε ↦ by
      obtain ⟨j, -, -, rfl⟩ := hseg hε
      exact heAb j
  have hrun : (e' j₁).val ∈ chain N.datum.graph (e' j₀).val :=
    NWallInternal.mem_chain_of_run (B := fun a ↦ (B a).val) (e := fun j ↦ (e' j).val) hl hed
      j₀ j₁ (by simp [j₀, j₁]; omega) fun a h0 h1 ↦ hinner a h0 (by simp [j₁] at h1; omega)
  have hchain₁ : chain N.datum.graph (e' j₁).val = h₁.val := (chain_eq_of_mem hrun).trans hchain₀
  -- the counts of the sides
  have hS₂ : {x | P.attach x ≤ i₀}.ncard = 2 ∧ {x | P.attach x ≤ i₀}ᶜ.ncard = 2 := by
    have hsum := Set.ncard_add_ncard_compl {x | P.attach x ≤ i₀}
    rw [Nat.card_eq_fintype_card, hcard4] at hsum
    have hpair : ({e4 0, e4 s.succ} : Set (M₀.graph.ndEdges A.val)).ncard = 2 :=
      Set.ncard_pair (e4.injective.ne (Fin.succ_ne_zero s).symm)
    rcases hs' with h | h <;> rw [h] at hsum ⊢ <;> omega
  have hcountL : (Finset.univ.filter fun x ↦ P.attach x ≤ j₀.castSucc).card = 2 := by
    rw [hj₀, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact hS₂.1
  have hcountR : (Finset.univ.filter fun x ↦ j₁.succ ≤ P.attach x).card = 2 := by
    rw [hj₁, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rw [show {x // i₁ ≤ P.attach x} = ↥({x | P.attach x ≤ i₀}ᶜ) from by
      congr 1
      ext x
      exact (hcompl x).symm]
    exact hS₂.2
  -- the two sides of `h₁`
  have hL : ∀ c : E(combinatorialType N.datum.graph), c ≠ h₁ →
      ((combinatorialType N.datum.graph).Inc c.val (B i₀).val ↔
        ∃ x, P.attach x ≤ i₀ ∧ N.isLimit.edgeOver (f.graphEdge x.val.val) ∈ c.val) := by
    intro c hc
    have := NWallInternal.inc_iff_of_left (G := N.datum.graph) (B := fun a ↦ (B a).val)
      (e := fun j ↦ (e' j).val) (att := P.attach)
      (lift := fun x ↦ N.isLimit.edgeOver (f.graphEdge x.val.val)) hG hg2N he_inj hl hed
      hlift hatt' hcases hdeg heAb j₀
      (fun c hc hcA ↦ (hAbove c hc hcA).trans hchain₀.symm) (by rw [hj₀]; exact hd₀)
      hcountL c.prop (by rw [hchain₀]; exact fun h ↦ hc (Subtype.ext h))
    simpa only [hj₀] using this
  have hR : ∀ c : E(combinatorialType N.datum.graph), c ≠ h₁ →
      ((combinatorialType N.datum.graph).Inc c.val (B i₁).val ↔
        ∃ x, i₁ ≤ P.attach x ∧ N.isLimit.edgeOver (f.graphEdge x.val.val) ∈ c.val) := by
    intro c hc
    have := NWallInternal.inc_iff_of_right (G := N.datum.graph) (B := fun a ↦ (B a).val)
      (e := fun j ↦ (e' j).val) (att := P.attach)
      (lift := fun x ↦ N.isLimit.edgeOver (f.graphEdge x.val.val)) hG hg2N he_inj hl hed
      hlift hatt' hcases hdeg heAb j₁
      (fun c hc hcA ↦ (hAbove c hc hcA).trans hchain₁.symm) (by rw [hj₁]; exact hd₁)
      hcountR c.prop (by rw [hchain₁]; exact fun h ↦ hc (Subtype.ext h))
    simpa only [hj₁] using this
  -- `h₁` joins `B i₀` and `B i₁`
  have hessV : (essentialVertices N.datum.graph).Finite :=
    (Set.toFinite V(N.datum.graph)).subset fun _ h ↦ vertexSet_deleteDangling_subset h.1
  have hfin : (chain N.datum.graph (e' j₀).val).Finite :=
    (Set.toFinite E(N.datum.graph)).subset (chain_subset_edgeSet _)
  have hinc₀ : N.datum.graph.deleteDangling.Inc (e' j₀).val (B i₀).val :=
    deleteDangling_inc_iff.mpr ⟨hj₀ ▸ (hl j₀).inc_left, hend' j₀⟩
  have hinc₁ : N.datum.graph.deleteDangling.Inc (e' j₁).val (B i₁).val :=
    deleteDangling_inc_iff.mpr ⟨hj₁ ▸ (hl j₁).inc_right, hend' j₁⟩
  have hu := mem_chainEnds_of_inc hfin hessV (mem_chain_self (hed j₀))
    ⟨hinc₀.vertex_mem, by rw [hd₀]; decide⟩ hinc₀
  have hv := mem_chainEnds_of_inc hfin hessV hrun ⟨hinc₁.vertex_mem, by rw [hd₁]; decide⟩ hinc₁
  have hne : (B i₀).val ≠ (B i₁).val := fun h ↦ (ne_of_lt hlt) (hB (Subtype.ext h))
  obtain ⟨P', Q', hPQ⟩ := combinatorialType_isLink_chain hG hg2N (hed j₀)
  rw [(combinatorialType_isLink.mp hPQ).2.2.2] at hu hv
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu hv
  have hlink : (combinatorialType N.datum.graph).IsLink h₁.val (B i₀).val (B i₁).val := by
    rw [← hchain₀]
    rcases hu with rfl | rfl <;> rcases hv with h | h
    · exact absurd h.symm hne
    · rw [h]; exact hPQ
    · rw [h]; exact hPQ.symm
    · exact absurd h.symm hne
  -- `S` is the split of the picture or its complement
  obtain ⟨c₁, hc₁A, hRS⟩ := hs
  obtain ⟨c₂, hc₂A, hR₀⟩ := hS₀
  have hc₁₂ : c₁ = c₂ := (huniq c₁ hc₁A).trans (huniq c₂ hc₂A).symm
  have hsame : ∀ x y, (x ∈ S ↔ y ∈ S) ↔ (P.attach x ≤ i₀ ↔ P.attach y ≤ i₀) := by
    intro x y
    obtain ⟨X, hX⟩ := hP'.exists_attachesVia x
    obtain ⟨Y, hY⟩ := hP'.exists_attachesVia y
    rw [hRS x y X Y hX hY, hc₁₂, ← hR₀ x y X Y hX hY]
    rfl
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_of_ncard_ne_zero (s := {x | P.attach x ≤ i₀}) (by omega)
  have hx₀' : P.attach x₀ ≤ i₀ := hx₀
  by_cases hx₀S : x₀ ∈ S
  · have hSS : ∀ y, y ∈ S ↔ P.attach y ≤ i₀ := fun y ↦ by
      have := hsame x₀ y
      exact ⟨fun hy ↦ (this.mp ⟨fun _ ↦ hy, fun _ ↦ hx₀S⟩).mp hx₀',
        fun hy ↦ (this.mpr ⟨fun _ ↦ hy, fun _ ↦ hx₀'⟩).mp hx₀S⟩
    refine ⟨(B i₀).val, (B i₁).val, hlink, hne, fun c hc ↦ ⟨?_, ?_⟩⟩
    · rw [hL c hc]
      simp only [hSS]
    · rw [hR c hc]
      simp only [hSS, hcompl]
  · have hSS : ∀ y, y ∈ S ↔ i₁ ≤ P.attach y := fun y ↦ by
      have := hsame x₀ y
      rw [← hcompl]
      exact ⟨fun hy hyle ↦ hx₀S ((this.mpr ⟨fun _ ↦ hyle, fun _ ↦ hx₀'⟩).mpr hy),
        fun hyle ↦ by_contra fun hy ↦
          hyle ((this.mp ⟨fun h ↦ absurd h hx₀S, fun h ↦ absurd h hy⟩).mp hx₀')⟩
    refine ⟨(B i₁).val, (B i₀).val, hlink.symm, hne.symm, fun c hc ↦ ⟨?_, ?_⟩⟩
    · rw [hR c hc]
      simp only [hSS]
    · rw [hL c hc]
      simp only [hSS, ← hcompl, not_not]

end CompatibleMember

end GluingDatum

end DV19
