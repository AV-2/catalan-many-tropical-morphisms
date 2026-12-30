/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Background.ChainContract
public import DV19.ForMathlib.Graph.WalkInc
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps

/-!
# An edge of `H` is a path of `G` (DV19, §1.3)

DV19, §1.3: an edge `h` of the combinatorial type `H` of `G` is a chain of `G̃`, a path whose
inner vertices are divalent in `G̃`. Here `h` is a set of edges (`DV19.chain`), so the path is
proved to exist: for an edge `h` of `H` with ends `x ≠ y` (not a loop), a path `p` of `G` from `x`
to `y` runs through exactly the edges of `h`. Its vertices are not dangling, and its inner vertices
have non-dangling valency 2. This is the input of DV19's Cor. 58
(`DV19.DTMorphism.exists_isPath_map`), which maps `p` to a path of `T`.

The proof: inside `G` restricted to the edges of `h`, both ends of every edge of `h` are reachable
from `x` (induction over chain steps), so `y` is, and Tau Ceti gives a path. An inner vertex `z`
of the path is not an end of `h`, so it is divalent in `G̃`, and the path uses both edges of `G̃` at
`z`. So the edges of the path are closed under chain steps, and they are all of `h`.

## Main statements

* `DV19.exists_isPath_of_isLink_combinatorialType`.
-/

@[expose] public section

open Graph

namespace DV19

variable {α β : Type*} {G : Graph α β}

/-- DV19, §1.3: an edge `h` of `H(G)` with distinct ends `x ≠ y` is a path of `G` from `x` to
`y`. The path `p` runs through exactly the edges of `h`, once each, so its length is `|h|`; its
vertices are not dangling, and its inner vertices have non-dangling valency 2. -/
theorem exists_isPath_of_isLink_combinatorialType [G.Loopless] [Finite V(G)] [Finite E(G)]
    {h : E(combinatorialType G)} {x y : α} (hxy : (combinatorialType G).IsLink h.val x y)
    (hne : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ (∀ e, e ∈ p.edges ↔ e ∈ h.val) ∧ p.length = h.val.ncard ∧
      (∀ z ∈ p.support, ¬ G.IsDanglingVertex z) ∧
      ∀ z ∈ p.support, z ≠ x → z ≠ y → G.ndDegree z = 2 := by
  classical
  obtain ⟨-, hxess, hyess, hends⟩ := combinatorialType_isLink.mp hxy
  have hhD : ∀ {e}, e ∈ h.val → e ∈ E(G.deleteDangling) := mem_edgeSet_deleteDangling_of_mem
  have hhE : ∀ {e}, e ∈ h.val → e ∈ E(G) := fun he ↦ edgeSet_deleteDangling_subset (hhD he)
  have hxe : x ∈ chainEnds G h.val := by rw [hends]; simp
  have hye : y ∈ chainEnds G h.val := by rw [hends]; simp
  obtain ⟨ex, hexh, hexx⟩ := exists_inc_of_mem_chainEnds hxe
  obtain ⟨ey, heyh, heyy⟩ := exists_inc_of_mem_chainEnds hye
  -- `K`: `G` restricted to the edges of `h`
  set K := G.restrict h.val
  have hK : ∀ {f a b}, f ∈ h.val → G.IsLink f a b → K.IsLink f a b := fun hf hl ↦ ⟨hf, hl⟩
  -- from a reachable end of an edge of `h`, its other end is reachable
  have hstep : ∀ {f a}, f ∈ h.val → G.Inc f a → K.Reachable x a →
      ∀ b, G.Inc f b → K.Reachable x b := by
    intro f a hf ha hxa b hb
    obtain ⟨w, hw⟩ := ha
    rcases hb.eq_or_eq_of_isLink hw with rfl | rfl
    · exact hxa
    · exact hxa.trans (hK hf hw).reachable
  have hx : K.Reachable x x := Reachable.refl (show x ∈ V(G) from
    vertexSet_deleteDangling_subset hexx.vertex_mem)
  -- both ends of every edge of `h` are reachable from `x`
  have hS : ∀ a b, ChainStep G a b →
      a ∈ {f | f ∈ h.val → ∀ z, G.Inc f z → K.Reachable x z} →
      b ∈ {f | f ∈ h.val → ∀ z, G.Inc f z → K.Reachable x z} := by
    rintro a b ⟨z, hz, haz, hbz⟩ ha hbh
    have hah : a ∈ h.val := by
      rw [val_eq_chain_of_mem hbh]
      exact mem_chain_of_inc hz hbz haz
    exact hstep hbh (deleteDangling_inc_iff.mp hbz).1
      (ha hah z (deleteDangling_inc_iff.mp haz).1)
  have hreach := chain_subset_of_forall_chainStep hS (e := ex) fun _ ↦
    hstep hexh (deleteDangling_inc_iff.mp hexx).1 hx
  have hxy' : K.Reachable x y := by
    have heyc : ey ∈ chain G ex := by
      rw [← val_eq_chain_of_mem hexh]
      exact heyh
    exact hreach heyc heyh y (deleteDangling_inc_iff.mp heyy).1
  obtain ⟨p₀, hp₀⟩ := hxy'.exists_isPath
  set p := p₀.mapLe restrict_le
  have hp : p.IsPath := (Walk.isPath_mapLe _ _).mpr hp₀
  have hpe : ∀ e, e ∈ p.edges → e ∈ h.val := fun e he ↦ by
    rw [Walk.edges_mapLe_eq_edges] at he
    exact (p₀.edges_subset_edgeSet he).2
  have hnodup : p.edges.Nodup := p.edges_nodup_of_support_nodup hp.support_nodup
  -- a vertex of `p` other than `x`, `y` is not an end of `h`, so it is divalent in `G̃`
  have hinner : ∀ z ∈ p.support, z ≠ x → z ≠ y → G.deleteDangling.degree z = 2 := by
    intro z hz hzx hzy
    obtain ⟨a, ha, haz⟩ := (p.eq_or_exists_inc_of_mem_support hz).resolve_left hzy
    have haz' : G.deleteDangling.Inc a z := haz.deleteDangling (not_isDanglingEdge_of_mem
      (hhD (hpe a ha)))
    by_contra h2
    have hz' := mem_chainEnds_of_inc ((Set.toFinite E(G)).subset fun _ ↦ hhE)
      ((Set.toFinite V(G)).subset fun _ hv ↦ vertexSet_deleteDangling_subset hv.1) (hpe a ha)
      ⟨haz'.vertex_mem, h2⟩ haz'
    rw [hends] at hz'
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · exact hzx rfl
    · exact hzy rfl
  -- the edges of `p` are closed under chain steps, so they are all of `h`
  have hclosed : ∀ a b, ChainStep G a b → a ∈ {f | f ∈ p.edges} → b ∈ {f | f ∈ p.edges} := by
    rintro a b ⟨z, hz, haz, hbz⟩ ha
    have hzp := p.mem_support_of_inc ha (deleteDangling_inc_iff.mp haz).1
    have hzx : z ≠ x := fun h' ↦ hxess.2 (h' ▸ hz)
    have hzy : z ≠ y := fun h' ↦ hyess.2 (h' ▸ hz)
    obtain ⟨q, r, hqr⟩ := Walk.mem_support_iff_exists_append.mp hzp
    obtain ⟨e₁, he₁, w₁, hl₁⟩ := q.reverse.exists_isLink_of_ne hzx
    obtain ⟨e₂, he₂, w₂, hl₂⟩ := r.exists_isLink_of_ne hzy
    rw [Walk.edges_reverse, List.mem_reverse] at he₁
    have hpq : p.edges = q.edges ++ r.edges := by rw [hqr, Walk.edges_append]
    have hmem₁ : e₁ ∈ p.edges := by rw [hpq]; exact List.mem_append_left _ he₁
    have hmem₂ : e₂ ∈ p.edges := by rw [hpq]; exact List.mem_append_right _ he₂
    have h12 : e₁ ≠ e₂ := by
      rintro rfl
      rw [hpq] at hnodup
      exact List.disjoint_of_nodup_append hnodup he₁ he₂
    have hD : ∀ {e}, e ∈ p.edges → G.Inc e z → G.deleteDangling.Inc e z := fun he hez ↦
      hez.deleteDangling (not_isDanglingEdge_of_mem (hhD (hpe _ he)))
    rcases exists_of_degree_eq_two hz with ⟨c, -, hc⟩ | ⟨c, c', -, -, hcc⟩
    · exact absurd (((hc e₁).mp (hD hmem₁ hl₁.inc_left)).trans
        ((hc e₂).mp (hD hmem₂ hl₂.inc_left)).symm) h12
    · have h₁ := (hcc e₁).mp (hD hmem₁ hl₁.inc_left)
      have h₂ := (hcc e₂).mp (hD hmem₂ hl₂.inc_left)
      have hb := (hcc b).mp hbz
      rw [Set.mem_ofPred_eq]
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl h12 | assumption
  obtain ⟨a₀, ha₀, -⟩ := p.exists_isLink_of_ne hne
  have hedges : ∀ e, e ∈ p.edges ↔ e ∈ h.val := by
    refine fun e ↦ ⟨hpe e, fun he ↦ ?_⟩
    have := chain_subset_of_forall_chainStep hclosed (e := a₀) ha₀
    rw [← val_eq_chain_of_mem (hpe a₀ ha₀)] at this
    exact this he
  refine ⟨p, hp, hedges, ?_, fun z hz ↦ ?_, fun z hz hzx hzy ↦ ?_⟩
  · have : h.val = ↑p.edges.toFinset := by ext e; simp [hedges]
    rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, Walk.length_edges]
  · rcases p.eq_or_exists_inc_of_mem_support hz with rfl | ⟨a, ha, haz⟩
    · exact not_isDanglingVertex_of_inc (hhD heyh) (deleteDangling_inc_iff.mp heyy).1
    · exact not_isDanglingVertex_of_inc (hhD (hpe a ha)) haz
  · rw [ndDegree, ← degree_eq_incidenceCount, hinner z hz hzx hzy]

end DV19
