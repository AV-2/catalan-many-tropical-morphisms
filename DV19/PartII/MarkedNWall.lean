/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.PartII.MarkedTWall
public import DV19.PartII.NWallMark
public import DV19.PartIII.NWallBranch
public import DV19.Constructions.RegrowDatum
public import DV19.PartII.NWallFace

/-!
# The marked count at a wall of the second kind

Var26, Theorem 1, in marked form. At a point `y₀` with `y₀_h = 0` for one edge `h` of `H`, and
otherwise positive and on no other wall, the marked branches whose cone has `y₀` on its boundary
have their facet at a limit that loses the edge `h` of `H`: a wall of the second kind. Their
limits fall into groups (`DV19.NFacetRep.Rel`, the row labels carried through an isomorphism of
limits), and the branches of a group over `H` are counted by the star of the limit (Var26,
Theorem 5.4, `DV19.GluingDatum.star_nontrivalent`): one point for each member of the Type that
resolves the 4-valent vertex `A` as `H` does (markability, `DV19.PartII.NWallMark`). The count
does not depend on `H`, only on its contraction `H / h`, which a Whitehead move at `h` keeps.

## Main definitions and statements

* `DV19.NFacetRep`: a marked branch with `y₀` on a facet whose limit loses one edge of `H`;
* `DV19.NFacetRep.Rel`, between facet representatives over two graphs with the same labels;
* `DV19.NFacetRep.exists_contract_iso`: `H / h ≅ H₀` for the edge `h` that the limit contracts,
  read through the marking and F2b;
* `DV19.GluingDatum.exists_type_of_contract_iso`: a graph resolving `H₀` splits the four edges at
  `A` like one Type; `DV19.GluingDatum.eq_or_typeSwap_of_inc_iff`: two Types read off the same
  incidences agree up to a loop at `A`;
* `DV19.NFacetRep.exists_rel_of_marking`: a member of the star marking `K₂` gives a related facet
  representative over `K₂`;
* `DV19.NFacetRep.ncard_rel_eq`, `DV19.NFacetRep.exists_count`: the classes over `K₂` related to
  a group are `n'`, with one `|Mult|`, for every `K₂` resolving `H₀`.
-/

@[expose] public section

open Graph Metric

namespace DV19

namespace GluingDatum

variable {α β α' β' : Type*} {T : Graph α' β'} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {M₀ : GluingDatum (T.contract {t.val}) d}

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- A graph `K` with a non-loop `k = uv` between two trivalent vertices, and `ψ : K / k ≅ H₀`,
splits the four edges of `G₀` at the 4-valent vertex `A` two and two, like one of the three Types
`{e 0, e (s + 1)}`: the edges of `G₀` at `A` in the chain `ψ e` are shared between `u` and `v` as
the ends of `e` are (`Graph.exists_split_of_contract`, with the darts of `H₀` at `A` counted by
`DV19.incMult_combinatorialType_eq_ncard`). `ψ` sends `[u]` to `A`, the only 4-valent vertex. -/
theorem exists_type_of_contract_iso (hgen : 2 ≤ M₀.graph.genus) {A : V(M₀.graph)}
    (hrest : ∀ B : V(M₀.graph), B ≠ A → M₀.graph.ndDegree B.val ≤ 3)
    (e4 : Fin 4 ≃ M₀.graph.ndEdges A.val) {K : Graph α β} [Finite E(K)] {k : β}
    {u v : α} (hk : K.IsLink k u v) (huv : u ≠ v) (hu3 : K.degree u = 3)
    (hw4 : (K.contract {k}).degree (contractVertex {k} ⟨u, hk.left_mem⟩).val = 4)
    (ψ : (K.contract {k}).Iso (combinatorialType M₀.graph)) :
    ∃ (s₀ : Fin 3) (u' v' : α), K.IsLink k u' v' ∧ u' ≠ v' ∧
      (∀ e (he : e ∈ E(K.contract {k})), K.Inc e u' ↔
        ∃ x ∈ ({e4 0, e4 s₀.succ} : Set _), x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val) ∧
      ∀ e (he : e ∈ E(K.contract {k})), K.Inc e v' ↔
        ∃ x ∉ ({e4 0, e4 s₀.succ} : Set _), x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val := by
  classical
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have : M₀.graph.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  have hG₀ := M₀.connected_graph
  set w := contractVertex {k} ⟨u, hk.left_mem⟩ with hw
  -- `ψ` sends `[u]` to `A`
  have hψw : (ψ.vertexEquiv w).val = A.val := by
    have hess : (ψ.vertexEquiv w).val ∈ essentialVertices M₀.graph := (ψ.vertexEquiv w).prop
    have h1 := ψ.degree_vertexEquiv w
    rw [degree_combinatorialType hG₀ hgen hess, hw4, degree_eq_incidenceCount] at h1
    by_contra hne
    have h2 : M₀.graph.ndDegree (ψ.vertexEquiv w).val ≤ 3 :=
      hrest ⟨_, vertexSet_deleteDangling_subset hess.1⟩ (fun h ↦ hne (congrArg Subtype.val h))
    have h3 : M₀.graph.ndDegree (ψ.vertexEquiv w).val = 4 := h1
    omega
  have hessA : A.val ∈ essentialVertices M₀.graph := hψw ▸ (ψ.vertexEquiv w).prop
  -- the darts at `A`
  have : Fintype (M₀.graph.ndEdges A.val) := Fintype.ofFinite _
  set ch : M₀.graph.ndEdges A.val → Set (Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s)) :=
    fun x ↦ chain M₀.graph x.val.val with hchdef
  have hxnd : ∀ x : M₀.graph.ndEdges A.val, x.val.val ∈ E(M₀.graph.deleteDangling) := fun x ↦ by
    rw [edgeSet_deleteDangling]
    exact ⟨x.val.prop, x.prop.2⟩
  have hchmem : ∀ (x : M₀.graph.ndEdges A.val) (c : E(combinatorialType M₀.graph)),
      ch x = c.val ↔ x.val.val ∈ c.val := fun x c ↦
    ⟨fun h ↦ h ▸ mem_chain_self (hxnd x), fun h ↦ (val_eq_chain_of_mem h).symm⟩
  have hch : ∀ e : E(K.contract {k}),
      (Finset.univ.filter fun x ↦ ch x = (ψ.edgeEquiv e).val).card =
        (combinatorialType M₀.graph).incMult (ψ.edgeEquiv e).val (ψ.vertexEquiv w).val := by
    intro e
    rw [hψw, incMult_combinatorialType_eq_ncard (ψ.edgeEquiv e).prop hessA]
    have hset : {f | f ∈ (ψ.edgeEquiv e).val ∧ M₀.graph.Inc f A.val} =
        (fun x : M₀.graph.ndEdges A.val ↦ x.val.val) '' {x | ch x = (ψ.edgeEquiv e).val} := by
      ext f
      constructor
      · rintro ⟨hf, hfA⟩
        have hfnd := mem_edgeSet_deleteDangling_of_mem hf
        rw [edgeSet_deleteDangling] at hfnd
        exact ⟨⟨⟨f, hfnd.1⟩, hfA, hfnd.2⟩, (hchmem _ _).mpr hf, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(hchmem x _).mp hx, x.prop.1⟩
    rw [hset, Set.ncard_image_of_injective _ (fun x y h ↦ Subtype.ext (Subtype.ext h)),
      ← Set.ncard_coe_finset, Finset.coe_filter]
    simp only [Finset.mem_univ, true_and]
  obtain ⟨S, hScard, hS⟩ := Graph.exists_split_of_contract hk huv ψ ch hch
  have hS2 : S.card = 2 := by omega
  set S4 : Finset (Fin 4) := S.map e4.symm.toEmbedding with hS4def
  have hS4 : S4.card = 2 := by rw [hS4def, Finset.card_map, hS2]
  have hmem4 : ∀ x, x ∈ S ↔ e4.symm x ∈ S4 := fun x ↦ by
    rw [hS4def, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  -- incidences from the multiplicities
  have hinc : ∀ (z : α) (F : Finset (M₀.graph.ndEdges A.val)) e (he : e ∈ E(K.contract {k})),
      K.incMult e z = (F.filter fun x ↦ ch x = (ψ.edgeEquiv ⟨e, he⟩).val).card →
      (K.Inc e z ↔ ∃ x ∈ F, x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val) := by
    intro z F e he hm
    constructor
    · intro hi
      have h1 := K.one_le_incMult hi
      rw [hm] at h1
      obtain ⟨x, hx⟩ := Finset.card_pos.mp h1
      rw [Finset.mem_filter] at hx
      exact ⟨x, hx.1, (hchmem x _).mp hx.2⟩
    · rintro ⟨x, hxF, hx⟩
      by_contra hni
      rw [K.incMult_eq_zero hni] at hm
      have : x ∈ F.filter fun x ↦ ch x = (ψ.edgeEquiv ⟨e, he⟩).val :=
        Finset.mem_filter.mpr ⟨hxF, (hchmem x _).mpr hx⟩
      have := Finset.card_pos.mpr ⟨x, this⟩
      omega
  obtain ⟨s, hs⟩ : ∃ s : Fin 3, S4 = {0, s.succ} ∨ S4ᶜ = {0, s.succ} :=
    ⟨_, eq_or_compl_eq_of_card_eq_two S4 hS4⟩
  have hSu : ∀ e (he : e ∈ E(K.contract {k})),
      K.Inc e u ↔ ∃ x ∈ (↑S : Set (M₀.graph.ndEdges A.val)),
        x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val := fun e he ↦ by
    rw [hinc u S e he (hS e he).1]
    simp only [Finset.mem_coe]
  have hSv : ∀ e (he : e ∈ E(K.contract {k})),
      K.Inc e v ↔ ∃ x ∉ (↑S : Set (M₀.graph.ndEdges A.val)),
        x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val := fun e he ↦ by
    rw [hinc v Sᶜ e he (hS e he).2]
    simp only [Finset.mem_compl, Finset.mem_coe]
  rcases hs with h | h
  · have hSet : (↑S : Set (M₀.graph.ndEdges A.val)) = {e4 0, e4 s.succ} := by
      ext x
      rw [Finset.mem_coe, hmem4, h]
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Equiv.symm_apply_eq]
    refine ⟨s, u, v, hk, huv, fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rw [hSu e he, hSet]
    · rw [hSv e he, hSet]
  · have hSet : (↑S : Set (M₀.graph.ndEdges A.val))ᶜ = {e4 0, e4 s.succ} := by
      ext x
      rw [Set.mem_compl_iff, Finset.mem_coe, hmem4, ← Finset.mem_compl, h]
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Equiv.symm_apply_eq]
    refine ⟨s, v, u, hk.symm, huv.symm, fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rw [hSv e he, ← hSet]
      simp only [Set.mem_compl_iff]
    · rw [hSu e he, ← hSet]
      simp only [Set.mem_compl_iff, not_not]

omit [T.Loopless] [Fintype E(T)] [(T.contract {t.val}).Loopless] in
/-- Two Types read off the same incidences of `K` at the ends of `k` (through `ψ : K / k ≅ H₀`)
are equal, or exchanged by two edges `e a ≠ e b` of `G₀` at `A` in one chain (a loop of `H₀`):
`DV19.GluingDatum.eq_or_typeSwap_of_agree` on the chains of the four edges at `A`, at most two of
which share a chain (`DV19.incMult_combinatorialType_eq_ncard`). -/
theorem eq_or_typeSwap_of_inc_iff (hgen : 2 ≤ M₀.graph.genus) {A : V(M₀.graph)}
    (hessA : A.val ∈ essentialVertices M₀.graph) (e4 : Fin 4 ≃ M₀.graph.ndEdges A.val)
    {K : Graph α β} {k : β} (ψ : (K.contract {k}).Iso (combinatorialType M₀.graph))
    {s s' : Fin 3} {T' : Set (M₀.graph.ndEdges A.val)}
    (hT : T' = {e4 0, e4 s'.succ} ∨ T'ᶜ = {e4 0, e4 s'.succ})
    (hin : ∀ e (he : e ∈ E(K.contract {k})),
      (∃ x ∈ ({e4 0, e4 s.succ} : Set _), x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val) ↔
        ∃ x ∈ T', x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val)
    (hout : ∀ e (he : e ∈ E(K.contract {k})),
      (∃ x ∉ ({e4 0, e4 s.succ} : Set _), x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val) ↔
        ∃ x ∉ T', x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val) :
    s' = s ∨ ∃ a b, a ≠ b ∧ chain M₀.graph (e4 a).val.val = chain M₀.graph (e4 b).val.val ∧
      s' = typeSwap a b s := by
  classical
  have : Finite V(T.contract {t.val}) := M₀.finite_vertexSet.to_subtype
  have : Finite E(T.contract {t.val}) := M₀.finite_edgeSet.to_subtype
  have : Finite V(M₀.graph) := by rw [vertexSet_graph]; infer_instance
  have : Finite E(M₀.graph) := by rw [edgeSet_graph]; infer_instance
  have hG₀ := M₀.connected_graph
  set ch : Fin 4 → Set (Σ s : E(T.contract {t.val}), Quotient (M₀.edgeRel s)) :=
    fun i ↦ chain M₀.graph (e4 i).val.val with hchdef
  have hxnd : ∀ x : M₀.graph.ndEdges A.val, x.val.val ∈ E(M₀.graph.deleteDangling) := fun x ↦ by
    rw [edgeSet_deleteDangling]
    exact ⟨x.val.prop, x.prop.2⟩
  have hchE : ∀ i, ch i ∈ E(combinatorialType M₀.graph) := fun i ↦
    chain_mem_edgeSet_combinatorialType hG₀ hgen (hxnd (e4 i))
  have hchmem : ∀ i (c : E(combinatorialType M₀.graph)), ch i = c.val ↔ (e4 i).val.val ∈ c.val :=
    fun i c ↦ ⟨fun h ↦ h ▸ mem_chain_self (hxnd _), fun h ↦ (val_eq_chain_of_mem h).symm⟩
  -- at most two of the four edges at `A` share a chain
  have hch : ∀ i j l, ch i = ch j → ch j = ch l → i = j ∨ j = l ∨ i = l := by
    intro i j l hij hjl
    by_contra hne
    push Not at hne
    obtain ⟨h1, h2, h3⟩ := hne
    set c : E(combinatorialType M₀.graph) := ⟨ch i, hchE i⟩
    have hle : (combinatorialType M₀.graph).incMult c.val A.val ≤ 2 := by
      unfold Graph.incMult
      split_ifs <;> omega
    rw [incMult_combinatorialType_eq_ncard c.prop hessA] at hle
    have hv : ∀ x : M₀.graph.ndEdges A.val, ch i = ch (e4.symm x) →
        x.val.val ∈ {f | f ∈ c.val ∧ M₀.graph.Inc f A.val} := fun x hx ↦ by
      refine ⟨?_, x.prop.1⟩
      have := (hchmem (e4.symm x) c).mp hx.symm
      rwa [Equiv.apply_symm_apply] at this
    have hsub : ({(e4 i).val.val, (e4 j).val.val, (e4 l).val.val} : Finset _) ⊆
        (Set.toFinite {f | f ∈ c.val ∧ M₀.graph.Inc f A.val}).toFinset := by
      intro f hf
      rw [Set.Finite.mem_toFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact hv (e4 i) (by rw [Equiv.symm_apply_apply])
      · exact hv (e4 j) (by rw [Equiv.symm_apply_apply, hij])
      · exact hv (e4 l) (by rw [Equiv.symm_apply_apply, hij, hjl])
    have hinj : ∀ a b, (e4 a).val.val = (e4 b).val.val → a = b := fun a b h ↦
      e4.injective (Subtype.ext (Subtype.ext h))
    have hcard : ({(e4 i).val.val, (e4 j).val.val, (e4 l).val.val} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h ↦ h2 (hinj _ _ h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ h1 (hinj _ _ h), fun h ↦ h3 (hinj _ _ h)⟩
    have := Finset.card_le_card hsub
    rw [hcard, ← Set.ncard_eq_toFinset_card _] at this
    omega
  -- the Types as subsets of `Fin 4`
  set T4 : Finset (Fin 4) := Finset.univ.filter fun i ↦ e4 i ∈ T' with hT4
  have hmemT : ∀ i, i ∈ T4 ↔ e4 i ∈ T' := fun i ↦ by simp [hT4]
  have hS4 : ∀ i, i ∈ ({0, s.succ} : Finset (Fin 4)) ↔ e4 i ∈ ({e4 0, e4 s.succ} : Set _) :=
    fun i ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq]
  have hT4' : T4 = {0, s'.succ} ∨ T4ᶜ = {0, s'.succ} := by
    rcases hT with h | h
    · left
      ext i
      rw [hmemT, h]
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq]
    · right
      ext i
      rw [Finset.mem_compl, hmemT, ← Set.mem_compl_iff, h]
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq]
  -- the four edges in an edge `c` of `H₀`, through `ψ`
  have hcase : ∀ (P : Fin 4 → Prop) (Q : M₀.graph.ndEdges A.val → Prop), (∀ i, P i ↔ Q (e4 i)) →
      ∀ c, (∃ i, P i ∧ ch i = c) ↔ ∃ (e : β) (he : e ∈ E(K.contract {k})),
        (ψ.edgeEquiv ⟨e, he⟩).val = c ∧ ∃ x, Q x ∧ x.val.val ∈ (ψ.edgeEquiv ⟨e, he⟩).val := by
    intro P Q hPQ c
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨⟨e, he⟩, hψe⟩ := ψ.edgeEquiv.surjective ⟨ch i, hchE i⟩
      refine ⟨e, he, by rw [hψe], e4 i, (hPQ i).mp hi, ?_⟩
      rw [hψe]
      exact mem_chain_self (hxnd _)
    · rintro ⟨e, he, rfl, x, hx, hxe⟩
      refine ⟨e4.symm x, (hPQ _).mpr (by rwa [Equiv.apply_symm_apply]), ?_⟩
      exact (hchmem _ (ψ.edgeEquiv ⟨e, he⟩)).mpr (by rwa [Equiv.apply_symm_apply])
  refine eq_or_typeSwap_of_agree ch hch hT4' (fun c ↦ ?_) (fun c ↦ ?_)
  · rw [show (∃ i ∈ ({0, s.succ} : Finset (Fin 4)), ch i = c) ↔ ∃ i, i ∈ ({0, s.succ} :
        Finset (Fin 4)) ∧ ch i = c from Iff.rfl,
      show (∃ i ∈ T4, ch i = c) ↔ ∃ i, i ∈ T4 ∧ ch i = c from Iff.rfl,
      hcase _ _ hS4 c, hcase _ _ hmemT c]
    exact exists_congr fun e ↦ exists_congr fun he ↦ and_congr_right fun _ ↦ by
      simpa only [exists_prop] using hin e he
  · rw [show (∃ i ∉ ({0, s.succ} : Finset (Fin 4)), ch i = c) ↔ ∃ i, i ∉ ({0, s.succ} :
        Finset (Fin 4)) ∧ ch i = c from Iff.rfl,
      show (∃ i ∉ T4, ch i = c) ↔ ∃ i, i ∉ T4 ∧ ch i = c from Iff.rfl,
      hcase _ (fun x ↦ x ∉ ({e4 0, e4 s.succ} : Set _)) (fun i ↦ (hS4 i).not) c,
      hcase _ (fun x ↦ x ∉ T') (fun i ↦ (hmemT i).not) c]
    exact exists_congr fun e ↦ exists_congr fun he ↦ and_congr_right fun _ ↦ by
      simpa only [exists_prop] using hout e he

/-- Exchanging two of the four edges twice gives back the Type. -/
theorem typeSwap_typeSwap (a b : Fin 4) (s : Fin 3) : typeSwap a b (typeSwap a b s) = s := by
  revert a b s
  decide

end GluingDatum

variable {α β : Type*} {n : ℕ}

/-- A marked branch over `K` with the point `y₀` on the facet of its cone at the tree edge
`edge`, with a limit at `edge` that keeps the genus and loses one edge of `H` (a wall of the
second kind). The analogue of `DV19.FacetRep` (first kind, `|E(H₀)| = |E(H)|`). -/
structure NFacetRep (K : Graph α β) (lam : E(K) ≃ Fin (6 * n - 3))
    (y₀ : Fin (6 * n - 3) → ℝ) where
  /-- The marked branch. -/
  rep : MarkedRep K n
  /-- The tree edge of the facet. -/
  edge : E(rep.tree)
  /-- `y₀` is on the facet at `edge`. -/
  face : y₀ ∈ (rep.labelling lam).face ((rep.labelling lam).tree edge)
  /-- The limit at `edge`. -/
  limit : GluingDatum (rep.tree.contract {edge.val}) (n + 1)
  isLimit : limit.IsLimit rep.datum
  genus_eq : limit.graph.genus = rep.datum.graph.genus
  card_eq : Nat.card E(combinatorialType limit.graph) + 1 = 6 * n - 3

namespace NFacetRep

variable {K K₁ K₂ K₃ : Graph α β} {lam : E(K) ≃ Fin (6 * n - 3)}
  {lam₁ : E(K₁) ≃ Fin (6 * n - 3)} {lam₂ : E(K₂) ≃ Fin (6 * n - 3)}
  {lam₃ : E(K₃) ≃ Fin (6 * n - 3)} {y₀ : Fin (6 * n - 3) → ℝ}

instance (X : NFacetRep K lam y₀) : (X.rep.tree.contract {X.edge.val}).Loopless :=
  (X.rep.datum.isTree.contract _).loopless

/-- Sanity check, degenerate: for `n = 0` there are no facet representatives (no marked
branches at all). -/
example (K : Graph α β) (lam : E(K) ≃ Fin (6 * 0 - 3)) (y₀ : Fin (6 * 0 - 3) → ℝ)
    (X : NFacetRep K lam y₀) : False := by
  have h1 := X.rep.isFD.two_le_genus
  have h2 := X.rep.isFD.2.2
  simp only [mul_zero, Nat.cast_zero] at h2
  omega

/-- Two facet representatives, over graphs `K₁` and `K₂` with labels `λ₁` and `λ₂`, are
*related* when an isomorphism of their limits carries the row labels
(`DV19.GluingDatum.SourceVia`). -/
def Rel (X : NFacetRep K₁ lam₁ y₀) (Y : NFacetRep K₂ lam₂ y₀) : Prop :=
  ∃ f : X.limit.Iso Y.limit,
    GluingDatum.SourceVia (X.rep.labelling lam₁) (Y.rep.labelling lam₂) f

theorem Rel.refl (X : NFacetRep K lam y₀) : X.Rel X :=
  ⟨GluingDatum.Iso.refl _, GluingDatum.SourceVia.refl _⟩

theorem Rel.symm {X : NFacetRep K₁ lam₁ y₀} {Y : NFacetRep K₂ lam₂ y₀} (h : X.Rel Y) :
    Y.Rel X :=
  let ⟨f, hf⟩ := h
  ⟨f.symm, hf.symm Y.isLimit⟩

theorem Rel.trans {X : NFacetRep K₁ lam₁ y₀} {Y : NFacetRep K₂ lam₂ y₀}
    {Z : NFacetRep K₃ lam₃ y₀} (h : X.Rel Y) (h' : Y.Rel Z) : X.Rel Z :=
  let ⟨f, hf⟩ := h
  let ⟨g, hg⟩ := h'
  ⟨f.trans g, hf.trans X.isLimit X.genus_eq Y.isLimit Y.genus_eq Y.rep.isFD.two_le_genus hg⟩

/-- Sanity check: relatedness is symmetric and passes through a third representative. -/
example (X Y Z : NFacetRep K lam y₀) (h : X.Rel Y) (h' : Z.Rel Y) : X.Rel Z :=
  h.trans h'.symm

/-- Facet representatives of equivalent marked branches are related: the isomorphism of datums
sends the facet edge to the facet edge (`y₀` is on one facet only) and induces an isomorphism of
the limits that carries the row labels (`DV19.GluingDatum.SourceVia.exists_of_iso`). As
`DV19.FacetRep.rel_of_equiv`. -/
theorem rel_of_equiv {X Y : NFacetRep K lam y₀} (h : X.rep.Equiv Y.rep) : X.Rel Y := by
  obtain ⟨ψ, hψ⟩ := h
  have hs := MarkedRep.labelling_source_iso hψ lam
  have hface := GluingDatum.Labelling.mem_face_of_iso ψ hs X.face
  have ht : ψ.tree.edgeEquiv X.edge = Y.edge := by
    have := GluingDatum.Labelling.eq_of_mem_face
      ((Y.rep.labelling lam).det_matrix_ne_zero Y.rep.isFD) hface Y.face
    rw [GluingDatum.Labelling.colPerm_tree] at this
    exact (Y.rep.labelling lam).tree.injective this
  exact GluingDatum.SourceVia.exists_of_iso X.isLimit Y.isLimit ψ ht hs

/-- `H(M) ≅ H` has `6n - 3` edges. -/
theorem card_edgeSet_rep (X : NFacetRep K lam y₀) :
    Nat.card E(combinatorialType X.rep.datum.graph) = 6 * n - 3 := by
  rw [Nat.card_congr (X.rep.labelling lam).source, Nat.card_fin]

/-- `K / h ≅ H₀` for the edge `h` of `K` that the limit contracts (marked onto the edge of `H(M)`
above the facet edge), read through the marking and F2b
(`DV19.GluingDatum.CompatibleMember.exists_contract_iso`, for `M` as its own member). An edge `e`
of `K / h` goes to the chain of `G₀` whose edges lie, in `G`, in the chain marking `e`. -/
theorem exists_contract_iso (X : NFacetRep K lam y₀) {h : E(K)}
    (hh : (X.rep.marking.edgeEquiv h).val ⊆ X.rep.datum.edgesAbove X.edge) :
    ∃ ψ : (K.contract {h.val}).Iso (combinatorialType X.limit.graph),
      ∀ e (he : e ∈ E(K.contract {h.val})) e₀, e₀ ∈ (ψ.edgeEquiv ⟨e, he⟩).val ↔
        X.isLimit.edgeOver e₀ ∈ (X.rep.marking.edgeEquiv ⟨e, he.1⟩).val := by
  classical
  set μ := X.rep.marking with hμ
  set L := X.rep.labelling lam
  have hm : 6 * n - 3 ≤ Nat.card E(combinatorialType X.limit.graph) + 1 := by
    rw [X.card_eq]
  have hN : X.rep.datum.InPStar (2 * n) X.limit :=
    GluingDatum.InCStar.inPStar ⟨X.rep.isFD, X.edge, X.limit, X.isLimit,
      ⟨GluingDatum.Iso.refl X.limit⟩⟩
  have hH : Nat.card E(combinatorialType X.limit.graph) + 1 =
      Nat.card E(combinatorialType X.rep.datum.graph) := by
    rw [X.card_eq, X.card_edgeSet_rep]
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : ((combinatorialType X.rep.datum.graph).contract
      {(μ.edgeEquiv h).val}).Iso (combinatorialType X.limit.graph), ∀ c, (Φ'.edgeEquiv c).val =
        (GluingDatum.Iso.refl X.limit).graphEdge ⁻¹' (X.isLimit.edgeOver ⁻¹' c.val) :=
    GluingDatum.CompatibleMember.exists_contract_iso X.rep.isFD X.genus_eq hH
      (GluingDatum.CompatibleMember.self L X.isLimit hm) hN (GluingDatum.Iso.refl X.limit) hh
  have hS : ∀ e : E(K), e.val ∈ ({h.val} : Set β) ↔
      (μ.edgeEquiv e).val ∈ ({(μ.edgeEquiv h).val} : Set (Set _)) := fun e ↦ by
    simp only [Set.mem_singleton_iff]
    exact ⟨fun he ↦ by rw [show e = h from Subtype.ext he],
      fun he ↦ congrArg Subtype.val (μ.edgeEquiv.injective (Subtype.ext he))⟩
  refine ⟨(μ.contract hS).trans Φ', fun e he e₀ ↦ ?_⟩
  rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, hΦ']
  simp only [Set.mem_preimage, GluingDatum.Iso.refl_graphEdge]
  rfl

/-- A marked branch over `K₂` from a member of the star of `X` marked through `γ : K₂ ≅ H(N)`
(keeping the labels): put `N` on the standard tree types
(`DV19.GluingDatum.IsFD.exists_markedRep_equiv`), carry the facet across (Lemma 69,
`DV19.GluingDatum.CompatibleAt.mem_face`), take its limit at the face point
(`DV19.GluingDatum.exists_isLimit_of_mem_face_of_eq_zero`: `y₀` vanishes only at the label `i₀`
of a non-loop of `K₂`), and compose the identifications of the limits. The analogue of
`DV19.FacetRep.exists_rel_of_compatibleMember` at a wall of the second kind. -/
theorem exists_rel_of_marking (X : NFacetRep K₁ lam₁ y₀) {i₀ : Fin (6 * n - 3)}
    (hy₀ : y₀ i₀ = 0) (hpos : ∀ i, i ≠ i₀ → 0 < y₀ i)
    (N : GluingDatum.CompatibleMember (X.rep.labelling lam₁) X.limit) (f : X.limit.Iso N.limit)
    (hf : GluingDatum.CompatibleVia (X.rep.labelling lam₁) N.labelling f)
    (hN : N.datum.IsFD (2 * n)) (lam₂ : E(K₂) ≃ Fin (6 * n - 3))
    (hloop : ∀ x, ¬ K₂.IsLink (lam₂.symm i₀).val x x)
    (γ : K₂.Iso (combinatorialType N.datum.graph))
    (hγ : ∀ e, N.labelling.source (γ.edgeEquiv e) = lam₂ e) :
    ∃ (Y : NFacetRep K₂ lam₂ y₀) (ψ : N.datum.Iso Y.rep.datum), X.Rel Y ∧
      ∀ h, (Y.rep.labelling lam₂).source (ψ.typeEdgeEquiv h) = N.labelling.source h := by
  have hgN : N.limit.graph.genus = N.datum.graph.genus := by
    obtain ⟨f', -⟩ := N.compatibleAt.2.2.2.2.2
    rw [f'.toGraphIso.genus_eq, X.genus_eq, X.rep.isFD.2.2, hN.2.2]
  -- `N` on the standard tree types, marked through `γ`
  obtain ⟨Q, ψ, hψ⟩ := hN.exists_markedRep_equiv γ
  have hs : ∀ h, (Q.labelling lam₂).source (ψ.typeEdgeEquiv h) = N.labelling.source h := by
    intro h
    obtain ⟨x, rfl⟩ := γ.edgeEquiv.surjective h
    rw [hψ x, hγ x]
    simp [MarkedRep.labelling]
  -- the facet of `Q` and its limit
  have hfQ := GluingDatum.Labelling.mem_face_of_iso ψ hs
    (N.compatibleAt.mem_face X.genus_eq hgN X.face)
  rw [GluingDatum.Labelling.colPerm_tree] at hfQ
  have hloopQ : ∀ x, ¬ (combinatorialType Q.datum.graph).IsLink
      ((Q.labelling lam₂).source.symm i₀).val x x := by
    intro x hx
    have hsrc : (Q.labelling lam₂).source.symm i₀ = Q.marking.edgeEquiv (lam₂.symm i₀) := by
      simp [MarkedRep.labelling]
    rw [hsrc] at hx
    obtain ⟨x', hx'⟩ := Q.marking.vertexEquiv.surjective ⟨x, hx.left_mem⟩
    have hx'' : (combinatorialType Q.datum.graph).IsLink (Q.marking.edgeEquiv (lam₂.symm i₀))
        (Q.marking.vertexEquiv x') (Q.marking.vertexEquiv x') := by
      rw [hx']
      exact hx
    exact hloop x' ((Q.marking.map_isLink_iff _ _ _).mp hx'')
  obtain ⟨M₀, hlim, hg, hH⟩ :=
    GluingDatum.exists_isLimit_of_mem_face_of_eq_zero (Q.labelling lam₂) Q.isFD hfQ hy₀ hpos
      hloopQ
  let Y : NFacetRep K₂ lam₂ y₀ := ⟨Q, (Q.labelling lam₂).tree.symm
    ((Q.labelling lam₂).tree (ψ.tree.edgeEquiv N.edge)), by rwa [Equiv.apply_symm_apply], M₀,
    hlim, hg, hH⟩
  have ht : ψ.tree.edgeEquiv N.edge = Y.edge := by simp [Y]
  obtain ⟨ψ₀, hψ₀⟩ := GluingDatum.SourceVia.exists_of_iso N.isLimit Y.isLimit ψ ht hs
  exact ⟨Y, ψ, ⟨f.trans ψ₀, hf.sourceVia.trans X.isLimit X.genus_eq N.isLimit hgN
    hN.two_le_genus hψ₀⟩, hs⟩

/-- **The count of a group at a wall of the second kind** (Var26, §5.1 and Theorem 5.4, marked
form). Let `X` be a facet representative at `y₀` (zero exactly at the label `i₀`), with the star
`N s q` of its limit (`DV19.GluingDatum.star_nontrivalent`: Types `s`, `n'` members each). Let
`K₂` be a connected trivalent graph whose edge `k` labelled `i₀` joins `u ≠ v`, with a labelled
`ψ : K₂ / k ≅ H₀`. Then the marked classes over `K₂` related to `X` are exactly `n'`, each with
the `|Mult|` of a member:
* `K₂` resolves `A` like one Type `s₀` (`DV19.GluingDatum.exists_type_of_contract_iso`), so the
  members of Type `s₀` mark `K₂`
  (`DV19.GluingDatum.CompatibleMember.HasSplitVia.exists_marking`) and give `n'` related classes
  (`DV19.NFacetRep.exists_rel_of_marking`), distinct by P2
  (`DV19.GluingDatum.star_nontrivalent_eq_of_sameBranch`);
* a related class is a member of the star marking `K₂`, so its Type is `s₀` or the Type
  exchanged with it by a loop of `H₀` at `A`
  (`DV19.GluingDatum.CompatibleMember.HasSplitVia.inc_iff_of_marking`,
  `DV19.GluingDatum.eq_or_typeSwap_of_inc_iff`), and then it is one of the former by P2b
  (`DV19.GluingDatum.loopWall_sameBranch_of_chain`). -/
theorem ncard_rel_eq (X : NFacetRep K₁ lam₁ y₀) (hn : 2 ≤ n) {i₀ : Fin (6 * n - 3)}
    (hy₀ : y₀ i₀ = 0) (hpos : ∀ i, i ≠ i₀ → 0 < y₀ i) [Finite V(K₂)] [Finite E(K₂)]
    (hK₂ : K₂.Connected) (hV : 3 < V(K₂).encard) (h3 : ∀ x ∈ V(K₂), K₂.degree x = 3)
    (lam₂ : E(K₂) ≃ Fin (6 * n - 3)) {u v : α} (hk : K₂.IsLink (lam₂.symm i₀).val u v)
    (huv : u ≠ v)
    (ψ : (K₂.contract {(lam₂.symm i₀).val}).Iso (combinatorialType X.limit.graph))
    (hψ : ∀ e (he : e ∈ E(K₂.contract {(lam₂.symm i₀).val})) e₀
      (c : E(combinatorialType X.rep.datum.graph)),
      e₀ ∈ (ψ.edgeEquiv ⟨e, he⟩).val → X.isLimit.edgeOver e₀ ∈ c.val →
        lam₂ ⟨e, he.1⟩ = (X.rep.labelling lam₁).source c)
    (hk₁ : ∀ c : E(combinatorialType X.rep.datum.graph),
      c.val ⊆ X.rep.datum.edgesAbove X.edge → i₀ = (X.rep.labelling lam₁).source c)
    {u₀ v₀ : V(X.rep.tree)} (huvT : X.rep.tree.IsLink X.edge.val u₀.val v₀.val)
    {A : V(X.limit.graph)} (hA : X.limit.graph.ndDegree A.val = 4)
    (hrest : ∀ B : V(X.limit.graph), B ≠ A → X.limit.graph.ndDegree B.val ≤ 3)
    (e4 : Fin 4 ≃ X.limit.graph.ndEdges A.val) {n' : ℕ}
    {N : Fin 3 → Fin n' → GluingDatum.CompatibleMember (X.rep.labelling lam₁) X.limit}
    {f : ∀ s q, X.limit.Iso (N s q).limit}
    (hs : GluingDatum.IsStarList (2 * n) (X.rep.labelling lam₁) X.limit
      (fun p : Fin (3 * n') ↦ N (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (fun p ↦ f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))
    (hsplit : ∀ s q, (N s q).HasSplitVia (f s q) A {e4 0, e4 s.succ}) :
    {c : MarkedClass K₂ n | ∃ Y : NFacetRep K₂ lam₂ y₀, ⟦Y.rep⟧ = c ∧ X.Rel Y}.ncard = n' ∧
      ∀ c ∈ {c : MarkedClass K₂ n | ∃ Y : NFacetRep K₂ lam₂ y₀, ⟦Y.rep⟧ = c ∧ X.Rel Y},
        ∃ s q, c.absMult lam₂ = |(N s q).labelling.signedMult| := by
  classical
  have hM := X.rep.isFD
  have hH : Nat.card E(combinatorialType X.limit.graph) + 1 =
      Nat.card E(combinatorialType X.rep.datum.graph) := by
    rw [X.card_eq, X.card_edgeSet_rep]
  have hg3 : (3 : ℤ) ≤ 2 * n := by omega
  have hgM : 2 ≤ X.rep.datum.graph.genus := hM.two_le_genus
  have hgen : 2 ≤ X.limit.graph.genus := by rw [X.genus_eq]; exact hgM
  -- the members of the star
  have hmemV' : ∀ x : Fin 3 × Fin n', GluingDatum.CompatibleVia (X.rep.labelling lam₁)
      (N x.1 x.2).labelling (f x.1 x.2) := by
    intro x
    obtain ⟨p, rfl⟩ := finProdFinEquiv.symm.surjective x
    exact hs.1 p
  have hmemV : ∀ s q, GluingDatum.CompatibleVia (X.rep.labelling lam₁) (N s q).labelling
      (f s q) := fun s q ↦ hmemV' (s, q)
  have hFD' : ∀ x : Fin 3 × Fin n', (N x.1 x.2).datum.IsFD (2 * n) := by
    intro x
    obtain ⟨p, rfl⟩ := finProdFinEquiv.symm.surjective x
    exact hs.2.1 p
  have hFD : ∀ s q, (N s q).datum.IsFD (2 * n) := fun s q ↦ hFD' (s, q)
  have hP : ∀ s q, (N s q).datum.InPStar (2 * n) X.limit := fun s q ↦
    GluingDatum.InCStar.inPStar ⟨hFD s q, (N s q).edge, (N s q).limit, (N s q).isLimit,
      ⟨(f s q).symm⟩⟩
  have hgN : ∀ s q, (N s q).limit.graph.genus = (N s q).datum.graph.genus := fun s q ↦
    (N s q).genus_limit hM X.genus_eq (hP s q) (f s q)
  -- the Type of `K₂`
  have hw4 : (K₂.contract {(lam₂.symm i₀).val}).degree
      (contractVertex {(lam₂.symm i₀).val} ⟨u, hk.left_mem⟩).val = 4 := by
    have := Graph.degree_contract_singleton hk huv
    rw [h3 u hk.left_mem, h3 v hk.right_mem] at this
    change (K₂.contract {(lam₂.symm i₀).val}).degree (Quot.mk _ u) = 4
    omega
  obtain ⟨s₀, u', v', hk', huv', hu', hv'⟩ :=
    GluingDatum.exists_type_of_contract_iso hgen hrest e4 hk huv (h3 u hk.left_mem) hw4 ψ
  have hk₁' : ∀ c : E(combinatorialType X.rep.datum.graph),
      c.val ⊆ X.rep.datum.edgesAbove X.edge →
        lam₂ ⟨(lam₂.symm i₀).val, hk'.edge_mem⟩ = (X.rep.labelling lam₁).source c :=
      fun c hc ↦ by
    rw [← hk₁ c hc]
    simp
  -- the members of Type `s₀` mark `K₂`
  have hmark : ∀ q, ∃ γ : K₂.Iso (combinatorialType (N s₀ q).datum.graph),
      ∀ e, (N s₀ q).labelling.source (γ.edgeEquiv e) = lam₂ e := fun q ↦
    (hsplit s₀ q).exists_marking hM X.isLimit X.genus_eq hH hA (hP s₀ q) (hmemV s₀ q).sourceVia
      hK₂ hV lam₂ hk' huv' ψ hψ hk₁' hu' hv'
  choose γ hγ using hmark
  have hloop : ∀ x, ¬ K₂.IsLink (lam₂.symm i₀).val x x := fun x hx ↦ by
    rcases hx.eq_and_eq_or_eq_and_eq hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact huv (h1.symm.trans h2)
    · exact huv (h1.symm.trans h2).symm
  choose Y ψY hXY hψY using fun q ↦
    X.exists_rel_of_marking hy₀ hpos (N s₀ q) (f s₀ q) (hmemV s₀ q) (hFD s₀ q) lam₂ hloop (γ q)
      (hγ q)
  let φ : Fin n' → MarkedClass K₂ n := fun q ↦ ⟦(Y q).rep⟧
  -- distinct members give distinct classes (P2)
  have hφinj : Function.Injective φ := by
    intro q q' hqq
    have h' : (Y q).rep.Equiv (Y q').rep := Quotient.exact hqq
    obtain ⟨χ, hχ⟩ := h'
    have hs' := MarkedRep.labelling_source_iso hχ lam₂
    refine GluingDatum.star_nontrivalent_eq_of_sameBranch _ huvT hM X.isLimit X.genus_eq hH hg3 A
      hA e4 hs hsplit s₀ (GluingDatum.CompatibleMember.sameBranch_of_source_iso hM X.genus_eq
        (hFD s₀ q) (hFD s₀ q') ((ψY q).trans (χ.trans (ψY q').symm)) fun h ↦ ?_)
    rw [GluingDatum.Iso.typeEdgeEquiv_trans, GluingDatum.Iso.typeEdgeEquiv_trans, ← hψY q',
      GluingDatum.Iso.typeEdgeEquiv_apply_symm, hs', hψY q]
  -- `A` is essential
  have : Finite E(X.limit.graph) := by rw [GluingDatum.edgeSet_graph]; infer_instance
  have : Finite E(X.limit.graph.deleteDangling) :=
    (Set.toFinite E(X.limit.graph)).subset edgeSet_deleteDangling_subset |>.to_subtype
  have : X.limit.graph.deleteDangling.Loopless := Loopless.anti deleteDangling_le
  have hessA : A.val ∈ essentialVertices X.limit.graph := by
    have hd : X.limit.graph.deleteDangling.degree A.val = 4 := by
      rw [degree_eq_incidenceCount]
      exact hA
    obtain ⟨e, he⟩ := exists_inc_of_degree_ne_zero (G := X.limit.graph.deleteDangling)
      (x := A.val) (by omega)
    exact ⟨he.vertex_mem, by omega⟩
  -- every related class is one of these
  have hsurj : ∀ Z : NFacetRep K₂ lam₂ y₀, X.Rel Z → ∃ q, (Y q).rep.Equiv Z.rep := by
    rintro Z ⟨f₁, hf₁⟩
    have hm₂ := Z.card_edgeSet_rep
    obtain ⟨L₂, hc, hv⟩ := GluingDatum.Labelling.exists_compatibleAt_via _ X.isLimit Z.isLimit f₁
      X.genus_eq Z.genus_eq (by rw [X.card_eq]) hm₂
    have hsrc : L₂.source = (Z.rep.labelling lam₂).source :=
      GluingDatum.SourceVia.source_eq_of_card_add_one X.isLimit X.genus_eq hgM Z.isLimit
        Z.genus_eq (Z.card_eq.trans hm₂.symm) hv.sourceVia hf₁
    let N' : GluingDatum.CompatibleMember (X.rep.labelling lam₁) X.limit :=
      ⟨Fin (6 * n - 2), Fin (6 * n - 3), Z.rep.tree, Z.rep.datum, L₂, Z.edge, Z.limit, hc⟩
    have hPN' : N'.datum.InPStar (2 * n) X.limit :=
      GluingDatum.InCStar.inPStar ⟨Z.rep.isFD, Z.edge, Z.limit, Z.isLimit, ⟨f₁.symm⟩⟩
    obtain ⟨p, hb⟩ := hs.2.2.2 N' f₁ hv Z.rep.isFD
    dsimp only at hb
    generalize finProdFinEquiv.symm p = x at hb
    obtain ⟨s', q'⟩ := x
    -- `N'` has the Type `s'` of `N s' q'`, and marks `K₂` through the marking of `Z`
    have hsp' : N'.HasSplitVia f₁ A {e4 0, e4 s'.succ} :=
      GluingDatum.LoopWallInternal.hasSplitVia_of_sameBranchVia huvT hM X.isLimit X.genus_eq hH
        hA e4 (hP s' q') hPN' (hmemV s' q') hv (hsplit s' q') hb
    have hγZ : ∀ e, N'.labelling.source (Z.rep.marking.edgeEquiv e) = lam₂ e := fun e ↦ by
      change L₂.source _ = _
      rw [hsrc]
      simp [MarkedRep.labelling]
    have hinc := hsp'.inc_iff_of_marking hM X.isLimit X.genus_eq hH hA hPN' hv.sourceVia lam₂ hk'
      ψ hψ hk₁' Z.rep.marking hγZ
    -- so its Type is `s₀`, or exchanged with `s₀` by a loop at `A`
    have htype : s' = s₀ ∨ ∃ a b, a ≠ b ∧
        chain X.limit.graph (e4 a).val.val = chain X.limit.graph (e4 b).val.val ∧
          s' = GluingDatum.typeSwap a b s₀ := by
      rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact GluingDatum.eq_or_typeSwap_of_inc_iff hgen hessA e4 ψ (T' := {e4 0, e4 s'.succ})
          (.inl rfl) (fun e he ↦ (hu' e he).symm.trans (h1 e he))
          (fun e he ↦ (hv' e he).symm.trans (h2 e he))
      · exact GluingDatum.eq_or_typeSwap_of_inc_iff hgen hessA e4 ψ
          (T' := ({e4 0, e4 s'.succ} : Set _)ᶜ) (.inr (compl_compl _))
          (fun e he ↦ (hu' e he).symm.trans ((h1 e he).trans Iff.rfl))
          (fun e he ↦ (hv' e he).symm.trans ((h2 e he).trans (by
            simp only [Set.mem_compl_iff, not_not])))
    obtain ⟨ω, -, hω⟩ := hb.sameBranch X.genus_eq (hgN s' q') (hmemV s' q') hv
    rcases htype with rfl | ⟨a, b, hab, hch, hsw⟩
    · refine ⟨q', MarkedRep.equiv_of_iso lam₂ ((ψY q').symm.trans ω) fun h ↦ ?_⟩
      rw [GluingDatum.Iso.typeEdgeEquiv_trans, ← hsrc]
      change L₂.source (ω.typeEdgeEquiv ((ψY q').symm.typeEdgeEquiv h)) = _
      rw [hω, ← hψY q', GluingDatum.Iso.typeEdgeEquiv_apply_symm]
    · obtain rfl := hsw
      obtain ⟨q'', hb2⟩ := GluingDatum.loopWall_sameBranch_of_chain _ huvT hM X.isLimit X.genus_eq
        hH hg3 A hA e4 hs hsplit hab hch (GluingDatum.typeSwap a b s₀) q'
      rw [GluingDatum.typeSwap_typeSwap] at hb2
      obtain ⟨ω₂, -, hω₂⟩ := hb2
      refine ⟨q'', MarkedRep.equiv_of_iso lam₂ ((ψY q'').symm.trans (ω₂.symm.trans ω))
        fun h ↦ ?_⟩
      rw [GluingDatum.Iso.typeEdgeEquiv_trans, GluingDatum.Iso.typeEdgeEquiv_trans, ← hsrc]
      change L₂.source (ω.typeEdgeEquiv (ω₂.symm.typeEdgeEquiv
        ((ψY q'').symm.typeEdgeEquiv h))) = _
      rw [hω, ← hω₂, GluingDatum.Iso.typeEdgeEquiv_apply_symm, ← hψY q'',
        GluingDatum.Iso.typeEdgeEquiv_apply_symm]
  have hG : {c : MarkedClass K₂ n | ∃ Z : NFacetRep K₂ lam₂ y₀, ⟦Z.rep⟧ = c ∧ X.Rel Z} =
      Set.range φ := by
    ext c
    constructor
    · rintro ⟨Z, rfl, hXZ⟩
      obtain ⟨q, hq⟩ := hsurj Z hXZ
      exact ⟨q, Quotient.sound hq⟩
    · rintro ⟨q, rfl⟩
      exact ⟨Y q, rfl, hXY q⟩
  refine ⟨?_, ?_⟩
  · rw [hG, Set.ncard_range_of_injective hφinj, Nat.card_fin]
  · rw [hG]
    rintro _ ⟨q, rfl⟩
    refine ⟨s₀, q, ?_⟩
    exact (GluingDatum.Labelling.abs_signedMult_eq_of_iso (ψY q) (hψY q)).symm

/-- The count of a group, uniform in the graph: the star of the limit of `X` gives `n' ≥ 1` and
`μ` such that every connected trivalent `K₂` resolving `H₀` (through a labelled
`ψ : K₂ / k ≅ H₀`, `k` the edge labelled `i₀`) has exactly `n'` marked classes related to `X`,
each with `|Mult| = μ` (`DV19.NFacetRep.ncard_rel_eq`, with the star of
`DV19.GluingDatum.star_nontrivalent` at the 4-valent vertex of
`DV19.GluingDatum.IsLimit.nontrivalent_vertex`). -/
theorem exists_count (X : NFacetRep K₁ lam₁ y₀) (hn : 2 ≤ n) {i₀ : Fin (6 * n - 3)}
    (hy₀ : y₀ i₀ = 0) (hpos : ∀ i, i ≠ i₀ → 0 < y₀ i) :
    ∃ (n' : ℕ) (μ : ℝ), 0 < n' ∧ ∀ (K₂ : Graph α β) (_ : Finite V(K₂)) (_ : Finite E(K₂)),
      K₂.Connected → 3 < V(K₂).encard → (∀ x ∈ V(K₂), K₂.degree x = 3) →
      ∀ (lam₂ : E(K₂) ≃ Fin (6 * n - 3)) (u v : α), K₂.IsLink (lam₂.symm i₀).val u v → u ≠ v →
      ∀ ψ : (K₂.contract {(lam₂.symm i₀).val}).Iso (combinatorialType X.limit.graph),
      (∀ e (he : e ∈ E(K₂.contract {(lam₂.symm i₀).val})) e₀
        (c : E(combinatorialType X.rep.datum.graph)),
        e₀ ∈ (ψ.edgeEquiv ⟨e, he⟩).val → X.isLimit.edgeOver e₀ ∈ c.val →
          lam₂ ⟨e, he.1⟩ = (X.rep.labelling lam₁).source c) →
      (∀ c : E(combinatorialType X.rep.datum.graph),
        c.val ⊆ X.rep.datum.edgesAbove X.edge → i₀ = (X.rep.labelling lam₁).source c) →
      {c : MarkedClass K₂ n | ∃ Y : NFacetRep K₂ lam₂ y₀, ⟦Y.rep⟧ = c ∧ X.Rel Y}.ncard = n' ∧
        ∀ c ∈ {c : MarkedClass K₂ n | ∃ Y : NFacetRep K₂ lam₂ y₀, ⟦Y.rep⟧ = c ∧ X.Rel Y},
          c.absMult lam₂ = μ := by
  classical
  have hM := X.rep.isFD
  have hH : Nat.card E(combinatorialType X.limit.graph) + 1 =
      Nat.card E(combinatorialType X.rep.datum.graph) := by
    rw [X.card_eq, X.card_edgeSet_rep]
  obtain ⟨u₀, v₀, huv₀⟩ := exists_isLink_of_mem_edgeSet X.edge.prop
  have huvT : X.rep.tree.IsLink X.edge.val (⟨u₀, huv₀.left_mem⟩ : V(X.rep.tree)).val
      (⟨v₀, huv₀.right_mem⟩ : V(X.rep.tree)).val := huv₀
  obtain ⟨A, -, hA, -, hrest⟩ := X.isLimit.nontrivalent_vertex huvT hM X.genus_eq hH
  have hcard : Nat.card (X.limit.graph.ndEdges A.val) = 4 := by
    rw [Nat.card_coe_set_eq, ← ndDegree_eq_ncard_ndEdges, hA]
  have : Finite (X.limit.graph.ndEdges A.val) := Nat.finite_of_card_ne_zero (by omega)
  set e₀ : Fin 4 ≃ X.limit.graph.ndEdges A.val := (Finite.equivFinOfCardEq hcard).symm
  set σ := Tuple.sort fun i ↦ X.limit.edgeIndex (e₀ i).val
  have he : Monotone fun i ↦ X.limit.edgeIndex ((σ.trans e₀) i).val :=
    Tuple.monotone_sort fun i ↦ X.limit.edgeIndex (e₀ i).val
  obtain ⟨n', N, f, hs, hn', hsplit, hmult⟩ := GluingDatum.star_nontrivalent
    (X.rep.labelling lam₁) huvT hM X.isLimit X.genus_eq hH A hA (σ.trans e₀) he
  have hn0 : 0 < n' := by split_ifs at hn' <;> omega
  refine ⟨n', |(N 0 ⟨0, hn0⟩).labelling.signedMult|, hn0,
    fun K₂ hV₂ hE₂ hK₂ hV h3 lam₂ u v hk huv ψ hψ hk₁ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := X.ncard_rel_eq hn hy₀ hpos hK₂ hV h3 lam₂ hk huv ψ hψ hk₁ huvT hA
    (fun B hB ↦ (hrest B hB).1) (σ.trans e₀) hs hsplit
  refine ⟨h1, fun c hc ↦ ?_⟩
  obtain ⟨s, q, hsq⟩ := h2 c hc
  rw [hsq, hmult s q 0 ⟨0, hn0⟩]

end NFacetRep

end DV19
