/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.HomIso
public import DV19.ForMathlib.Graph.Contract

/-!
# Resolution uniqueness

A non-loop edge `h = uv` of `K` is recovered from the contraction `K / h` together with, for every
other edge, whether it meets `u` and whether it meets `v`
(`Graph.Iso.exists_iso_of_contract`). For `K` connected with at least four vertices, the merged
vertex needs no separate hypothesis (`Graph.Iso.exists_iso_of_contract'`); with three vertices it
does, since `φ` may move the merged vertex.

Use: Var26 §5.1 at an N-wall (F1): two resolutions of the four-valent vertex of `H₀` that split
its edges the same way are isomorphic over `H₀`.

- LeanSearch "isomorphism of graph contractions along an edge extends to isomorphism of graphs"
  (only `SimpleGraph.Iso` API);
- grep `contract` in `TauCeti/Combinatorics/Graph` (Serre `collapse` and forests only);
- grep `Iso.*contract` in `DV19/ForMathlib` and `DV19/Background`: `Graph.Iso.contract`
  (ForMathlib/Graph/ContractIso) goes the other way, from `K ≅ K'` to the contractions.
-/

@[expose] public section

open Graph

namespace Graph

variable {α β α' β' : Type*} {K : Graph α β} {K' : Graph α' β'}

/-- Resolution uniqueness. Let `h = uv` and `h' = u'v'` be non-loops, and `φ : K / h ≅ K' / h'` send
the vertex `[u] = [v]` to `[u'] = [v']`. If every edge `e ≠ h` meets `u` exactly when `φ e` meets
`u'`, and meets `v` exactly when `φ e` meets `v'`, then `φ` extends to `K ≅ K'` with `h ↦ h'`. A
loop at `u`, a loop at `v` and an edge parallel to `h` are told apart by these two incidences. -/
theorem Iso.exists_iso_of_contract {h : β} {u v : α} (hh : K.IsLink h u v) (huv : u ≠ v)
    {h' : β'} {u' v' : α'} (hh' : K'.IsLink h' u' v') (huv' : u' ≠ v')
    (φ : (K.contract {h}).Iso (K'.contract {h'}))
    (hw : (φ.vertexEquiv (contractVertex {h} ⟨u, hh.left_mem⟩)).val =
      (contractVertex {h'} ⟨u', hh'.left_mem⟩).val)
    (hu : ∀ e : E(K.contract {h}), K.Inc e.val u ↔ K'.Inc (φ.edgeEquiv e).val u')
    (hv : ∀ e : E(K.contract {h}), K.Inc e.val v ↔ K'.Inc (φ.edgeEquiv e).val v') :
    ∃ ψ : K.Iso K', (ψ.edgeEquiv ⟨h, hh.edge_mem⟩).val = h' ∧
      ∀ e (he : e ∈ E(K.contract {h})),
        (ψ.edgeEquiv ⟨e, he.1⟩).val = (φ.edgeEquiv ⟨e, he⟩).val := by
  classical
  -- the image class of a vertex
  set c : α → Quot (K'.ContractLink {h'}) := fun x ↦
    if hx : x ∈ V(K) then (φ.vertexEquiv (contractVertex {h} ⟨x, hx⟩)).val else Quot.mk _ u'
  have hc : ∀ x (hx : x ∈ V(K)), c x = (φ.vertexEquiv (contractVertex {h} ⟨x, hx⟩)).val :=
    fun x hx ↦ by simp [c, hx]
  have hcV : ∀ x ∈ V(K), ∃ y ∈ V(K'), Quot.mk _ y = c x := fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := (φ.vertexEquiv (contractVertex {h} ⟨x, hx⟩)).prop
    exact ⟨y, hy, by rw [hc x hx]; exact hyx⟩
  have : Nonempty α' := ⟨u'⟩
  choose! r hrV hr using hcV
  set fv : α → α' := fun x ↦ if x = u then u' else if x = v then v' else r x with hfvdef
  have hfu : fv u = u' := by simp [fv]
  have hfv : fv v = v' := by simp [fv, huv.symm]
  have hfo : ∀ x, x ≠ u → x ≠ v → fv x = r x := fun x h1 h2 ↦ by simp [fv, h1, h2]
  have huv₀ : Quot.mk (K.ContractLink {h}) u = Quot.mk _ v := mk_eq_mk_of_isLink rfl hh
  have huv₀' : Quot.mk (K'.ContractLink {h'}) u' = Quot.mk _ v' := mk_eq_mk_of_isLink rfl hh'
  have hcu : c u = Quot.mk _ u' := by rw [hc u hh.left_mem]; exact hw
  have hcv : c v = Quot.mk _ u' := by
    rw [hc v hh.right_mem]
    refine Eq.trans ?_ hw
    congr 2
    exact Subtype.ext (by simp [huv₀])
  -- (K1) `fv x` lies in the class `c x`
  have hK1 : ∀ x ∈ V(K), Quot.mk _ (fv x) = c x := fun x hx ↦ by
    by_cases hxu : x = u
    · rw [hxu, hfu, hcu]
    by_cases hxv : x = v
    · rw [hxv, hfv, hcv, huv₀']
    rw [hfo x hxu hxv]
    exact hr x hx
  have hK2 : ∀ x ∈ V(K), fv x ∈ V(K') := fun x hx ↦ by
    by_cases hxu : x = u
    · rw [hxu, hfu]; exact hh'.left_mem
    by_cases hxv : x = v
    · rw [hxv, hfv]; exact hh'.right_mem
    rw [hfo x hxu hxv]
    exact hrV x hx
  -- (K3) `c` is injective on `V(K)` up to the contraction
  have hK3 : ∀ x ∈ V(K), ∀ y ∈ V(K), c x = c y →
      Quot.mk (K.ContractLink {h}) x = Quot.mk _ y := fun x hx y hy hxy ↦ by
    rw [hc x hx, hc y hy] at hxy
    have := φ.vertexEquiv.injective (Subtype.ext hxy)
    simpa using congrArg Subtype.val this
  -- (K4) other vertices avoid `u'` and `v'`
  have hK4 : ∀ x ∈ V(K), x ≠ u → x ≠ v → fv x ≠ u' ∧ fv x ≠ v' := fun x hx hxu hxv ↦ by
    have hcx : c x ≠ Quot.mk _ u' := fun h' ↦ by
      have := hK3 x hx u hh.left_mem (h'.trans hcu.symm)
      rcases (mk_eq_mk_iff_of_isLink hh).mp this with h'' | h''
      · exact hxu h''
      · exact hxv h''
    refine ⟨fun h' ↦ hcx ?_, fun h' ↦ hcx ?_⟩
    · rw [← hK1 x hx, h']
    · rw [← hK1 x hx, h', huv₀']
  -- (K5) `fv` is injective on `V(K)`
  have hK5 : ∀ x ∈ V(K), ∀ y ∈ V(K), fv x = fv y → x = y := fun x hx y hy hxy ↦ by
    have hq := hK3 x hx y hy (by rw [← hK1 x hx, ← hK1 y hy, hxy])
    rcases (mk_eq_mk_iff_of_isLink' hh).mp hq with h' | ⟨hx', hy'⟩
    · exact h'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · rfl
    · rw [hfu, hfv] at hxy; exact absurd hxy huv'
    · rw [hfu, hfv] at hxy; exact absurd hxy.symm huv'
    · rfl
  -- links of `K / h` go to links of `K' / h'`
  have hmapl : ∀ (e : E(K.contract {h})) x y, x ∈ V(K) → y ∈ V(K) → K.IsLink e.val x y →
      ∃ a b, K'.IsLink (φ.edgeEquiv e).val a b ∧ Quot.mk _ a = c x ∧ Quot.mk _ b = c y := by
    intro e x y hx hy hl
    have hl₀ : (K.contract {h}).IsLink e.val (contractVertex {h} ⟨x, hx⟩).val
        (contractVertex {h} ⟨y, hy⟩).val := ⟨⟨x, y, hl, rfl, rfl⟩, e.prop.2⟩
    have := (φ.map_isLink_iff e (contractVertex {h} ⟨x, hx⟩) (contractVertex {h} ⟨y, hy⟩)).mpr hl₀
    obtain ⟨⟨a, b, hab, ha, hb⟩, -⟩ := this
    exact ⟨a, b, hab, by rw [hc x hx]; exact ha, by rw [hc y hy]; exact hb⟩
  -- (Inc) incidences go along
  have hinc : ∀ (e : E(K.contract {h})) x, x ∈ V(K) → K.Inc e.val x →
      K'.Inc (φ.edgeEquiv e).val (fv x) := by
    intro e x hx hex
    by_cases hxu : x = u
    · rw [hxu, hfu]; exact (hu e).mp (hxu ▸ hex)
    by_cases hxv : x = v
    · rw [hxv, hfv]; exact (hv e).mp (hxv ▸ hex)
    obtain ⟨z, hz⟩ := hex
    obtain ⟨a, b, hab, ha, -⟩ := hmapl e x z hx hz.right_mem hz
    rw [← hK1 x hx] at ha
    rcases (mk_eq_mk_iff_of_isLink' hh').mp ha with h' | ⟨-, h''⟩
    · exact h' ▸ hab.inc_left
    · exact absurd h'' (by have := hK4 x hx hxu hxv; tauto)
  -- (Link) links go along
  have hlink : ∀ (e : E(K.contract {h})) a b, K.IsLink e.val a b →
      K'.IsLink (φ.edgeEquiv e).val (fv a) (fv b) := by
    intro e a b hl
    have ha := hl.left_mem
    have hb := hl.right_mem
    by_cases hab : a = b
    · subst hab
      obtain ⟨a', b', hl', ha', hb'⟩ := hmapl e a a ha ha hl
      have hend : ∀ z, Quot.mk _ z = c a → K'.Inc (φ.edgeEquiv e).val z → z = fv a := by
        intro z hz hzi
        rw [← hK1 a ha] at hz
        by_cases hau : a = u
        · subst hau
          rw [hfu] at hz ⊢
          rcases (mk_eq_mk_iff_of_isLink hh').mp hz with h' | h'
          · exact h'
          · subst h'
            have := (hv e).mpr hzi
            exact absurd ((this.eq_or_eq_of_isLink hl).elim id id) huv.symm
        by_cases hav : a = v
        · subst hav
          rw [hfv] at hz ⊢
          rcases (mk_eq_mk_iff_of_isLink hh'.symm).mp hz with h' | h'
          · exact h'
          · subst h'
            have := (hu e).mpr hzi
            exact absurd ((this.eq_or_eq_of_isLink hl).elim id id) huv
        rcases (mk_eq_mk_iff_of_isLink' hh').mp hz with h' | ⟨-, h''⟩
        · exact h'
        · exact absurd h'' (by have := hK4 a ha hau hav; tauto)
      have h1 := hend a' ha' hl'.inc_left
      have h2 := hend b' hb' hl'.inc_right
      rw [h1, h2] at hl'
      exact hl'
    · obtain ⟨z, hz⟩ := hinc e a ha hl.inc_left
      have hb' := hinc e b hb hl.inc_right
      rcases hb'.eq_or_eq_of_isLink hz with h' | h'
      · exact absurd (hK5 a ha b hb h'.symm) hab
      · rw [h']
        exact hz
  -- the edge map: `h ↦ h'`, and `φ` elsewhere
  let fe : β → β' := fun e ↦ if he : e ∈ E(K.contract {h}) then (φ.edgeEquiv ⟨e, he⟩).val else h'
  have hfe : ∀ e (he : e ∈ E(K.contract {h})), fe e = (φ.edgeEquiv ⟨e, he⟩).val :=
    fun e he ↦ by
      have he' : e ∈ E(K) \ {h} := he
      simp [fe, he']
  have hfeh : fe h = h' := by simp [fe]
  have hφne : ∀ e : E(K.contract {h}), (φ.edgeEquiv e).val ≠ h' := fun e h₀ ↦
    (φ.edgeEquiv e).prop.2 h₀
  have hfeE : ∀ e ∈ E(K), fe e ∈ E(K') := fun e he ↦ by
    by_cases heh : e = h
    · rw [heh, hfeh]; exact hh'.edge_mem
    · have he' : e ∈ E(K.contract {h}) := ⟨he, heh⟩
      rw [hfe e he']
      exact (φ.edgeEquiv ⟨e, he'⟩).prop.1
  let F : K.Hom K' :=
    { vertexMap := fun x ↦ ⟨fv x, hK2 x x.prop⟩
      edgeMap := fun e ↦ ⟨fe e, hfeE e e.prop⟩
      map_isLink := by
        rintro ⟨e, he⟩ ⟨x, hx⟩ ⟨y, hy⟩ hl
        change K.IsLink e x y at hl
        change K'.IsLink (fe e) (fv x) (fv y)
        by_cases heh : e = h
        · subst heh
          rw [hfeh]
          rcases hl.eq_and_eq_or_eq_and_eq hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hfu, hfv]; exact hh'
          · rw [hfu, hfv]; exact hh'.symm
        · have he' : e ∈ E(K.contract {h}) := ⟨he, heh⟩
          rw [hfe e he']
          exact hlink ⟨e, he'⟩ x y hl }
  have hvb : Function.Bijective F.vertexMap := by
    refine ⟨fun x y hxy ↦ Subtype.ext (hK5 x x.prop y y.prop (congrArg Subtype.val hxy)),
      fun ⟨y, hy⟩ ↦ ?_⟩
    by_cases hyu : y = u'
    · exact ⟨⟨u, hh.left_mem⟩, Subtype.ext (by change fv u = y; rw [hfu, hyu])⟩
    by_cases hyv : y = v'
    · exact ⟨⟨v, hh.right_mem⟩, Subtype.ext (by change fv v = y; rw [hfv, hyv])⟩
    obtain ⟨X, hX⟩ := φ.vertexEquiv.surjective (contractVertex {h'} ⟨y, hy⟩)
    obtain ⟨_, x, hx, rfl⟩ := X
    have hcx : c x = Quot.mk _ y := by
      rw [hc x hx]
      exact congrArg Subtype.val hX
    have hxu : x ≠ u := fun h₀ ↦ by
      rw [h₀, hcu] at hcx
      rcases (mk_eq_mk_iff_of_isLink hh').mp hcx.symm with h₁ | h₁
      · exact hyu h₁
      · exact hyv h₁
    have hxv : x ≠ v := fun h₀ ↦ by
      rw [h₀, hcv] at hcx
      rcases (mk_eq_mk_iff_of_isLink hh').mp hcx.symm with h₁ | h₁
      · exact hyu h₁
      · exact hyv h₁
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change fv x = y
    have := (hK1 x hx).trans hcx
    rcases (mk_eq_mk_iff_of_isLink' hh').mp this with h₁ | ⟨h₁, -⟩
    · exact h₁
    · exact absurd h₁ (by have := hK4 x hx hxu hxv; tauto)
  have heb : Function.Bijective F.edgeMap := by
    refine ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h₀ ↦ Subtype.ext ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have h₀ : fe e₁ = fe e₂ := congrArg Subtype.val h₀
      change e₁ = e₂
      by_cases h₁ : e₁ = h <;> by_cases h₂ : e₂ = h
      · rw [h₁, h₂]
      · rw [h₁, hfeh, hfe e₂ ⟨he₂, h₂⟩] at h₀
        exact absurd h₀.symm (hφne _)
      · rw [h₂, hfeh, hfe e₁ ⟨he₁, h₁⟩] at h₀
        exact absurd h₀ (hφne _)
      · rw [hfe e₁ ⟨he₁, h₁⟩, hfe e₂ ⟨he₂, h₂⟩] at h₀
        exact congrArg Subtype.val (φ.edgeEquiv.injective (Subtype.ext h₀))
    by_cases hyh : y = h'
    · exact ⟨⟨h, hh.edge_mem⟩, Subtype.ext (by change fe h = y; rw [hfeh, hyh])⟩
    obtain ⟨⟨e, he⟩, hX⟩ := φ.edgeEquiv.surjective ⟨y, hy, hyh⟩
    refine ⟨⟨e, he.1⟩, Subtype.ext ?_⟩
    change fe e = y
    rw [hfe e he, hX]
  refine ⟨Iso.ofHom F hvb heb, ?_, fun e he ↦ ?_⟩
  · rw [Iso.ofHom_edgeEquiv_apply]
    exact hfeh
  · rw [Iso.ofHom_edgeEquiv_apply]
    exact hfe e he

/-- Resolution uniqueness for `K` connected with at least four vertices: `φ` then sends `[u]` to
`[u']` by itself. Otherwise all edges at `[u]` would join it to `φ⁻¹ [u']`, and `K` would have the
three vertices `u`, `v` and the vertex over `φ⁻¹ [u']`. -/
theorem Iso.exists_iso_of_contract' (hK : K.Connected) (hV : 3 < V(K).encard) {h : β} {u v : α}
    (hh : K.IsLink h u v) (huv : u ≠ v) {h' : β'} {u' v' : α'} (hh' : K'.IsLink h' u' v')
    (huv' : u' ≠ v') (φ : (K.contract {h}).Iso (K'.contract {h'}))
    (hu : ∀ e : E(K.contract {h}), K.Inc e.val u ↔ K'.Inc (φ.edgeEquiv e).val u')
    (hv : ∀ e : E(K.contract {h}), K.Inc e.val v ↔ K'.Inc (φ.edgeEquiv e).val v') :
    ∃ ψ : K.Iso K', (ψ.edgeEquiv ⟨h, hh.edge_mem⟩).val = h' ∧
      ∀ e (he : e ∈ E(K.contract {h})),
        (ψ.edgeEquiv ⟨e, he.1⟩).val = (φ.edgeEquiv ⟨e, he⟩).val := by
  refine Iso.exists_iso_of_contract hh huv hh' huv' φ ?_ hu hv
  by_contra hne
  set W := contractVertex {h} ⟨u, hh.left_mem⟩
  have huv₀ : Quot.mk (K.ContractLink {h}) u = Quot.mk _ v := mk_eq_mk_of_isLink rfl hh
  -- the vertex `x₀` with `φ [x₀] = [u']`
  obtain ⟨X, hX⟩ := φ.vertexEquiv.surjective (contractVertex {h'} ⟨u', hh'.left_mem⟩)
  obtain ⟨_, x₀, hx₀, rfl⟩ := X
  have hφx₀ : (φ.vertexEquiv ⟨Quot.mk _ x₀, x₀, hx₀, rfl⟩).val = Quot.mk _ u' :=
    congrArg Subtype.val hX
  have hx₀uv : x₀ ≠ u ∧ x₀ ≠ v := by
    refine ⟨fun h₀ ↦ hne ?_, fun h₀ ↦ hne ?_⟩
    · subst h₀; exact hφx₀
    · subst h₀
      refine Eq.trans ?_ hφx₀
      congr 2
      exact Subtype.ext (by simp [W, huv₀])
  -- links of `K / h` through `φ`
  have hmap : ∀ (e : E(K.contract {h})) a b (ha : a ∈ V(K)) (hb : b ∈ V(K)), K.IsLink e.val a b →
      (K'.contract {h'}).IsLink (φ.edgeEquiv e).val
        (φ.vertexEquiv (contractVertex {h} ⟨a, ha⟩)).val
        (φ.vertexEquiv (contractVertex {h} ⟨b, hb⟩)).val := fun e a b ha hb hl ↦
    (φ.map_isLink_iff e _ _).mpr ⟨⟨a, b, hl, rfl, rfl⟩, e.prop.2⟩
  have hW : ∀ a (ha : a ∈ V(K)), (a = u ∨ a = v) →
      (φ.vertexEquiv (contractVertex {h} ⟨a, ha⟩)).val = (φ.vertexEquiv W).val := by
    rintro a ha (rfl | rfl)
    · rfl
    · congr 2
      exact Subtype.ext (by simp [W, huv₀])
  -- an edge of `K'` meeting `u'` or `v'` meets `[u']` in `K' / h'`
  have hend' : ∀ (e : E(K'.contract {h'})) x y, (K'.contract {h'}).IsLink e.val x y →
      (K'.Inc e.val u' ∨ K'.Inc e.val v') → x = Quot.mk _ u' ∨ y = Quot.mk _ u' := by
    rintro e x y ⟨⟨a, b, hab, rfl, rfl⟩, -⟩ hi
    have huv₀' : Quot.mk (K'.ContractLink {h'}) u' = Quot.mk _ v' := mk_eq_mk_of_isLink rfl hh'
    rcases hi with hi | hi <;> rcases hi.eq_or_eq_of_isLink hab with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact .inl huv₀'.symm
    · exact .inr huv₀'.symm
  have hcls : ∀ b (hb : b ∈ V(K)),
      (φ.vertexEquiv (contractVertex {h} ⟨b, hb⟩)).val = Quot.mk _ u' → b = x₀ := by
    intro b hb h₁
    have h₂ := congrArg Subtype.val (φ.vertexEquiv.injective (Subtype.ext (h₁.trans hφx₀.symm)))
    rcases (mk_eq_mk_iff_of_isLink' hh).mp h₂ with h₃ | ⟨-, h₃⟩
    · exact h₃
    · exact absurd h₃ (by tauto)
  -- `{u, v, x₀}` is closed under links
  have hcl : ∀ e a b, K.IsLink e a b → a ∈ ({u, v, x₀} : Set α) → b ∈ ({u, v, x₀} : Set α) := by
    intro e a b hl ha
    by_cases heh : e = h
    · subst heh
      rcases hl.eq_and_eq_or_eq_and_eq hh with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inr (.inl rfl)
      · exact .inl rfl
    set E₀ : E(K.contract {h}) := ⟨e, hl.edge_mem, heh⟩
    have hl₀ := hmap E₀ a b hl.left_mem hl.right_mem hl
    rcases ha with rfl | rfl | rfl
    · -- `a = u`: the other end is over `[u']`, so it is `x₀`
      rw [hW _ _ (.inl rfl)] at hl₀
      have hi := (hu E₀).mp hl.inc_left
      rcases hend' (φ.edgeEquiv E₀) _ _ hl₀ (.inl hi) with h₁ | h₁
      · exact absurd h₁ hne
      · exact .inr (.inr (hcls b hl.right_mem h₁))
    · rw [hW _ _ (.inr rfl)] at hl₀
      have hi := (hv E₀).mp hl.inc_left
      rcases hend' (φ.edgeEquiv E₀) _ _ hl₀ (.inr hi) with h₁ | h₁
      · exact absurd h₁ hne
      · exact .inr (.inr (hcls b hl.right_mem h₁))
    · have h₀ : (φ.vertexEquiv (contractVertex {h} ⟨a, hl.left_mem⟩)).val = Quot.mk _ u' :=
        hφx₀
      rw [h₀] at hl₀
      obtain ⟨⟨a', b', hab', ha', -⟩, -⟩ := hl₀
      have hi : K'.Inc (φ.edgeEquiv E₀).val u' ∨ K'.Inc (φ.edgeEquiv E₀).val v' := by
        rcases (mk_eq_mk_iff_of_isLink hh').mp ha' with rfl | rfl
        · exact .inl hab'.inc_left
        · exact .inr hab'.inc_left
      rcases hi with hi | hi
      · rcases ((hu E₀).mpr hi).eq_or_eq_of_isLink hl with h₁ | h₁
        · exact absurd h₁.symm hx₀uv.1
        · exact .inl h₁.symm
      · rcases ((hv E₀).mpr hi).eq_or_eq_of_isLink hl with h₁ | h₁
        · exact absurd h₁.symm hx₀uv.2
        · exact .inr (.inl h₁.symm)
  -- so `V(K) ⊆ {u, v, x₀}`, against `3 < |V(K)|`
  have hS : ∀ a b, K.Walk a b → b ∈ ({u, v, x₀} : Set α) → a ∈ ({u, v, x₀} : Set α) := by
    intro a b q
    induction q with
    | nil => exact id
    | cons e he q ih => exact fun hb ↦ hcl e _ _ he.symm (ih hb)
  have hsub : V(K) ⊆ {u, v, x₀} := fun z hz ↦ by
    obtain ⟨-, ⟨q⟩⟩ := reachable_def.mp (hK.reachable hz hh.left_mem)
    exact hS z u q (.inl rfl)
  have h3 : ({u, v, x₀} : Set α).encard ≤ 3 := by
    refine (Set.encard_insert_le _ _).trans ?_
    have := Set.encard_insert_le ({x₀} : Set α) v
    rw [Set.encard_singleton] at this
    have h2 : (1 : ℕ∞) + 1 + 1 = 3 := rfl
    calc _ ≤ 1 + 1 + 1 := add_le_add_left this 1
      _ = 3 := h2
  exact absurd hV (not_lt.mpr ((Set.encard_le_encard hsub).trans h3))

/-- The multiplicity of an edge `e ≠ h` at the merged vertex `[u] = [v]` of `K / h` is the sum of
its multiplicities at `u` and at `v`: a loop at `u`, a loop at `v` and an edge parallel to `h` all
become loops at `[u]`. -/
theorem incMult_contract_singleton {h e : β} {u v : α} (hh : K.IsLink h u v) (huv : u ≠ v)
    (he : e ≠ h) :
    (K.contract {h}).incMult e (contractVertex {h} ⟨u, hh.left_mem⟩).val =
      K.incMult e u + K.incMult e v := by
  classical
  rw [contractVertex_val]
  by_cases heK : e ∈ E(K)
  · obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet heK
    have hab' : (K.contract {h}).IsLink e (Quot.mk _ a) (Quot.mk _ b) :=
      ⟨⟨a, b, hab, rfl, rfl⟩, he⟩
    rw [hab'.incMult_eq_count, hab.incMult_eq_count, hab.incMult_eq_count]
    have key : ∀ z : α, (if Quot.mk (K.ContractLink {h}) u = Quot.mk _ z then 1 else 0) =
        (if u = z then 1 else 0) + (if v = z then 1 else 0) := by
      intro z
      by_cases hz1 : u = z
      · subst hz1
        simp [huv.symm]
      by_cases hz2 : v = z
      · subst hz2
        simp [hz1, mk_eq_mk_of_isLink (Set.mem_singleton h) hh]
      have : Quot.mk (K.ContractLink {h}) u ≠ Quot.mk _ z := fun h' ↦ by
        rcases (mk_eq_mk_iff_of_isLink hh).mp h'.symm with h'' | h''
        · exact hz1 h''.symm
        · exact hz2 h''.symm
      simp [hz1, hz2, this]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, key a,
      key b]
    omega
  · have h1 : ¬ K.Inc e u := fun h' ↦ heK h'.edge_mem
    have h2 : ¬ K.Inc e v := fun h' ↦ heK h'.edge_mem
    have h3 : ¬ (K.contract {h}).Inc e (Quot.mk _ u) := fun h' ↦ heK h'.edge_mem.1
    rw [K.incMult_eq_zero h1, K.incMult_eq_zero h2, (K.contract {h}).incMult_eq_zero h3]

/-- A split of `K` at the non-loop `h = uv`, read through `ψ : K / h ≅ H₀`. Let `D` be a finite set
of darts with `ch x` the edge of `H₀` carrying `x`, so that each edge `c` carries as many darts as
its multiplicity at `ψ [u]`. Then the darts split between `u` and `v` as the edges of `K` do: a set
`S` of darts, `degree u - 1` of them, holds `K.incMult e u` darts of the edge `ψ e`, and its
complement holds `K.incMult e v` of them (`incMult_contract_singleton`). -/
theorem exists_split_of_contract [Finite E(K)] {α₀ β₀ : Type*} {H₀ : Graph α₀ β₀} {D : Type*}
    [Fintype D] [DecidableEq D] [DecidableEq β₀] {h : β} {u v : α} (hh : K.IsLink h u v)
    (huv : u ≠ v)
    (ψ : (K.contract {h}).Iso H₀) (ch : D → β₀)
    (hch : ∀ e : E(K.contract {h}),
      (Finset.univ.filter fun x ↦ ch x = (ψ.edgeEquiv e).val).card =
      H₀.incMult (ψ.edgeEquiv e).val (ψ.vertexEquiv (contractVertex {h} ⟨u, hh.left_mem⟩)).val) :
    ∃ S : Finset D, S.card + 1 = K.degree u ∧
      ∀ e (he : e ∈ E(K.contract {h})),
        K.incMult e u = (S.filter fun x ↦ ch x = (ψ.edgeEquiv ⟨e, he⟩).val).card ∧
        K.incMult e v = (Sᶜ.filter fun x ↦ ch x = (ψ.edgeEquiv ⟨e, he⟩).val).card := by
  classical
  have := Fintype.ofFinite E(K)
  have := Fintype.ofFinite E(K.contract {h})
  set F : E(K.contract {h}) → Finset D := fun e ↦
    Finset.univ.filter fun x ↦ ch x = (ψ.edgeEquiv e).val
  -- each fibre has `K.incMult e u + K.incMult e v` darts
  have hF : ∀ e : E(K.contract {h}), (F e).card = K.incMult e.val u + K.incMult e.val v := by
    intro e
    rw [hch e, ← incMult_contract_singleton hh huv (fun h' ↦ e.prop.2 h')]
    simp only [incMult, ψ.map_isLoopAt_iff, ψ.map_inc_iff]
  choose Sf hSf hSc using fun e : E(K.contract {h}) ↦
    Finset.exists_subset_card_eq (s := F e) (n := K.incMult e.val u) (by rw [hF e]; omega)
  have hdisj : ∀ e e' : E(K.contract {h}), ∀ x ∈ F e, x ∈ F e' → e = e' := by
    intro e e' x hx hx'
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    exact ψ.edgeEquiv.injective (Subtype.ext (hx.symm.trans hx'))
  refine ⟨Finset.univ.biUnion Sf, ?_, fun e he ↦ ?_⟩
  · -- the number of darts at `u`
    rw [Finset.card_biUnion fun e _ e' _ hne ↦ Finset.disjoint_left.mpr fun x hx hx' ↦
      hne (hdisj e e' x (hSf e hx) (hSf e' hx'))]
    simp only [hSc]
    have hEF := Set.toFinite E(K)
    have hE : (Set.toFinite E(K.contract {h})).toFinset = hEF.toFinset.erase h := by
      ext f
      simp [and_comm]
    rw [degree_eq_sum_toFinset_incMult, ← Finset.add_sum_erase _ _ (hEF.mem_toFinset.mpr
      hh.edge_mem), ← hE, Finset.sum_subtype _ (p := (· ∈ E(K.contract {h})))
      fun _ ↦ Set.Finite.mem_toFinset _, K.incMult_of_not_isLoopAt hh.inc_left
      fun hl ↦ huv ((hl.eq_and_eq_or_eq_and_eq hh).elim (fun h' ↦ h'.2) (fun h' ↦ h'.1)),
      add_comm]
  · set E₀ : E(K.contract {h}) := ⟨e, he⟩
    have hfilt : (Finset.univ.biUnion Sf).filter (fun x ↦ ch x = (ψ.edgeEquiv E₀).val) = Sf E₀ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨e', hx⟩, hxe⟩ ↦ ?_, fun hx ↦ ⟨⟨E₀, hx⟩, ?_⟩⟩
      · have hxF : x ∈ F E₀ := by simp [F, hxe]
        rwa [hdisj e' E₀ x (hSf e' hx) hxF] at hx
      · have := hSf E₀ hx
        simpa [F] using this
    have hfiltc : (Finset.univ.biUnion Sf)ᶜ.filter (fun x ↦ ch x = (ψ.edgeEquiv E₀).val) =
        F E₀ \ Sf E₀ := by
      ext x
      have hmem : x ∈ Finset.univ.biUnion Sf ∧ ch x = (ψ.edgeEquiv E₀).val ↔ x ∈ Sf E₀ := by
        rw [← hfilt, Finset.mem_filter]
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, F, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hx, hxe⟩
        exact ⟨hxe, fun hS ↦ hx (hmem.mpr hS).1⟩
      · rintro ⟨hxe, hS⟩
        exact ⟨fun hx ↦ hS (hmem.mp ⟨hx, hxe⟩), hxe⟩
    refine ⟨by rw [hfilt, hSc], ?_⟩
    rw [hfiltc, Finset.card_sdiff_of_subset (hSf E₀), hF E₀, hSc]
    change K.incMult E₀.val v = K.incMult E₀.val u + K.incMult E₀.val v - K.incMult E₀.val u
    omega

end Graph
