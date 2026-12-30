/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.MembersSelf
public import DV19.Constructions.W2Self

/-!
# Lemma 83: the balancing condition

DV19, Lemma 83 and its proof by the cases of §6.7 (`val w₀ ∈ {2, 3, 4}`, Constructions/W2, W3,
W4). The statement lives here, not in Constructions/Balancing, because its proof needs the case
files, which import Balancing.

* `DV19.GluingDatum.balancing_self`: what Lemma 78 (`exists_sign_det_ne`) uses. The listed
  members contain `M` itself, in place of the paper's "every member of `P*(M₀)` is isomorphic to
  some `M^(q)`". By C (`picture_mem`) `M` fills its own slot, E (`members_exist`) fills the
  others and B (`balance`) gives the sum, so no U row (`members_unique`) is needed.
* Lemma 83 as in the paper, `DV19.GluingDatum.balancing`, adds the U rows; it is in
  Constructions/MembersComplete.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

section Self

variable {α β : Type} {T : Graph α β} {d : ℕ} [T.Loopless] [Fintype E(T)] {t : E(T)}
  [(T.contract {t.val}).Loopless] {g : ℤ} {m : ℕ} {M : GluingDatum T d}
  {M₀ : GluingDatum (T.contract {t.val}) d}

/-- DV19, Lemma 83, in the form Lemma 78 uses. Let `M ∈ C*(M₀)`, `M₀` its limit at `t`, with
`H(M₀) ≅ H(M)`, and `L` a labelling of `M` (base tree in `Type`). There are finitely many members
`M^(q)` of `P*(M₀)`, with labellings compatible with `L` at `t`, one of them isomorphic to `M`, and
positive integers `K_q` with `∑_q K_q det A^(q) = 0`. -/
theorem balancing_self (L : M.Labelling m m) (hM : M.IsFD g) (h : M₀.IsLimit M)
    (hg : M₀.graph.genus = M.graph.genus) (hH : Nat.card E(combinatorialType M₀.graph) = m) :
    ∃ (r : ℕ) (N : Fin r → CompatibleMember L M₀) (K : Fin r → ℕ),
      (∀ q, 0 < K q) ∧ (∀ q, (N q).datum.InPStar g M₀) ∧ (∃ q, Nonempty ((N q).datum.Iso M)) ∧
      ∑ q, (K q : ℝ) * (N q).labelling.matrix.det = 0 := by
  -- by the valency of `w₀` (§6.3: `val w₀ ∈ {2, 3, 4}`), Cases {w2}, {w3}, {w4}
  obtain ⟨u, v, huv⟩ : ∃ u v : V(T), T.IsLink t.val u.val v.val := by
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet t.prop
    exact ⟨⟨a, hab.left_mem⟩, ⟨b, hab.right_mem⟩, hab⟩
  have hHm : Nat.card E(combinatorialType M.graph) = m := by
    simpa using Nat.card_congr L.source
  have hdeg := IsLimit.degree_mem h huv hM hg (hH.trans hHm.symm)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdeg
  rcases hdeg with h2 | h3 | h4
  · exact W2.exists_members_self h huv hM hg hH h2 L
  · exact W3.exists_members_self h huv hM hg hH h3 L
  · exact W4.exists_members_self L hM h huv hg hH h4

end Self

end GluingDatum

end DV19
