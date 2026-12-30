/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.Constructions.LocalPicture

/-!
# Counting at the vertices of a picture

Two counts that the Type of a member is read from
(`DV19.GluingDatum.CompatibleMember.hasSplitVia_of_hasPictureVia`): the number of path edges at a
vertex of a `DV19.GluingDatum.LocalPicture`, and the number of the four non-dangling edges of
`G₀` at the 4-valent vertex attached to it, when the attachment is given through a numbering
`e : Fin 4 ≃ M₀.graph.ndEdges A.val`. Both reduce to finite counts that `decide` evaluates on the
concrete pictures of Var26 §5.
-/

@[expose] public section

open Graph

namespace DV19

namespace GluingDatum

namespace LocalPicture

variable {α β : Type*} {T : Graph α β} {d : ℕ} {t : E(T)} {m : ℕ}
  {M₀ : GluingDatum (T.contract {t.val}) d} {A₀ : V(M₀.graph)}

/-- The number of path edges at the vertex `B_k` of a picture: those `e_i` with `i = k` or
`i + 1 = k`. -/
theorem card_edgesAt (P : LocalPicture M₀ A₀ m) (k : Fin (P.length + 1)) :
    Multiset.card (P.edgesAt k) =
      (Finset.univ.filter fun i : Fin P.length ↦ i.castSucc = k ∨ i.succ = k).card := by
  simp only [edgesAt, Multiset.card_map]
  rfl

/-- The number of edges of `G₀` at `A₀` attached to `B_i`, when the attachment is `g ∘ e.symm`
for a numbering `e` of those edges by `Fin 4`: the number of `j` with `g j = i`. -/
theorem natCard_attach_eq (e : Fin 4 ≃ M₀.graph.ndEdges A₀.val) {n : ℕ} (g : Fin 4 → Fin n)
    (i : Fin n) : Nat.card {x // g (e.symm x) = i} = (Finset.univ.filter fun j ↦ g j = i).card := by
  rw [Nat.card_congr (e.symm.subtypeEquiv (p := fun x ↦ g (e.symm x) = i) (q := fun j ↦ g j = i)
    fun _ ↦ Iff.rfl), Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- On a picture with one edge, each vertex has one path edge. -/
example (P : LocalPicture M₀ A₀ m) (h : P.length = 1) (k : Fin (P.length + 1)) :
    Multiset.card (P.edgesAt k) = 1 := by
  rw [P.edgesAt_of_length_eq_one h k]
  rfl

/-- With the attachment `e₀, e₁ ↦ B₀` and `e₂, e₃ ↦ B₁`, two edges are attached to `B₀`. -/
example (e : Fin 4 ≃ M₀.graph.ndEdges A₀.val) :
    Nat.card {x // (![0, 0, 1, 1] : Fin 4 → Fin 2) (e.symm x) = 0} = 2 := by
  rw [natCard_attach_eq]
  decide

end LocalPicture

end GluingDatum

end DV19
