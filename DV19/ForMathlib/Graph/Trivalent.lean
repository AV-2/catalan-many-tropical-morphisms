/-
Copyright (c) 2026 Alejandro Vargas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Anthropic)
-/
module

public import DV19.ForMathlib.Graph.IncMult
public import DV19.ForMathlib.Graph.Genus

/-!
# Vertex count of a trivalent graph

A finite graph with all valencies 3 has `2|E| = 3|V|` (the handshake lemma), so its genus
`|E| - |V| + 1` is `|V| / 2 + 1`: genus at least 3 gives at least four vertices
(`Graph.three_lt_encard_vertexSet`). Compare `Graph.two_le_genus_of_forall_degree_eq_three`
(ForMathlib/Graph/WhiteheadConnect), the other direction of the same count.
-/

@[expose] public section

namespace Graph

variable {α β : Type*} {H : Graph α β}

/-- A finite trivalent graph of genus at least 3 has at least four vertices (`|V| = 2g - 2`). -/
theorem three_lt_encard_vertexSet [Finite V(H)] [Finite E(H)]
    (h3 : ∀ x ∈ V(H), H.degree x = 3) (hg : 3 ≤ H.genus) : 3 < V(H).encard := by
  have hs := H.sum_toFinset_degree
  rw [Finset.sum_congr rfl fun x hx ↦ h3 x ((Set.toFinite _).mem_toFinset.mp hx),
    Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ (Set.toFinite V(H))] at hs
  rw [genus_def] at hg
  rw [← (Set.toFinite V(H)).cast_ncard_eq]
  have : 4 ≤ V(H).ncard := by omega
  exact_mod_cast (show 3 < V(H).ncard by omega)

end Graph
