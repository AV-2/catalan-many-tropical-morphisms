# Catalan-many tropical morphisms to trees

A Lean 4 formalization of the count in A. Vargas, *Catalan-many tropical morphisms to trees; Part II:
A space and a count* ([arXiv:2609.09109](https://arxiv.org/abs/2609.09109)), with what it uses of
Part I by J. Draisma and A. Vargas ([arXiv:1909.12924](https://arxiv.org/abs/1909.12924)).

**N. Pflueger formalized the count first.** His
[brill-noether-graphs](https://github.com/npflueger/brill-noether-graphs) has it since 20 October 2026
(`openMultCount_eq_catalan` in `DraismaVargasCount/IntegerCount/EvenGenusCount.lean`), for morphisms
whose source is identified with the given graph: connected cubic graphs, positive rational edge
lengths, every even genus at least 6. The count over the fibre of the projection, as in Theorem 1 of
the paper, is not in it. For the present formalization we consulted an earlier version of his
repository (8 October 2026, commit `bfa274b`), which had only the count modulo 2; we became aware of
the full count shortly before submitting.

## What is proved

For a finite connected trivalent graph `H` of genus `2n`, `n ≥ 1`, with positive real edge lengths
`y` that are pairwise distinct and avoid finitely many hyperplanes, the tropical morphisms of degree
`n + 1` to trees over `(H, y)` that lie in the top-dimensional cells, counted with multiplicity, number
the Catalan number `C_n`. For lengths that are also very general, these are all of them.

| Lean name (namespace `DV19`) | Which morphisms |
| :-- | :-- |
| `sum_fibre_absMult_eq_catalan_of_one_le` | those in the top-dimensional cells (`DV19/PartII/GenusTwoCount.lean`) |
| `sum_fullFibre_absMult_eq_catalan_of_one_le` | all of them, for lengths that are also very general; such lengths form an open dense set |
| `markedCount_eq_catalan_of_one_le` | the marked form, without the condition that the lengths differ |
| `exists_isFD_mem_closedCone` | at every length vector with the genus kept, there is at least one (surjectivity) |
| `Realization.treeGonality_le_genus` | every metric graph of genus `g` has tree gonality at most `⌈g/2⌉ + 1` |

| Lean name | Also proved |
| :-- | :-- |
| `spaceFibre_nonempty`, `finite_spaceFibre` | over every connected metric graph of genus `2n` the fibre is not empty, and it is finite |
| `FDRep.reflTransGen_adj` | the full-dimensional cones are connected through codimension 1 |
| `GluingDatum.IsFD.abs_signedMult_eq_relIndex` | the multiplicity is a lattice index |
| `sum_fibreAbsMult_eq_of_path_of_wall`, `sum_fibreAbsMult_eq_of_path_of_contract` | wall crossing along a path |
| `sum_chamber_eq_catalan` | the volume identity of Section 6 |

[`PAPER.md`](PAPER.md) goes through the paper statement by statement: what is formalized, under which
name, whether the argument is the one of the paper, and what is not formalized. Among the latter are
the space of morphisms and the moduli space of metric graphs as topological spaces, the statements
about paths in them beyond the cones of trivalent graphs, and the programs of Section 6.

## Status

* Lean's kernel checks all proofs. There is no `sorry`, and the only axioms are `propext`,
  `Classical.choice` and `Quot.sound`.
* **The author will review the statements**; [`PAPER.md`](PAPER.md) shows which ones have been
  reviewed. So far: 0 of 90. The Lean code was written by **Claude** (Anthropic)
  models: Claude Opus 5.5 for nearly all of it, with Claude Opus 5.6 and Claude Sonnet 5.5 and 5.6, working
  from the two papers and the author's instructions. Statements were compared with the papers by AI
  agents. Lean checks the proofs; it does not check that a statement says what is meant.
* Comments cite Part I as `DV19` and Part II as `Var26`; `L` with a number is a line of the paper's
  source (version 1). The comments of this copy were shortened by a program; the code is that of the
  project it was taken from, apart from `DV19/Deformation/FDNonempty.lean` and
  `DV19/PartII/MultInt.lean`, written for this repository.

## Building

```sh
lake exe cache get      # the build cache of Mathlib; never build Mathlib from source
lake build
```

The toolchain is in `lean-toolchain` (Lean v4.37.0-rc1), the exact versions of Mathlib and of
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) in `lake-manifest.json`. The library has
276 files and 135,921 lines. To see the axioms:

```lean
import DV19
#print axioms DV19.sum_fullFibre_absMult_eq_catalan_of_one_le
#print axioms DV19.Realization.treeGonality_le_genus
```

## Layout

| Path | What is in it |
| :-- | :-- |
| `DV19/PartII/`, `DV19/PartIII/` | Part II, and results on the multiplicity that it uses |
| `DV19/Constructions/`, `DV19/Morphism/`, `DV19/Gluing/`, `DV19/Deformation/`, `DV19/Background/` | What is used of Part I |
| `DV19/Main.lean` | Surjectivity and the gonality bound |
| `DV19/CoolsDraisma/` | A few constructions after F. Cools and J. Draisma |
| `DV19/ForMathlib/` | General lemmas |

## Credits

* The proof that trivalent graphs of equal genus are connected by Whitehead moves
  (`DV19/ForMathlib/Graph/WhiteheadConnect.lean`) follows the route of **N. Pflueger**'s proof in
  [brill-noether-graphs](https://github.com/npflueger/brill-noether-graphs). The code is written
  separately, on Mathlib's graphs.
* The project depends on **Mathlib** and **Tau Ceti**.

## Licence

Copyright 2026 Alejandro Vargas. Licensed under Apache 2.0; see `LICENSE`.
