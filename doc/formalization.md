# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch.

## Main result

`G` is a finite simple graph on a vertex type with decidable equality, `X` a finset of vertices. A set `S` covers `G - X` (`CoversOutside G X S`) when every edge with both ends outside `X` has an end in `S`; `IsMinCoverOutside G X D` says that `D` covers `G - X` and has at most as many vertices as every such set. `BipartiteOutside G X` says that `G - X` has a proper 2-colouring.

* Lemma `lem:union`: `AlmostBip.cover_union`. If `D` covers `G - X`, then `D ∪ X` is a vertex cover of `G`.
* Lemma `lem:restriction`: `AlmostBip.restrict_cover`. If `C` is a vertex cover of `G`, then `C \ X` covers `G - X`.
* Lemma `lem:lower`: `AlmostBip.lower_bound_outside`. A minimum cover `D` of `G - X` satisfies `|D| ≤ |C|` for every vertex cover `C` of `G`.
* Theorem `thm:additive`: `AlmostBip.additive_bound`. `|D ∪ X| ≤ |C| + |X|`.
* Theorem `thm:ratio`: `AlmostBip.ratio_bound_cert` (`|D ∪ X| ≤ (1 + |X|/|D|)|C|` for `|D| > 0`) and `AlmostBip.two_minus_eps` (`|X| ≤ (1 − ε)|C|` gives `|D ∪ X| ≤ (2 − ε)|C|`).

`Challenge.lean` contains all definitions and proofs of the two modules and the statements `cover_union`, `additive_bound`, `ratio_bound_cert` and `two_minus_eps` in `AlmostBip.Public`; `Solution.lean` proves them from the project modules. The hypothesis `BipartiteOutside G X` is not used by the size bounds.

## Toolchain

The development builds with Lean `v4.35.0-rc2` and the Mathlib tag `v4.35.0-rc2`, as the Palomar comparator requires.

## Cited, not proved

* Kőnig's theorem and the polynomial-time computation of a minimum cover of a bipartite graph.
* The Salvador algorithm and its guarantees (Vega, Hexagon `hexagon:2610.00337v2`).
* The Unique Games hardness of vertex cover within `2 − ε` (Khot and Regev), which holds even for almost-bipartite graphs (Bansal and Khot).

## Not formalized

The running times, the Salvador algorithm, and the computed data of the paper (`car/car_almost_bipartite.py` in the Salvador repository).
