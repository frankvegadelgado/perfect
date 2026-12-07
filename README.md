# Salvador on almost-bipartite graphs

Lean 4 formalization for *Salvador on almost-bipartite graphs* (`doc/paper.tex`). `formalization.yaml` is the machine-readable inventory; `doc/formalization.md` explains it.

## Main result

Let `X` be a set of vertices of a graph `G` and `D` a minimum cover of `G − X` (computable by Kőnig's theorem when `G − X` is bipartite). Then `D ∪ X` is a vertex cover of `G` with `|D ∪ X| ≤ τ(G) + |X|` (`AlmostBip.additive_bound`), with ratio at most `1 + |X|/|D|` (`ratio_bound_cert`), and at most `2 − ε` when `|X| ≤ (1 − ε) τ(G)` (`two_minus_eps`). `AlmostBip.Layers` reproduces the layered scheme of the Salvador strategy `c9`: if the first layer contains every edge of `G − X` and every layer is solved exactly, the cover has at most `τ(G) + (t − 1)|X|` vertices for `t` layers (`c9_almost_bip`), and it is a minimum cover when `G` is a single layer (`c9_exact_single_layer`). `AlmostBip.CoreOptimal` adds `c9_defect` (the bound with `X ∪ W` when `W` covers the edges of `G − X` missing from layer 0) and the core-optimal cover of the `c12` step applied to the cover of `c9` (`c9_core_optimal`: a cover no larger than the cover of `c9`, optimal among the covers that agree with it on the core, with no removable vertex outside the core; measured by `car/car_c9_core_optimal.py`). `CitedResults` states the two hypotheses explicitly: the exact solve of a bipartite layer (cited: Kőnig, Hopcroft–Karp) and the position of `G − X` in layer 0 (measured by `car/car_c9_agreement.py`: 99 of 250 instances, not proved). The paper also reports the covers returned by Salvador 0.1.6 on 250 graphs with a known odd cycle transversal.

For Salvador 0.1.8, this is the optional `c0` path: given a validated odd-cycle transversal `X`, it builds the certificate `D ∪ X` by the linear-time bipartite routine of `c9` on the remainder (a minimum cover of the remainder when the last Hopcroft–Karp phase finds no augmenting path). `c0_two_minus_eps` proves the same `2 − ε` bound for that minimum cover, and `two_minus_eps_of_ensemble_choice` transfers it to a final selector retaining a locally non-increasing improvement. This candidate may be combined with `c9` and any other heuristic candidates; it is the certificate, not the layer-0 hypothesis, that supplies the guarantee. The `c0` path runs in linear time, `O(phases · (n + m))` with at most 8 Hopcroft–Karp phases.

## References

* F. Vega, *An Approximate Solution to the Minimum Vertex Cover Problem: The Salvador Algorithm*, Hexagon preprint `hexagon:2610.00337v2` (the Salvador algorithm); Python package `salvador`, <https://github.com/frankvegadelgado/salvador>.
* N. Bansal and S. Khot, *Inapproximability of hypergraph vertex cover and applications to scheduling problems*, ICALP 2010 (under the Unique Games Conjecture, `2 − ε` hardness holds even for almost-bipartite graphs).
* S. Khot and O. Regev, *Vertex cover might be hard to approximate to within 2 − ε*, J. Comput. System Sci. 74 (2008).

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex` | The manuscript. |
| `doc/biblio.bib` | References. |
| `doc/formalization.md` | What Lean proves, what is cited, what is not formalized. |
| `formalization.yaml` | Module inventory. |
| `AlmostBip/` | Lean 4 modules `Basic`, `Modulator`, `Layers`, `CoreOptimal`, `Certified`, `Structure`, `CitedResults`. |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | The statements compared by `lake comparator`. |
| `scripts/` | `check-lean-sources.py`, `verify-comparator.sh`. |

## Build

`lake build` (Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`).
