# Salvador on almost-bipartite graphs

Lean 4 formalization for *Salvador on almost-bipartite graphs* (`doc/paper.tex`). `formalization.yaml` is the machine-readable inventory; `doc/formalization.md` explains it.

## Main result

Let `X` be a set of vertices of a graph `G` and `D` a minimum cover of `G − X` (computable by Kőnig's theorem when `G − X` is bipartite). Then `D ∪ X` is a vertex cover of `G` with `|D ∪ X| ≤ τ(G) + |X|` (`AlmostBip.additive_bound`), with ratio at most `1 + |X|/|D|` (`ratio_bound_cert`), and at most `2 − ε` when `|X| ≤ (1 − ε) τ(G)` (`two_minus_eps`). The paper also reports the covers returned by Salvador 0.1.6 on 250 graphs with a known odd cycle transversal.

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
| `AlmostBip/` | Lean 4 modules `Basic`, `Modulator`. |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | The statements compared by `lake comparator`. |
| `scripts/` | `check-lean-sources.py`, `verify-comparator.sh`. |

## Build

`lake build` (Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`).
