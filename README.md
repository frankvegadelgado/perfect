# An edge gadget relating minimum vertex cover and minimum independent dominating set

Lean 4 formalization for *An edge gadget relating minimum vertex cover and minimum independent dominating set* (`doc/paper.tex`). `formalization.yaml` is the machine-readable inventory; this file explains it.

## Main result

For a graph `H` with `m` edges, replace every edge `uv` by the gadget with six new vertices `a, b, c, d, x, y` and the eight edges `ua, ab, bc, cd, dv, bx, xy, yc`; the result is the graph `h(H)` (Hexagon preprint `hexagon:2611.00043v2`, Section 7, the reduction of Chlebík and Chlebíková with an explicit gadget). In Lean:

- `PerfectMIS.vc_decode`: every independent dominating set `D` of `h(H)` decodes to a vertex cover `C_D` of `H` with `|C_D| + 2m ≤ |D|`.
- `PerfectMIS.vc_exists_ids`: for a graph without isolated vertices, every vertex cover `C` gives an independent dominating set of `h(H)` with `|C| + 2m` vertices.
- `PerfectMIS.vc_ids_identity`: for a graph without isolated vertices, `i(h(H)) = τ(H) + 2m`.
- `PerfectMIS.vc_decode_ratio`: if `|D| ≤ i(h(H)) + (1 − θ) τ(H)`, then `C_D` is a vertex cover with `|C_D| ≤ (2 − θ) τ(H)`.
- `PerfectMIS.vc_decode_two_sub_epsilon`: the same transfer, with the slack written as `ε`, giving the explicit `2 − ε` vertex-cover conclusion.
- `PerfectMIS.vc_lift_ratio`: the converse transfer: a `(2 − ε)` vertex cover lifts to an IDS meeting the corresponding additive gadget bound.

The paper states the consequences for the Unique Games Conjecture: by Khot and Regev the conjecture gives NP-hardness of vertex cover within `2 − ε₀`, so an algorithm returning independent dominating sets of `h(H)` with `|D| ≤ i(h(H)) + (1 − ε₀) τ(H)` gives `P = NP` (the proof of the conjecture reported by the OpenAI Math Team has not been peer reviewed), and Austrin–Khot–Safra gives the bounded-degree version.

The Lean development also formalizes the structural explanation of the gadget. For an independent dominating set `D`, let `X` be its selected original vertices and let `q` be the number of host edges with neither end in `X`. `PerfectMIS.gadget_overhead` proves that the internal gadgets use at least `2m + q` vertices, and `PerfectMIS.ids_overhead` proves `|X| + 2m + q ≤ |D|`. Thus the two-vertex local normal form is available precisely on host edges covered by `X`; each uncovered edge has a certified one-vertex penalty. `pk_indep`, `pk_dom`, and `pk_card` prove that every vertex cover lifts to this normal form.

There is a certified constructive strategy, `dset`: given any vertex cover `C`, it lifts `C` to an independent dominating set with exactly `|C| + 2m` vertices and no local-overhead penalties (`dset_no_penalty`). `decode_dset` proves that decoding this output returns exactly `C`. Combined with a maximal-matching vertex cover, this is the usual linear-time factor-2 baseline for the gadget family. The remaining strict goal is now exact: `vc_lift_ratio` and `vc_decode_two_sub_epsilon` transfer a `2 − ε` guarantee in both directions. Thus it requires a polynomial-time `2 − ε` Vertex Cover algorithm; under the hardness premise stated above, that would imply `P = NP`.

## Exact procedure for bipartite hosts

When the host graph `H` is bipartite, compute a maximum matching, recover a minimum vertex cover by the standard alternating-reachability construction, and return `dset (src H) (tgt H) C`. The new theorem `vc_lift_optimal` proves that this is an optimal independent dominating set of `h(H)`. This is an exact polynomial-time algorithm for this special family of gadget graphs. It does not say that independent domination is easy on arbitrary bipartite graphs: the guarantee uses the fact that the input is presented as `h(H)` and that its host cover is available through bipartite matching.

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex` | The manuscript. |
| `doc/biblio.bib` | References. |
| `doc/formalization.md` | What Lean proves, what is cited, what is not formalized. |
| `formalization.yaml` | Module inventory with status of each module. |
| `PerfectMIS/` | Lean 4 modules (table below). |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | The statements compared by `lake comparator`. |
| `scripts/` | `check-lean-sources.py`, `verify-comparator.sh`. |

## Lean modules

| Module | Status | What it contains |
| --- | --- | --- |
| `Basic` | formalized | `IsIndep`, `IsDominating`, `IsIDS` (independent dominating set), `IsVertexCover` for a simple graph, and `IsCover` for an edge system. |
| `Gadget` | formalized | The six gadget vertices `Gad`, the graph `h(H)` (`hGraph`) on `V ⊕ (E × Gad)` for an edge system, and its adjacency lemmas. |
| `Reduction` | formalized | The gadget counting lemma (`gadget_bound`), the decoding (`decode`, `decode_cover`, `decode_card`), the independent dominating set built from a cover (`dset`, `exists_ids_of_cover`), the identity (`ids_card_eq`) and the ratio transfer (`decode_ratio`). |
| `Bridge` | formalized | The edge system of a simple graph `H` (`src`, `tgt`, `hOf`), vertex covers of the edge system are the vertex covers of `H` (`isCover_iff`), and the theorems `vc_exists_ids`, `vc_decode`, `vc_ids_identity`, `vc_decode_ratio`. |

The statements compared by `lake comparator` (`comparator.json`) are `vc_exists_ids`, `vc_decode`, `vc_ids_identity` and `vc_decode_ratio`.

## Cited, not proved

- The hardness of vertex cover within `2 − ε₀` under the Unique Games Conjecture (Khot–Regev) and the bounded-degree hardness `2 − (2 + o_d(1)) log log d / log d` (Austrin–Khot–Safra).
- The Unique Games Conjecture itself; the proof reported by the OpenAI Math Team is cited and has not been peer reviewed or checked here.

## Not formalized in Lean

- The size and degree counts of `h(H)` (`|V(H)| + 6m` vertices, `8m` edges, maximum degree `max(Δ(H), 3)`), the linear running time of the decoding, and polynomial-time computability of `h(H)`.
- The conclusions `P = NP` of Theorem `thm:conditional` and Corollary `cor:ugc`, and Corollary `cor:bounded`, which are implications between complexity statements.

## Toolchain

Lean `v4.35.0-rc2` with Mathlib tag `v4.35.0-rc2` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`). The Palomar comparator requires this toolchain or later.

## Building and verifying

```bash
lake build
python3 scripts/check-lean-sources.py
bash scripts/verify-comparator.sh
```
