# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch.

## Main result

The graph `h(H)`: every edge `uv` of `H` is replaced by the six vertices `a, b, c, d, x, y` and the eight edges `ua, ab, bc, cd, dv, bx, xy, yc` (Section `sec:gadget` of the paper). `H` is a finite simple graph on a finite vertex type; the order of the two ends of every edge is a choice (`src`, `tgt` in `Bridge`), and the identity does not depend on it.

* Lemma `lem:decode` (decoding): `PerfectMIS.vc_decode`. For every independent dominating set `D` of `hOf H`, `decode (src H) (tgt H) D` is a vertex cover of `H` and `|decode D| + 2 |E(H)| ≤ |D|`.
* Lemma `lem:construction`: `PerfectMIS.vc_exists_ids`. For a vertex cover `C` of a graph without isolated vertices there is an independent dominating set of `hOf H` with `|C| + 2 |E(H)|` vertices.
* Proposition `prop:identity`: `PerfectMIS.vc_ids_identity`. A minimum independent dominating set `D₀` of `hOf H` and a minimum vertex cover `C₀` satisfy `|D₀| = |C₀| + 2 |E(H)|`, for `H` without isolated vertices.
* Theorem `thm:ratio`: `PerfectMIS.vc_decode_ratio`. If `|D| ≤ |D₀| + (1 − θ) |C₀|` for a real `θ`, then `decode D` is a vertex cover with `|decode D| ≤ (2 − θ) |C₀|`.
* Corollary (named for its usual approximation notation): `PerfectMIS.vc_decode_two_sub_epsilon`. With `θ = ε`, the same hypotheses yield a vertex cover of size at most `(2 − ε)|C₀|`.
* Converse transfer: `PerfectMIS.vc_lift_ratio`. A vertex cover `C` with `|C| ≤ (2 − ε)|C₀|` lifts to an independent dominating set meeting `|dset C| ≤ |D₀| + (1 − ε)|C₀|`.

`Challenge.lean` contains all definitions and proofs of the four modules and the four statements above in `PerfectMIS.Public`; `Solution.lean` proves them from the project modules.

### Local-overhead certificate

For an independent dominating set `D`, define `X` as the original vertices that
belong to `D` and define `q` as the number of host edges whose two ends are not
in `X`. `PerfectMIS.gadget_overhead` proves that the sum of selected internal
gadget vertices is at least `2|E(H)| + q`. `PerfectMIS.ids_overhead` combines
this with `card_split` and proves `|X| + 2|E(H)| + q <= |D|`.

This is the formal local explanation for favourable gadget runs: an edge is
free of the one-vertex penalty exactly when the candidate selects one of its
host endpoints. Conversely, `pk_indep`, `pk_dom`, and `pk_card` certify the
two-internal-vertices-per-gadget normal form for every covered edge.

`dset` is the certified cover--lift strategy. Given a vertex cover `C`, it
constructs an independent dominating set with exactly `|C| + 2|E(H)|` vertices;
`dset_no_penalty` proves that no host edge is unresolved in this construction,
and `decode_dset` proves that decoding the constructed set returns exactly `C`.
With a maximal-matching 2-approximate vertex cover as input, this gives the
standard linear-time factor-2 baseline on the gadget family. The matching
algorithm and its running time are not formalized here.

Consequently, the unresolved strict goal is exactly the global Vertex Cover
problem: `vc_lift_ratio` and `vc_decode_two_sub_epsilon` give the two directions
of the reduction between a strict `2 − ε` cover bound and the corresponding
strict additive bound on the gadget.

### Exact bipartite-host procedure

For a bipartite host `H`, the standard maximum-matching/minimum-vertex-cover
procedure supplies an exact cover `C`. `PerfectMIS.vc_lift_optimal` then proves
that `dset (src H) (tgt H) C` is an optimal independent dominating set of
`hOf H`. This is an exact polynomial-time procedure for the reduction image of
bipartite host graphs, not a claim about arbitrary bipartite IDS instances.

## Toolchain

The development builds with Lean `v4.35.0-rc2` and the Mathlib tag `v4.35.0-rc2`, as the Palomar comparator requires.

## Proved in Lean

* `Basic`: `IsIndep G d`, `IsDominating G d`, `IsIDS G d` (independent and dominating), `IsVertexCover H C` and `IsCover s t C` for an edge system `s, t : E → V` (the edge `e` joins `s e` and `t e`).
* `Gadget`: `Gad` (six vertices `ga, gb, gc, gd, gx, gy`), `gadAdj` (adjacency inside a gadget), `hGraph s t` on `V ⊕ (E × Gad)` (the vertex `inl (s e)` is joined to `ga` of `e`, `gd` of `e` to `inl (t e)`, and the gadget vertices as in the paper), and `adj_inl_inl`, `adj_inl_inr`, `adj_inr_inr` (the adjacency relation of `hGraph`).
* `Reduction`: `dom_gad` (domination of a gadget vertex), `card_split` (`|D|` as the number of original vertices plus the sum of the gadget parts), `gadget_bound` (Lemma `lem:gadget`: `2 + [neither end in D] ≤ |D_e|`), `decode`, `decode_cover`, `decode_card` (Lemma `lem:decode`), `pk`, `pk_indep`, `pk_dom`, `pk_card` (the three vertex patterns of Lemma `lem:construction`), `dset`, `exists_ids_of_cover` (Lemma `lem:construction`), `ids_card_eq` (Proposition `prop:identity` for an edge system) and `decode_ratio` (Theorem `thm:ratio` for an edge system).
* `Bridge`: `ends`, `src`, `tgt`, `hOf H`, `adj_src_tgt`, `isCover_iff` (covers of the edge system are the vertex covers of `H`), `noIsolated_iff`, `card_edgeSet` and the theorems `vc_exists_ids`, `vc_decode`, `vc_ids_identity`, `vc_decode_ratio`, `vc_decode_two_sub_epsilon`.

## Cited from the literature

* The Unique Games hardness of vertex cover within `2 − ε₀` (Khot–Regev) and `2 − (2 + o_d(1)) log log d / log d` on graphs of maximum degree `d` (Austrin–Khot–Safra), used only in Theorem `thm:conditional`, Corollary `cor:ugc` and Corollary `cor:bounded`.
* The proof of the Unique Games Conjecture reported by the OpenAI Math Team (Result Family 102, October 2026); it has not been peer reviewed and its formalization has not been checked here.
* The reduction of Chlebík and Chlebíková, whose gadget is stated explicitly here.

## Not formalized

* The counts `|V(H)| + 6m` vertices, `8m` edges and maximum degree `max(Δ(H), 3)` of `h(H)`, the polynomial size of `h(H)` and the linear time of the decoding.
* The conclusion `P = NP` of Theorem `thm:conditional` and Corollary `cor:ugc` and the statement of Corollary `cor:bounded`: they are implications between statements about polynomial-time algorithms and NP-hardness.
* The Unique Games Conjecture and the hardness thresholds above.
* Any particular approximation algorithm for independent domination. The Lean theorem is an implication about any verified independent dominating set satisfying the stated additive hypothesis.
* The maximum-matching/minimum-cover algorithm and its complexity analysis for bipartite hosts; Lean verifies the lift once an exact cover is supplied.
