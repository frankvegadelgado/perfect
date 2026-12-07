# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch.

## Main result

The graph `h(H)`: every edge `uv` of `H` is replaced by the six vertices `a, b, c, d, x, y` and the eight edges `ua, ab, bc, cd, dv, bx, xy, yc` (Section `sec:gadget` of the paper). `H` is a finite simple graph on a finite vertex type; the order of the two ends of every edge is a choice (`src`, `tgt` in `Bridge`), and the identity does not depend on it.

* Lemma `lem:decode` (decoding): `PerfectMIS.vc_decode`. For every independent dominating set `D` of `hOf H`, `decode (src H) (tgt H) D` is a vertex cover of `H` and `|decode D| + 2 |E(H)| ≤ |D|`.
* Lemma `lem:construction`: `PerfectMIS.vc_exists_ids`. For a vertex cover `C` of a graph without isolated vertices there is an independent dominating set of `hOf H` with `|C| + 2 |E(H)|` vertices.
* Proposition `prop:identity`: `PerfectMIS.vc_ids_identity`. A minimum independent dominating set `D₀` of `hOf H` and a minimum vertex cover `C₀` satisfy `|D₀| = |C₀| + 2 |E(H)|`, for `H` without isolated vertices.
* Theorem `thm:ratio`: `PerfectMIS.vc_decode_ratio`. If `|D| ≤ |D₀| + (1 − θ) |C₀|` for a real `θ`, then `decode D` is a vertex cover with `|decode D| ≤ (2 − θ) |C₀|`.

`Challenge.lean` contains all definitions and proofs of the four modules and the four statements above in `PerfectMIS.Public`; `Solution.lean` proves them from the project modules.

## Toolchain

The development builds with Lean `v4.35.0-rc2` and the Mathlib tag `v4.35.0-rc2`, as the Palomar comparator requires.

## Proved in Lean

* `Basic`: `IsIndep G d`, `IsDominating G d`, `IsIDS G d` (independent and dominating), `IsVertexCover H C` and `IsCover s t C` for an edge system `s, t : E → V` (the edge `e` joins `s e` and `t e`).
* `Gadget`: `Gad` (six vertices `ga, gb, gc, gd, gx, gy`), `gadAdj` (adjacency inside a gadget), `hGraph s t` on `V ⊕ (E × Gad)` (the vertex `inl (s e)` is joined to `ga` of `e`, `gd` of `e` to `inl (t e)`, and the gadget vertices as in the paper), and `adj_inl_inl`, `adj_inl_inr`, `adj_inr_inr` (the adjacency relation of `hGraph`).
* `Reduction`: `dom_gad` (domination of a gadget vertex), `card_split` (`|D|` as the number of original vertices plus the sum of the gadget parts), `gadget_bound` (Lemma `lem:gadget`: `2 + [neither end in D] ≤ |D_e|`), `decode`, `decode_cover`, `decode_card` (Lemma `lem:decode`), `pk`, `pk_indep`, `pk_dom`, `pk_card` (the three vertex patterns of Lemma `lem:construction`), `dset`, `exists_ids_of_cover` (Lemma `lem:construction`), `ids_card_eq` (Proposition `prop:identity` for an edge system) and `decode_ratio` (Theorem `thm:ratio` for an edge system).
* `Bridge`: `ends`, `src`, `tgt`, `hOf H`, `adj_src_tgt`, `isCover_iff` (covers of the edge system are the vertex covers of `H`), `noIsolated_iff`, `card_edgeSet` and the four theorems `vc_exists_ids`, `vc_decode`, `vc_ids_identity`, `vc_decode_ratio`.

## Cited from the literature

* The Unique Games hardness of vertex cover within `2 − ε₀` (Khot–Regev) and `2 − (2 + o_d(1)) log log d / log d` on graphs of maximum degree `d` (Austrin–Khot–Safra), used only in Theorem `thm:conditional`, Corollary `cor:ugc` and Corollary `cor:bounded`.
* The proof of the Unique Games Conjecture reported by the OpenAI Math Team (Result Family 102, October 2026); it has not been peer reviewed and its formalization has not been checked here.
* The reduction of Chlebík and Chlebíková, whose gadget is stated explicitly here.

## Not formalized

* The counts `|V(H)| + 6m` vertices, `8m` edges and maximum degree `max(Δ(H), 3)` of `h(H)`, the polynomial size of `h(H)` and the linear time of the decoding.
* The conclusion `P = NP` of Theorem `thm:conditional` and Corollary `cor:ugc` and the statement of Corollary `cor:bounded`: they are implications between statements about polynomial-time algorithms and NP-hardness.
* The Unique Games Conjecture and the hardness thresholds above.
