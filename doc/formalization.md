# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch.

## Main result

`G` is a finite simple graph on a vertex type with decidable equality, `X` a finset of vertices. A set `S` covers `G - X` (`CoversOutside G X S`) when every edge with both ends outside `X` has an end in `S`; `IsMinCoverOutside G X D` says that `D` covers `G - X` and has at most as many vertices as every such set. `BipartiteOutside G X` says that `G - X` has a proper 2-colouring.

* Lemma `lem:union`: `AlmostBip.cover_union`. If `D` covers `G - X`, then `D ∪ X` is a vertex cover of `G`.
* Lemma `lem:restriction`: `AlmostBip.restrict_cover`. If `C` is a vertex cover of `G`, then `C \ X` covers `G - X`.
* Lemma `lem:lower`: `AlmostBip.lower_bound_outside`. A minimum cover `D` of `G - X` satisfies `|D| ≤ |C|` for every vertex cover `C` of `G`.
* Theorem `thm:additive`: `AlmostBip.additive_bound`. `|D ∪ X| ≤ |C| + |X|`.
* Theorem `thm:ratio`: `AlmostBip.ratio_bound_cert` (`|D ∪ X| ≤ (1 + |X|/|D|)|C|` for `|D| > 0`, `AlmostBip.modulator_large_of_not_two_minus_eps` (`|D ∪ X| > (2 − ε)|C|` gives `|X| > (1 − ε)|C|`, Section `sec:ugc`) and `AlmostBip.two_minus_eps` (`|X| ≤ (1 − ε)|C|` gives `|D ∪ X| ≤ (2 − ε)|C|`).
* Salvador 0.1.8's optional `c0` contract is `AlmostBip.IsC0Output` (`D` covers `G − X`, `C0 = D ∪ X`; `AlmostBip.c0_output_cover` proves it is a cover) and, when `D` is minimum, `AlmostBip.IsC0Certificate`; `AlmostBip.c0_cover` proves its returned `D ∪ X` is a cover and `AlmostBip.c0_two_minus_eps` proves the `2 − ε` bound. The Lean result abstracts the matching implementation: with a supplied modulator, the implementation runs the bipartite routine of `c9` (the NetworkX minimum maximal matching, at most 8 Hopcroft–Karp phases, Kőnig's construction) in linear time, `O(phases · (n + m))`; the cover of the remainder is minimum, as the contract requires, when the last phase finds no augmenting path.
* `AlmostBip.two_minus_eps_of_ensemble_choice`: an ensemble result is within `2 − ε` whenever it selects a cover no larger than a locally improved `D ∪ X` certificate. Thus arbitrary heuristic candidates (including the `c9` layers) may be added without weakening the certified bound; the certificate candidate must remain in the final selection.

### The layers of `c9`

`AlmostBip.Layers` reproduces the layered scheme of the Salvador strategy `c9`. A layer is a finite set of ordered pairs, each an edge of `G` (`IsEdgeSet`, `IsLayer`). `residual S B` is the set of pairs of `B` with no end in `S`. `Run P S Bs T` is the sequential scheme: from the selection `S`, the next layer `B` is solved on `residual S B` by a routine whose result `A` satisfies `P`, and the run continues from `S ∪ A`. `P = CoversPairs` is any cover of the residual; `P = IsMinCoverPairs` is a minimum cover, which is what Kőnig's construction returns when the last Hopcroft–Karp phase finds no augmenting path.

* Lemma `lem:c9valid`: `AlmostBip.run_cover` (`c9_cover` in `Public`). If every edge of `G` lies in a layer, the run returns a vertex cover of `G`.
* `AlmostBip.run_card_le`. In an exact run, if the selection so far covers `G - X`, every further layer adds at most `|X|` vertices.
* Theorem `thm:c9`: `AlmostBip.c9_almost_bip`. If the first layer contains every edge of `G - X` and is solved first, an exact run with `t` layers returns `T` with `|T| ≤ |C| + (t - 1)|X|` for every vertex cover `C`.
* Corollary `cor:c9eps`: `AlmostBip.c9_two_minus_eps`. `(t - 1)|X| ≤ (1 − ε)|C|` gives `|T| ≤ (2 − ε)|C|`.
* Corollary `cor:c9exact`: `AlmostBip.c9_exact_single_layer`. With a single layer containing every edge, the exact run returns a minimum vertex cover.
* Lemma `lem:layer0`: `AlmostBip.layer0_contains`. If the colouring `χ` agrees with a proper 2-colouring of `G - X` outside `X`, the first layer contains every edge of `G - X`. That the breadth-first majority colouring has this property is a hypothesis, not proved.

### Missing edges and the core-optimal cover (`AlmostBip.CoreOptimal`)

* Corollary `cor:defect`: `AlmostBip.c9_defect`. If `W` covers every edge of `G - X` that is not in layer 0, then `|T| ≤ |C| + (t - 1)(|X| + |W|)` (Theorem `thm:c9` applied to `X ∪ W`).
* `AlmostBip.AgreeOn R Cref S`, `AlmostBip.IsCoreOptimal G R Cref S`: `S` is a smallest vertex cover among those that agree with the reference cover `Cref` on the core `R` (the exact step of `c12`).
* Theorem `thm:core`: `AlmostBip.exists_core_optimal` (a core-optimal cover exists and is no larger than `Cref`), `core_optimal_empty` (with `R = ∅` it is a minimum cover), `core_optimal_erase` (no vertex outside `R` can be removed), `c9_core_optimal` (with the bound of `c9_defect`).
* Measured by `car/car_c9_core_optimal.py` of the Salvador repository on 251 instances (one instance exceeded 120 s): with `Cref` the cover of `c9` and the elimination width cap 10 of `c12`, `S` is a cover that agrees with `Cref` on the core, is not larger than `Cref`, and has no removable vertex outside the core, for the cover of `c9` and for the cover of the natural order of the layers, on all 251 instances; the core is not empty on any instance (largest core 16421); `|S| < |Cref|` on 63 instances (374 vertices saved); `|S| = τ` on 80 of the 115 instances with `τ` known (largest `|S|/τ` 1.0306); `|S| < |X| + ν(G - X)` on 35 instances (largest ratio 1.1187); the bound of `c9_defect` holds on all 186 instances whose bipartite solves were exact, and with `τ` on all 83 of them with `τ` known (Table `tab:core` of the paper).

### Matchings that stop short of optimality (`AlmostBip.Certified`)

* `AlmostBip.IsMatchingOutside G X M`, Lemma `lem:matching`: `AlmostBip.matching_le_cover`. A matching of `G − X` has at most `|C \ X|` edges, for every vertex cover `C` of `G`.
* Theorem `thm:certified`: `AlmostBip.certified_ratio`, `certified_two_minus_eps`, `c0_output_certified`. A cover `D` of `G − X` with `|D| ≤ ρ|M|` gives `|D ∪ X| ≤ ρ|C| + |X|`, and `(ρ + 1 − ε)|C|` when `|X| ≤ (1 − ε)|C|`; the same for the output `C0 = D ∪ X` of `c0`.
* Theorem `thm:capped`: `AlmostBip.exists_small_layer`, `truncated_ratio`. If the covers `D j` (`j = 1..k`) satisfy `|D j| ≤ |M| + |B j|` with the layers `B j` of total size at most `|M|`, some `D j ∪ X` has at most `(1 + 1/k + 1 − ε)|C|` vertices. The construction of the layers (Lemma `lem:truncated`) and the Hopcroft–Karp bound (no augmenting path of at most `2p + 1` edges after `p` phases) are the cited hypothesis `TruncatedKonigGuarantee` (`capped_of_cited`); the script `car/car_truncated_konig.py` of the Salvador repository checks the cover and the bound on the instances of `car_almost_bipartite.py`.

### Capped layers, the first layer from a modulator and the core improvement (`AlmostBip.Structure`)

* Corollary `cor:cappedlayers`: `AlmostBip.IsCappedCoverPairs`, `run_card_le_capped`, `c9_capped`. If the routine returns on every residual layer a cover of at most `ρ` times the minimum and layer 0 contains `G - X`, then `|T| ≤ ρ(|C| + (t - 1)|X|)`.
* Proposition `prop:seeded`: `seeded_proper`, `seeded_layer0`. The parity of the breadth-first distance in `G - X` is a proper 2-colouring of `G - X` (given a root, a distance and a parent for every vertex), so layer 0 contains every edge of `G - X`; `c9_almost_bip` then gives the bound.
* Proposition `prop:fan`: `fan_defect`. If `χ` is constant on a path, no edge of the path is in layer 0 and every cover of the path has at least `n/2` vertices (the values of `χ` for the fan graph follow from the rule of `c9` and are a hypothesis).
* Proposition `prop:elimination` (3): `core_optimal_improves`. If a vertex outside the core can be removed from the reference cover, the core-optimal cover is smaller.

### Cited and measured hypotheses (`AlmostBip.CitedResults`)

The two hypotheses of the layer theorems are stated as definitions, as in the other Palomar developments, and the theorems that use them are conditional on them.

* `KonigGuarantee solve exact` (cited): the bipartite routine of `c9` (a maximal matching, at most 8 Hopcroft–Karp phases, Kőnig's construction) returns a minimum cover of a bipartite layer whenever its last phase finds no augmenting path. References: Kőnig (1931), Hopcroft and Karp (1973), and Proposition 5.21 (iii) of the Salvador paper (Hexagon `hexagon:2610.00337v2`). The routine, its running time and the matching theory are not formalized, and Mathlib has no Kőnig theorem.
* `LayerZeroAgreement G X B0` (measured, not proved): layer 0 contains every edge of `G - X`. It follows from `layerZeroAgreement_of_colouring` when the colouring agrees with a proper 2-colouring of `G - X` outside `X`. Whether the breadth-first majority colouring of `c9` has this property is measured by `car/car_c9_agreement.py` of the Salvador repository. Measured on the 250 instances of the paper: layer 0 contains every edge of `G - X` on 99 instances (63 of the 214 where `G - X` has an edge); the least fraction of the edges of `G - X` in layer 0 is 0.6920; every bipartite solve ended with a maximum matching on 185; both hypotheses hold on 83 instances, and on these the bound `|T| ≤ |X| + ν(G - X) + (t - 1)|X|` holds on all 83 and `|T| ≤ τ + (t - 1)|X|` on all 47 with `τ` known (Table `tab:agree` of the paper).
* `TruncatedKonigGuarantee G X M k D B` (cited): the truncated Kőnig covers of a matching of `G - X` without augmenting paths of at most `2k - 1` edges (Kőnig 1931; Hopcroft and Karp 1973); `capped_of_cited` states the consequence.
* `BfsStructure G X r d` (cited): the root, distance and parent structure of a breadth-first search of the components of `G - X`; `seeded_layer0_of_bfs` states the consequence.
* `exact_on_treewidth_two` (cited): the bounded elimination of `c12` has an empty core on graphs of treewidth at most 2 (Arnborg and Proskurowski 1989; Bodlaender 1998), and the running time `O(2^w w n + m)` of the elimination is cited from the same references.
* `AlmostBip.c9_almost_bip_cited`: `c9_almost_bip` from `KonigGuarantee`, exactness of every bipartite solve (the flag `c9_exact` of the experiments) and `LayerZeroAgreement`; `run_weaken` and `hasColouring_residual` carry the minimum-cover property to the residual layers.

`Challenge.lean` contains all definitions and proofs of the modules `Basic`, `Modulator`, `Layers`, `CoreOptimal`, `Certified` and `Structure` and, in `AlmostBip.Public`, the 21 statements compared by the Palomar comparator (`comparator.json`): `cover_union`, `additive_bound`, `ratio_bound_cert`, `two_minus_eps`, `modulator_large_of_not_two_minus_eps`, `c9_cover`, `c9_almost_bip`, `c9_exact_single_layer`, `layer0_contains`, `c9_core_optimal`, `c0_output_cover`, `c0_two_minus_eps`, `two_minus_eps_of_ensemble_choice`, `c9_two_minus_eps`, `c9_defect`, `certified_two_minus_eps`, `c0_output_certified`, `c9_capped`, `seeded_layer0`, `fan_defect` and `core_optimal_improves`; `Solution.lean` proves them from the project modules. `truncated_ratio` (Theorem `thm:capped`) is proved in the module `Certified` but is not part of the compared page, which has a size limit. The hypothesis `BipartiteOutside G X` is not used by the size bounds.

## Toolchain

The development builds with Lean `v4.35.0-rc2` and the Mathlib tag `v4.35.0-rc2`, as the Palomar comparator requires.

## Cited, not proved

* Kőnig's theorem and the polynomial-time computation of a minimum cover of a bipartite graph (used operationally by Salvador 0.1.8's `c0`; in the layers of `c9` the minimum cover of a layer is a hypothesis).
* The Salvador algorithm and its guarantees (Vega, Hexagon `hexagon:2610.00337v2`).
* The Unique Games hardness of vertex cover within `2 − ε` (Khot and Regev), which holds even for almost-bipartite graphs (Bansal and Khot).

## Not formalized

The running times, the Salvador algorithm (in `c9`: Kőnig's construction, the Hopcroft–Karp phases and the breadth-first majority colouring), and the computed data of the paper (`car/car_almost_bipartite.py` in the Salvador repository).
