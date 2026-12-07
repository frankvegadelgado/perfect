module

public import AlmostBip.Layers
public import AlmostBip.Structure

@[expose] public section

/-!
# Published results and measured hypotheses used by the layers of `c9`

The theorems of `AlmostBip.Layers` take the minimum cover of every layer and the position of the
edges of `G - X` in layer `0` as hypotheses. This module states what the paper takes from the
literature and from the measurements, as hypotheses, and proves what follows from them.

* `KonigGuarantee solve exact`: cited. The bipartite routine `solve` of `c9` (a maximal matching,
  at most `p = 8` Hopcroft--Karp phases [Hopcroft and Karp, SIAM J. Comput. 2 (1973)], and
  Kőnig's construction [Kőnig, Mat. Fiz. Lapok 38 (1931)]) returns a minimum vertex cover of a
  bipartite layer whenever its last phase finds no augmenting path (`exact`), by Kőnig's theorem;
  this is Proposition 5.21 (iii) of the Salvador paper (Hexagon `hexagon:2610.00337v2`). Lean states
  the guarantee, not the routine, its running time or the matching theory behind it.
* `TruncatedKonigGuarantee G X M k D B`: cited. For a matching `M` of the bipartite graph `G - X`
  that has no augmenting path with at most `2k - 1` edges, Kőnig's construction cut at the depths
  `j = 1, …, k` gives covers `D j` of `G - X` with `|D j| ≤ |M| + |B j|`, where the sets `B j` of
  bottom vertices reached at depth `j` are disjoint sets of matched vertices [Kőnig 1931]. After `p`
  Hopcroft--Karp phases from a maximal matching there is no augmenting path with at most `2p + 1`
  edges, so `k = p + 1` [Hopcroft and Karp 1973]. `capped_of_cited` proves what follows.
* `BfsStructure G X r d`: cited. A breadth-first search of every component of `G - X` from a root `r`
  gives each vertex outside `X` its distance `d` to the root; the root has distance `0` and every
  other vertex has a neighbour at distance one less in the same component. `seeded_layer0_of_bfs`
  proves what follows.
* `exact_on_treewidth_two`: cited. Greedy minimum-degree elimination with fill-in is exact on the
  graphs of treewidth at most `2` (eliminating a vertex of degree at most `2` is a series-parallel
  reduction [Arnborg and Proskurowski, Discrete Appl. Math. 23 (1989); Bodlaender, Theor. Comput.
  Sci. 209 (1998)]), so the core of `c12` is empty there. The running time `O(2^w w n + m)` of the
  bucket elimination with width cap `w` is also cited from these references; Lean does not state
  running times.
* `LayerZeroAgreement G X B0`: measured, not proved. Every edge of `G - X` lies in layer `0`, which
  holds as soon as the breadth-first majority colouring agrees with a proper 2-colouring of `G - X`
  outside `X` (`layer0_contains`). Whether the majority colouring of `c9` has this property on a
  given graph is measured by `car/car_c9_agreement.py` of the Salvador repository.
-/

namespace AlmostBip

open Finset

variable {V : Type*} [DecidableEq V]

/-- The pairs of `B` admit a 2-colouring: `B` is a bipartite layer. -/
def HasColouring (B : Finset (V × V)) : Prop :=
  ∃ c : V → Bool, ∀ p ∈ B, c p.1 ≠ c p.2

/-- Cited: Kőnig's theorem with the Hopcroft--Karp phases. On a bipartite layer whose last phase
finds no augmenting path (`exact`), the routine `solve` returns a minimum cover. -/
def KonigGuarantee (solve : Finset (V × V) → Finset V) (exact : Finset (V × V) → Prop) : Prop :=
  ∀ B, HasColouring B → exact B → IsMinCoverPairs B (solve B)

/-- Measured: layer `0` contains every edge of `G - X`. -/
def LayerZeroAgreement (G : SimpleGraph V) (X : Finset V) (B0 : Finset (V × V)) : Prop :=
  ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0

theorem hasColouring_residual {S : Finset V} {B : Finset (V × V)} (h : HasColouring B) :
    HasColouring (residual S B) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun p hp => hc p (mem_residual.mp hp).1⟩

/-- A run of a routine satisfying `P` on bipartite residual layers is a run of a routine
satisfying `Q`, when `P` implies `Q` on bipartite layers. -/
theorem run_weaken {P Q : Finset (V × V) → Finset V → Prop}
    (hPQ : ∀ R A, HasColouring R → P R A → Q R A) {S T : Finset V}
    {Bs : List (Finset (V × V))} (h : Run P S Bs T) :
    (∀ B ∈ Bs, HasColouring B) → Run Q S Bs T := by
  induction h with
  | nil S => intro _; exact Run.nil S
  | cons S B Bs A T hA hrun ih =>
    intro hB
    exact Run.cons S B Bs A T
      (hPQ _ _ (hasColouring_residual (hB B List.mem_cons_self)) hA)
      (ih (fun B' h' => hB B' (List.mem_cons_of_mem _ h')))

omit [DecidableEq V] in
/-- A colouring `χ` of layer `0` that agrees with a proper 2-colouring of `G - X` outside `X`
gives `LayerZeroAgreement`. -/
theorem layerZeroAgreement_of_colouring (G : SimpleGraph V) (X : Finset V) (χ c : V → Bool)
    (B0 : Finset (V × V)) (hB0 : ∀ p, p ∈ B0 ↔ G.Adj p.1 p.2 ∧ χ p.1 ≠ χ p.2)
    (hc : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → c u ≠ c v)
    (hχ : ∀ v, v ∉ X → χ v = c v) : LayerZeroAgreement G X B0 := by
  classical
  exact (layer0_contains G X χ c B0 hB0 hc hχ).2

/-- `c9` on an almost-bipartite graph, from the cited guarantee: if the routine `solve` ends exactly
on every bipartite layer (the flag `c9_exact` of the experiments), and layer `0` contains `G - X`,
the run that solves layer `0` first returns at most `τ + (t - 1)|X|` vertices. -/
theorem c9_almost_bip_cited (G : SimpleGraph V) (X : Finset V) (B0 : Finset (V × V))
    (Rest : List (Finset (V × V))) {T C : Finset V}
    (solve : Finset (V × V) → Finset V) (exact : Finset (V × V) → Prop)
    (hK : KonigGuarantee solve exact) (hex : ∀ B, HasColouring B → exact B)
    (hcol : ∀ B ∈ B0 :: Rest, HasColouring B)
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hcont : LayerZeroAgreement G X B0)
    (hrun : Run (fun B A => A = solve B) ∅ (B0 :: Rest) T) (hC : IsCover G C) :
    T.card ≤ C.card + Rest.length * X.card := by
  refine c9_almost_bip G X B0 Rest hB0 hRest hcont ?_ hC
  refine run_weaken ?_ hrun hcol
  intro R A hR hA
  subst hA
  exact hK R hR (hex R hR)

/-- Cited: the truncated Kőnig covers of a matching of `G - X` without short augmenting paths. -/
def TruncatedKonigGuarantee (G : SimpleGraph V) (X : Finset V) (M : Finset (V × V)) (k : ℕ)
    (D B : ℕ → Finset V) : Prop :=
  (∀ j ∈ Icc 1 k, CoversOutside G X (D j)) ∧ (∀ j ∈ Icc 1 k, (D j).card ≤ M.card + (B j).card) ∧
    ∑ j ∈ Icc 1 k, (B j).card ≤ M.card

/-- The capped matching routine: one of the truncated covers gives `(2 + 1/k - ε) |C|`. -/
theorem capped_of_cited (G : SimpleGraph V) (X C : Finset V) (M : Finset (V × V)) (k : ℕ)
    (hk : 0 < k) (D B : ℕ → Finset V) (ε : ℚ) (hM : IsMatchingOutside G X M)
    (hT : TruncatedKonigGuarantee G X M k D B) (hC : IsCover G C)
    (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    ∃ j ∈ Icc 1 k, CoversOutside G X (D j) ∧
      (((D j ∪ X).card : ℕ) : ℚ) ≤ (1 + 1 / (k : ℚ) + 1 - ε) * C.card :=
  truncated_ratio G X C M k hk D B ε hM hT.1 hT.2.1 hT.2.2 hC hX

/-- Cited: the structure of a breadth-first search of the components of `G - X`. -/
def BfsStructure (G : SimpleGraph V) (X : Finset V) (r : V → V) (d : V → ℕ) : Prop :=
  (∀ u v, G.Adj u v → u ∉ X → v ∉ X → r u = r v) ∧ (∀ v, v ∉ X → d v = 0 → v = r v) ∧
    ∀ v, v ∉ X → d v ≠ 0 → ∃ u, u ∉ X ∧ G.Adj u v ∧ d u + 1 = d v ∧ r u = r v

omit [DecidableEq V] in
/-- Layer `0` built from the parity of the breadth-first distance contains every edge of `G - X`
when `G - X` is bipartite. -/
theorem seeded_layer0_of_bfs (G : SimpleGraph V) (X : Finset V) (r : V → V) (d : V → ℕ)
    (χ : V → Bool) (B0 : Finset (V × V)) (hbip : BipartiteOutside G X)
    (hB0 : ∀ p, p ∈ B0 ↔ G.Adj p.1 p.2 ∧ χ p.1 ≠ χ p.2)
    (hχ : ∀ v, v ∉ X → χ v = decide (d v % 2 = 1)) (hbfs : BfsStructure G X r d) :
    IsLayer G B0 ∧ ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0 := by
  obtain ⟨c, hc⟩ := hbip
  exact seeded_layer0 G X c r d χ B0 hB0 hχ hc hbfs.1 hbfs.2.1 hbfs.2.2

omit [DecidableEq V] in
/-- Cited elimination: if the core of the bounded elimination is empty on the graphs of treewidth at
most `2` (`tw2` stands for that class), the core-optimal cover is a minimum vertex cover there. -/
theorem exact_on_treewidth_two {tw2 : Prop} {G : SimpleGraph V} {R T S : Finset V}
    (hcite : tw2 → R = ∅) (htw : tw2) (h : IsCoreOptimal G R T S) :
    ∀ C : Finset V, IsCover G C → S.card ≤ C.card := by
  have hR : R = ∅ := hcite htw
  subst hR
  exact core_optimal_empty h

end AlmostBip
