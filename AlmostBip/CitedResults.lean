module

public import AlmostBip.Layers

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

end AlmostBip
