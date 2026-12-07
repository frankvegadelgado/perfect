module

public import Mathlib

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Canonical standalone challenge

This file intentionally imports only Mathlib so Palomar can compile it in an
isolated canonical environment. The implementation lives in the project
modules imported by `Solution.lean`.
-/

/-!
# Vertex covers and a modulator

`IsCover G S`: `S` is a vertex cover of the simple graph `G`.
`CoversOutside G X S`: `S` covers every edge of `G - X`, that is, every edge with both ends outside `X`.
`IsMinCoverOutside G X D`: `D` is a minimum vertex cover of `G - X`.
`BipartiteOutside G X`: `G - X` is bipartite (`X` is an odd cycle transversal).
-/

namespace AlmostBip

variable {V : Type*}

/-- `S` is a vertex cover of `G`. -/
def IsCover (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S

/-- `S` covers every edge of `G - X`. -/
def CoversOutside (G : SimpleGraph V) (X S : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∉ X → v ∉ X → u ∈ S ∨ v ∈ S

/-- `D` is a minimum vertex cover of `G - X`. -/
def IsMinCoverOutside (G : SimpleGraph V) (X D : Finset V) : Prop :=
  CoversOutside G X D ∧ ∀ S : Finset V, CoversOutside G X S → D.card ≤ S.card

/-- `G - X` is bipartite. -/
def BipartiteOutside (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∃ c : V → Bool, ∀ u v, G.Adj u v → u ∉ X → v ∉ X → c u ≠ c v

end AlmostBip

/-!
# Covering the bipartite remainder exactly and adding the modulator

Let `X` be a set of vertices and `D` a minimum vertex cover of `G - X`. Then `D ∪ X` is a vertex
cover of `G` (`cover_union`), `D` is a lower bound on the size of every vertex cover of `G`
(`lower_bound_outside`), and `|D ∪ X| ≤ τ + |X|` for every vertex cover of size `τ`
(`additive_bound`). The ratio forms are `ratio_bound_cert` (in terms of `|D|`, which is computable
when `G - X` is bipartite) and `two_minus_eps`.
-/

namespace AlmostBip

open Finset

variable {V : Type*} [DecidableEq V]

/-- A cover of `G - X` together with `X` is a cover of `G`. -/
theorem cover_union (G : SimpleGraph V) (X D : Finset V) (hD : CoversOutside G X D) :
    IsCover G (D ∪ X) := by
  intro u v h
  by_cases hu : u ∈ X
  · exact Or.inl (mem_union_right _ hu)
  · by_cases hv : v ∈ X
    · exact Or.inr (mem_union_right _ hv)
    · rcases hD u v h hu hv with h' | h'
      · exact Or.inl (mem_union_left _ h')
      · exact Or.inr (mem_union_left _ h')

/-- Removing `X` from a cover of `G` leaves a cover of `G - X`. -/
theorem restrict_cover (G : SimpleGraph V) (X C : Finset V) (hC : IsCover G C) :
    CoversOutside G X (C \ X) := by
  intro u v h hu hv
  rcases hC u v h with h' | h'
  · exact Or.inl (mem_sdiff.2 ⟨h', hu⟩)
  · exact Or.inr (mem_sdiff.2 ⟨h', hv⟩)

/-- A minimum cover of `G - X` is a lower bound on the size of every cover of `G`. -/
theorem lower_bound_outside (G : SimpleGraph V) (X D C : Finset V)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C) : D.card ≤ C.card :=
  le_trans (hD.2 _ (restrict_cover G X C hC)) (card_le_card sdiff_subset)

/-- The cover `D ∪ X` is at most `|X|` larger than any cover of `G`. -/
theorem additive_bound (G : SimpleGraph V) (X D C : Finset V)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C) :
    (D ∪ X).card ≤ C.card + X.card := by
  have h1 := lower_bound_outside G X D C hD hC
  have h3 : (D ∪ X).card ≤ D.card + X.card := card_union_le D X
  omega

/-- Ratio form in terms of `|D|`, a lower bound on `τ` that is computable when `G - X` is
bipartite. -/
theorem ratio_bound_cert (G : SimpleGraph V) (X D C : Finset V)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C) (hpos : 0 < D.card) :
    ((D ∪ X).card : ℚ) ≤ (1 + (X.card : ℚ) / D.card) * C.card := by
  have h1 : (D.card : ℚ) ≤ C.card := by exact_mod_cast lower_bound_outside G X D C hD hC
  have h3 : ((D ∪ X).card : ℚ) ≤ D.card + X.card := by exact_mod_cast card_union_le D X
  have hd : (0 : ℚ) < D.card := by exact_mod_cast hpos
  have hx : (0 : ℚ) ≤ (X.card : ℚ) / D.card := by positivity
  have e : (1 + (X.card : ℚ) / D.card) * D.card = D.card + X.card := by field_simp
  nlinarith

/-- If the modulator is at most a `(1 - ε)` fraction of `τ`, the cover `D ∪ X` is within `2 - ε`
of `τ`. -/
theorem two_minus_eps (G : SimpleGraph V) (X D C : Finset V) (ε : ℚ)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C)
    (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    ((D ∪ X).card : ℚ) ≤ (2 - ε) * C.card := by
  have h : ((D ∪ X).card : ℚ) ≤ C.card + X.card := by
    exact_mod_cast additive_bound G X D C hD hC
  linarith

/-- Semantic contract for Salvador 0.1.7's optional `c0` certificate: `D` is
an exact residual cover and the returned cover is `D ∪ X`. -/
def IsC0Certificate (G : SimpleGraph V) (X D C0 : Finset V) : Prop :=
  IsMinCoverOutside G X D ∧ C0 = D ∪ X

theorem c0_cover (G : SimpleGraph V) (X D C0 : Finset V)
    (h0 : IsC0Certificate G X D C0) : IsCover G C0 := by
  rw [h0.2]
  exact cover_union G X D h0.1.1

/-- Contrapositive of `two_minus_eps`: if `D ∪ X` is larger than `(2 - ε)` times the size of a
cover `C`, then the modulator `X` is larger than `(1 - ε)` times the size of `C`. -/
theorem modulator_large_of_not_two_minus_eps (G : SimpleGraph V) (X D C : Finset V) (ε : ℚ)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C)
    (hbad : (2 - ε) * (C.card : ℚ) < ((D ∪ X).card : ℚ)) :
    (1 - ε) * (C.card : ℚ) < (X.card : ℚ) := by
  by_contra h
  exact absurd (two_minus_eps G X D C ε hD hC (not_lt.mp h)) (not_le.mpr hbad)

/-- The output of Salvador's linear-time `c0` without the exactness flag: `D` covers
`G - X` (a bipartite cover computed with a bounded number of Hopcroft--Karp phases) and
`C0 = D ∪ X`.  Minimality of `D` is not part of this contract; it holds when the last phase
finds no augmenting path, which is `IsC0Certificate`. -/
def IsC0Output (G : SimpleGraph V) (X D C0 : Finset V) : Prop :=
  CoversOutside G X D ∧ C0 = D ∪ X

/-- Every output of `c0` is a valid cover, exact or not. -/
theorem c0_output_cover (G : SimpleGraph V) (X D C0 : Finset V)
    (h0 : IsC0Output G X D C0) : IsCover G C0 := by
  rw [h0.2]
  exact cover_union G X D h0.1

/-- An exact certificate is an output of `c0`. -/
theorem IsC0Certificate.toOutput {G : SimpleGraph V} {X D C0 : Finset V}
    (h0 : IsC0Certificate G X D C0) : IsC0Output G X D C0 :=
  ⟨h0.1.1, h0.2⟩

theorem c0_two_minus_eps (G : SimpleGraph V) (X D C0 C : Finset V) (ε : ℚ)
    (h0 : IsC0Certificate G X D C0) (hC : IsCover G C)
    (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    (C0.card : ℚ) ≤ (2 - ε) * C.card := by
  rw [h0.2]
  exact two_minus_eps G X D C ε h0.1 hC hX

/-- `T` is a valid non-increasing improvement of the cover `S`. -/
def IsNonIncreasingCover (G : SimpleGraph V) (S T : Finset V) : Prop :=
  IsCover G T ∧ T.card ≤ S.card

/-- `T` is the valid result selected from an ensemble of candidate covers. -/
def IsEnsembleChoice (G : SimpleGraph V) (Candidates : List (Finset V)) (T : Finset V) : Prop :=
  IsCover G T ∧ ∀ S ∈ Candidates, T.card ≤ S.card

/-- If an ensemble retains a locally improved exact modulator certificate, its
selected cover is within `2 - ε` of every reference cover satisfying the
modulator-size hypothesis. -/
theorem two_minus_eps_of_ensemble_choice
    (G : SimpleGraph V) (X D I T C : Finset V) (Candidates : List (Finset V)) (ε : ℚ)
    (hD : IsMinCoverOutside G X D)
    (hI : IsNonIncreasingCover G (D ∪ X) I)
    (hT : IsEnsembleChoice G Candidates T) (hmem : I ∈ Candidates)
    (hC : IsCover G C) (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    (T.card : ℚ) ≤ (2 - ε) * C.card := by
  have hcert := two_minus_eps G X D C ε hD hC hX
  have hle : T.card ≤ (D ∪ X).card := (hT.2 I hmem).trans hI.2
  exact le_trans (by exact_mod_cast hle) hcert

end AlmostBip

/-!
# The bipartite layers of Salvador (strategy `c9`) on almost-bipartite graphs

Strategy `c9` splits the edges of a component into bipartite *layers* `B₀, B₁, …`: a breadth-first
majority colouring `χ` is computed, the edges whose ends get different colours form layer `0`, and
the same is done on the remaining edges. The layers are then solved in an order: in every layer the
edges with an end selected in an earlier layer are discarded (`residual`) and the rest is solved by
a bipartite cover routine (a matching, a few Hopcroft–Karp phases and Kőnig's construction).

`Run P S Bs T` is this sequential scheme: `S` is the cover selected so far, `Bs` the layers still to
solve, `T` the final cover, and `P B A` says that `A` is what the routine returns on the residual
layer `B`. Two instances of `P` are used: `CoversPairs` (any cover of the layer, which is all that
the validity of `c9` needs, `run_cover`) and `IsMinCoverPairs` (a minimum cover of the layer, which
is what Kőnig's construction returns when the last Hopcroft–Karp phase finds no augmenting path).

Main statements:

* `run_cover`: the scheme returns a vertex cover of `G` whenever the layers contain every edge.
* `run_card_le`: with minimum covers of the layers, if the cover selected so far covers `G - X`,
  every further layer adds at most `|X|` vertices, because `X` covers whatever is left of it.
* `c9_almost_bip`: if layer `0` contains every edge of `G - X` and is solved first, then
  `|T| ≤ τ + (t - 1) |X|` for `t` layers, where `τ` is the size of any vertex cover.
* `c9_exact_single_layer`: with `X = ∅` (a bipartite graph, one layer) `c9` is exact.
* `layer0_contains`: layer `0` contains `G - X` as soon as the colouring `χ` agrees with a proper
  2-colouring of `G - X` outside `X`; this is the only property of the majority colouring used.
-/

namespace AlmostBip

open Finset

variable {V : Type*} [DecidableEq V]

/-- A layer is a finite set of ordered pairs, each an edge of `G`. -/
def IsEdgeSet (G : SimpleGraph V) (B : Finset (V × V)) : Prop :=
  ∀ p ∈ B, G.Adj p.1 p.2

/-- A bipartite layer: a set of edges of `G` whose ends get different colours. -/
def IsLayer (G : SimpleGraph V) (B : Finset (V × V)) : Prop :=
  IsEdgeSet G B ∧ ∃ c : V → Bool, ∀ p ∈ B, c p.1 ≠ c p.2

/-- `S` selects an end of every pair of `B`. -/
def CoversPairs (B : Finset (V × V)) (S : Finset V) : Prop :=
  ∀ p ∈ B, p.1 ∈ S ∨ p.2 ∈ S

/-- `A` is a smallest set selecting an end of every pair of `B`. -/
def IsMinCoverPairs (B : Finset (V × V)) (A : Finset V) : Prop :=
  CoversPairs B A ∧ ∀ A' : Finset V, CoversPairs B A' → A.card ≤ A'.card

/-- The pairs of `B` with no end in `S`. -/
def residual (S : Finset V) (B : Finset (V × V)) : Finset (V × V) :=
  B.filter (fun p => p.1 ∉ S ∧ p.2 ∉ S)

/-- The sequential scheme of `c9` for one order of the layers. -/
inductive Run (P : Finset (V × V) → Finset V → Prop) :
    Finset V → List (Finset (V × V)) → Finset V → Prop
  | nil (S : Finset V) : Run P S [] S
  | cons (S : Finset V) (B : Finset (V × V)) (Bs : List (Finset (V × V))) (A T : Finset V) :
      P (residual S B) A → Run P (S ∪ A) Bs T → Run P S (B :: Bs) T

theorem mem_residual {S : Finset V} {B : Finset (V × V)} {p : V × V} :
    p ∈ residual S B ↔ p ∈ B ∧ p.1 ∉ S ∧ p.2 ∉ S := by
  simp [residual]

theorem residual_empty (B : Finset (V × V)) : residual (∅ : Finset V) B = B := by
  ext p
  simp [mem_residual]

theorem run_mono {P : Finset (V × V) → Finset V → Prop} {S T : Finset V}
    {Bs : List (Finset (V × V))} (h : Run P S Bs T) : S ⊆ T := by
  induction h with
  | nil S => exact Subset.rfl
  | cons S B Bs A T hA _ ih => exact (subset_union_left).trans ih

/-- Every layer is covered by the final selection, for any routine returning covers. -/
theorem run_covers {P : Finset (V × V) → Finset V → Prop}
    (hP : ∀ B A, P B A → CoversPairs B A) {S T : Finset V} {Bs : List (Finset (V × V))}
    (h : Run P S Bs T) : ∀ B ∈ Bs, CoversPairs B T := by
  induction h with
  | nil S => intro B hB; simp at hB
  | cons S B Bs A T hA hrun ih =>
    intro B' hB'
    have hmono : S ∪ A ⊆ T := run_mono hrun
    rcases List.mem_cons.mp hB' with rfl | hB'
    · intro p hp
      by_cases h1 : p.1 ∈ S
      · exact Or.inl (hmono (mem_union_left _ h1))
      · by_cases h2 : p.2 ∈ S
        · exact Or.inr (hmono (mem_union_left _ h2))
        · have hres : p ∈ residual S B' := mem_residual.mpr ⟨hp, h1, h2⟩
          rcases hP _ _ hA p hres with h | h
          · exact Or.inl (hmono (mem_union_right _ h))
          · exact Or.inr (hmono (mem_union_right _ h))
    · exact ih B' hB'

/-- `c9` is a vertex cover: if every edge of `G` lies in a layer, the scheme returns a cover. -/
theorem run_cover {P : Finset (V × V) → Finset V → Prop}
    (hP : ∀ B A, P B A → CoversPairs B A) (G : SimpleGraph V) {T : Finset V}
    {Bs : List (Finset (V × V))} (h : Run P ∅ Bs T)
    (hall : ∀ u v, G.Adj u v → ∃ B ∈ Bs, (u, v) ∈ B ∨ (v, u) ∈ B) : IsCover G T := by
  intro u v huv
  obtain ⟨B, hB, hmem⟩ := hall u v huv
  have hc := run_covers hP h B hB
  rcases hmem with hmem | hmem
  · exact hc _ hmem
  · rcases hc _ hmem with h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1

/-- With minimum covers of the layers, every layer after a selection covering `G - X` adds at most
`|X|` vertices: `X` covers every pair of the layer that is not yet covered. -/
theorem run_card_le (G : SimpleGraph V) (X : Finset V) {S T : Finset V}
    {Bs : List (Finset (V × V))} (h : Run IsMinCoverPairs S Bs T) :
    (∀ B ∈ Bs, IsEdgeSet G B) → CoversOutside G X S →
      T.card ≤ S.card + Bs.length * X.card := by
  induction h with
  | nil S => intro _ _; simp
  | cons S B Bs A T hA hrun ih =>
    intro hE hS
    have hB : IsEdgeSet G B := hE B (List.mem_cons_self)
    have hXcov : CoversPairs (residual S B) X := by
      intro p hp
      obtain ⟨hpB, h1, h2⟩ := mem_residual.mp hp
      by_contra hcon
      push Not at hcon
      rcases hS p.1 p.2 (hB p hpB) hcon.1 hcon.2 with h | h
      · exact h1 h
      · exact h2 h
    have hAX : A.card ≤ X.card := hA.2 X hXcov
    have hS' : CoversOutside G X (S ∪ A) := by
      intro u v huv hu hv
      rcases hS u v huv hu hv with h | h
      · exact Or.inl (mem_union_left _ h)
      · exact Or.inr (mem_union_left _ h)
    have := ih (fun B' hB' => hE B' (List.mem_cons_of_mem _ hB')) hS'
    have hcard : (S ∪ A).card ≤ S.card + A.card := card_union_le _ _
    simp only [List.length_cons]
    nlinarith

/-- Layer `0` contains every edge of `G - X` and is solved first: the final cover has at most
`τ + (t - 1) |X|` vertices, where `t - 1` is the number of further layers and `τ` the size of any
vertex cover of `G`. -/
theorem c9_almost_bip (G : SimpleGraph V) (X : Finset V) (B0 : Finset (V × V))
    (Rest : List (Finset (V × V))) {T C : Finset V}
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hcont : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0)
    (hrun : Run IsMinCoverPairs ∅ (B0 :: Rest) T) (hC : IsCover G C) :
    T.card ≤ C.card + Rest.length * X.card := by
  cases hrun with
  | cons _ _ _ A _ hA hrun' =>
    rw [residual_empty] at hA
    have hCB0 : CoversPairs B0 C := fun p hp => hC p.1 p.2 (hB0 p hp)
    have hAC : A.card ≤ C.card := hA.2 C hCB0
    have hS : CoversOutside G X (∅ ∪ A) := by
      intro u v huv hu hv
      rcases hcont u v huv hu hv with h | h
      · rcases hA.1 _ h with h1 | h1
        · exact Or.inl (mem_union_right _ h1)
        · exact Or.inr (mem_union_right _ h1)
      · rcases hA.1 _ h with h1 | h1
        · exact Or.inr (mem_union_right _ h1)
        · exact Or.inl (mem_union_right _ h1)
    have := run_card_le G X hrun' hRest hS
    simp only [empty_union] at this
    omega

/-- Ratio form: if the extra layers cost at most `(1 - ε) τ`, the ratio is at most `2 - ε`. -/
theorem c9_two_minus_eps (G : SimpleGraph V) (X : Finset V) (B0 : Finset (V × V))
    (Rest : List (Finset (V × V))) {T C : Finset V} (ε : ℚ)
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hcont : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0)
    (hrun : Run IsMinCoverPairs ∅ (B0 :: Rest) T) (hC : IsCover G C)
    (hX : ((Rest.length * X.card : ℕ) : ℚ) ≤ (1 - ε) * C.card) :
    (T.card : ℚ) ≤ (2 - ε) * C.card := by
  have h := c9_almost_bip G X B0 Rest hB0 hRest hcont hrun hC
  have h' : (T.card : ℚ) ≤ (C.card : ℚ) + ((Rest.length * X.card : ℕ) : ℚ) := by
    exact_mod_cast h
  linarith

/-- One layer (`X = ∅`, a bipartite graph): `c9` returns a vertex cover that is no larger than any
other, that is, a minimum vertex cover. -/
theorem c9_exact_single_layer (G : SimpleGraph V) (B0 : Finset (V × V)) {T : Finset V}
    (hB0 : IsEdgeSet G B0)
    (hall : ∀ u v, G.Adj u v → (u, v) ∈ B0 ∨ (v, u) ∈ B0)
    (hrun : Run IsMinCoverPairs ∅ [B0] T) :
    IsCover G T ∧ ∀ C : Finset V, IsCover G C → T.card ≤ C.card := by
  refine ⟨?_, ?_⟩
  · exact run_cover (fun B A h => h.1) G hrun
      (fun u v huv => ⟨B0, List.mem_singleton_self _, hall u v huv⟩)
  · intro C hC
    have := c9_almost_bip G ∅ B0 [] hB0 (by simp) (fun u v huv _ _ => hall u v huv) hrun hC
    simpa using this

omit [DecidableEq V] in
/-- The majority colouring `χ` of layer `0` only has to agree with a proper 2-colouring `c` of
`G - X` outside `X`: then every edge of `G - X` has ends of different `χ`-colours and lies in layer
`0`, and layer `0` is a bipartite layer. -/
theorem layer0_contains (G : SimpleGraph V) (X : Finset V) (χ c : V → Bool) (B0 : Finset (V × V))
    (hB0 : ∀ p, p ∈ B0 ↔ G.Adj p.1 p.2 ∧ χ p.1 ≠ χ p.2)
    (hc : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → c u ≠ c v)
    (hχ : ∀ v, v ∉ X → χ v = c v) :
    IsLayer G B0 ∧ ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0 := by
  refine ⟨⟨fun p hp => ((hB0 p).mp hp).1, χ, fun p hp => ((hB0 p).mp hp).2⟩, ?_⟩
  intro u v huv hu hv
  left
  refine (hB0 (u, v)).mpr ⟨huv, ?_⟩
  simp only [hχ u hu, hχ v hv]
  exact hc u v huv hu hv

end AlmostBip

namespace AlmostBip

open Finset

variable {V : Type*} [DecidableEq V]

/-- Layer `0` misses some edges of `G - X`, all of which are covered by `W`: the bound of
`c9_almost_bip` holds with the modulator `X ∪ W`. -/
theorem c9_defect (G : SimpleGraph V) (X W : Finset V) (B0 : Finset (V × V))
    (Rest : List (Finset (V × V))) {T C : Finset V}
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hW : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∉ B0 → (v, u) ∉ B0 → u ∈ W ∨ v ∈ W)
    (hrun : Run IsMinCoverPairs ∅ (B0 :: Rest) T) (hC : IsCover G C) :
    T.card ≤ C.card + Rest.length * (X.card + W.card) := by
  have hcont : ∀ u v, G.Adj u v → u ∉ X ∪ W → v ∉ X ∪ W → (u, v) ∈ B0 ∨ (v, u) ∈ B0 := by
    intro u v huv hu hv
    by_contra hcon
    push Not at hcon
    rcases hW u v huv (fun h => hu (mem_union_left _ h)) (fun h => hv (mem_union_left _ h))
      hcon.1 hcon.2 with h | h
    · exact hu (mem_union_right _ h)
    · exact hv (mem_union_right _ h)
  have h := c9_almost_bip G (X ∪ W) B0 Rest hB0 hRest hcont hrun hC
  have hle : (X ∪ W).card ≤ X.card + W.card := card_union_le _ _
  have : Rest.length * (X ∪ W).card ≤ Rest.length * (X.card + W.card) :=
    Nat.mul_le_mul_left _ hle
  omega

/-- `S` and `Cref` have the same vertices of the core `R`. -/
def AgreeOn (R Cref S : Finset V) : Prop :=
  ∀ r ∈ R, r ∈ S ↔ r ∈ Cref

/-- `S` is a smallest vertex cover of `G` among those that agree with `Cref` on the core `R`. -/
def IsCoreOptimal (G : SimpleGraph V) (R Cref S : Finset V) : Prop :=
  IsCover G S ∧ AgreeOn R Cref S ∧
    ∀ S' : Finset V, IsCover G S' → AgreeOn R Cref S' → S.card ≤ S'.card

omit [DecidableEq V] in
/-- For every vertex cover `Cref` and every core `R` there is a core-optimal cover that is no
larger than `Cref`. -/
theorem exists_core_optimal (G : SimpleGraph V) (R Cref : Finset V) (h : IsCover G Cref) :
    ∃ S, IsCoreOptimal G R Cref S ∧ S.card ≤ Cref.card := by
  classical
  have hex : ∃ n, ∃ S : Finset V, IsCover G S ∧ AgreeOn R Cref S ∧ S.card = n :=
    ⟨_, Cref, h, fun _ _ => Iff.rfl, rfl⟩
  obtain ⟨S, hS, hA, hc⟩ := Nat.find_spec hex
  refine ⟨S, ⟨hS, hA, fun S' hS' hA' => ?_⟩, ?_⟩
  · rw [hc]; exact Nat.find_min' hex ⟨S', hS', hA', rfl⟩
  · rw [hc]; exact Nat.find_min' hex ⟨Cref, h, fun _ _ => Iff.rfl, rfl⟩

omit [DecidableEq V] in
/-- With an empty core the core-optimal cover is a minimum vertex cover of `G`. -/
theorem core_optimal_empty {G : SimpleGraph V} {Cref S : Finset V}
    (h : IsCoreOptimal G ∅ Cref S) : ∀ C : Finset V, IsCover G C → S.card ≤ C.card :=
  fun C hC => h.2.2 C hC (fun r hr => by simp at hr)

/-- No vertex outside the core can be removed from a core-optimal cover. -/
theorem core_optimal_erase {G : SimpleGraph V} {R Cref S : Finset V}
    (h : IsCoreOptimal G R Cref S) : ∀ v ∈ S, v ∉ R → ¬ IsCover G (S.erase v) := by
  intro v hv hvR hcov
  have hagree : AgreeOn R Cref (S.erase v) := by
    intro r hr
    have hne : r ≠ v := fun e => hvR (e ▸ hr)
    rw [mem_erase]
    constructor
    · exact fun hh => (h.2.1 r hr).mp hh.2
    · exact fun hh => ⟨hne, (h.2.1 r hr).mpr hh⟩
  have h1 := h.2.2 _ hcov hagree
  have h2 : (S.erase v).card < S.card := card_erase_lt_of_mem hv
  omega

/-- The cover `T` of `c9`, improved by the exact step on the part outside any core `R`: the result
is a cover, is core-optimal for the reference `T`, has no removable vertex outside `R`, and has at
most `τ + (t - 1)(|X| + |W|)` vertices. -/
theorem c9_core_optimal (G : SimpleGraph V) (X W R : Finset V) (B0 : Finset (V × V))
    (Rest : List (Finset (V × V))) {T C : Finset V}
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hW : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∉ B0 → (v, u) ∉ B0 → u ∈ W ∨ v ∈ W)
    (hall : ∀ u v, G.Adj u v → ∃ B ∈ B0 :: Rest, (u, v) ∈ B ∨ (v, u) ∈ B)
    (hrun : Run IsMinCoverPairs ∅ (B0 :: Rest) T) (hC : IsCover G C) :
    ∃ S, IsCoreOptimal G R T S ∧ (∀ v ∈ S, v ∉ R → ¬ IsCover G (S.erase v)) ∧
      S.card ≤ T.card ∧ S.card ≤ C.card + Rest.length * (X.card + W.card) := by
  have hT : IsCover G T := run_cover (fun B A h => h.1) G hrun hall
  obtain ⟨S, hS, hle⟩ := exists_core_optimal G R T hT
  exact ⟨S, hS, core_optimal_erase hS, hle,
    hle.trans (c9_defect G X W B0 Rest hB0 hRest hW hrun hC)⟩

end AlmostBip

namespace AlmostBip.Public

open AlmostBip

theorem cover_union {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X D : Finset V)
    (hD : CoversOutside G X D) : IsCover G (D ∪ X) := by
  exact AlmostBip.cover_union G X D hD

theorem additive_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X D C : Finset V)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C) :
    (D ∪ X).card ≤ C.card + X.card := by
  exact AlmostBip.additive_bound G X D C hD hC

theorem ratio_bound_cert {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X D C : Finset V)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C) (hpos : 0 < D.card) :
    ((D ∪ X).card : ℚ) ≤ (1 + (X.card : ℚ) / D.card) * C.card := by
  exact AlmostBip.ratio_bound_cert G X D C hD hC hpos

theorem two_minus_eps {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X D C : Finset V) (ε : ℚ)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C)
    (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    ((D ∪ X).card : ℚ) ≤ (2 - ε) * C.card := by
  exact AlmostBip.two_minus_eps G X D C ε hD hC hX

theorem modulator_large_of_not_two_minus_eps {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X D C : Finset V) (ε : ℚ)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C)
    (hbad : (2 - ε) * (C.card : ℚ) < ((D ∪ X).card : ℚ)) :
    (1 - ε) * (C.card : ℚ) < (X.card : ℚ) := by
  exact AlmostBip.modulator_large_of_not_two_minus_eps G X D C ε hD hC hbad

theorem c0_two_minus_eps {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X D C0 C : Finset V) (ε : ℚ)
    (h0 : AlmostBip.IsC0Certificate G X D C0) (hC : AlmostBip.IsCover G C)
    (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    (C0.card : ℚ) ≤ (2 - ε) * C.card := by
  exact AlmostBip.c0_two_minus_eps G X D C0 C ε h0 hC hX

theorem two_minus_eps_of_ensemble_choice {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X D I T C : Finset V) (Candidates : List (Finset V)) (ε : ℚ)
    (hD : IsMinCoverOutside G X D)
    (hI : IsNonIncreasingCover G (D ∪ X) I)
    (hT : IsEnsembleChoice G Candidates T) (hmem : I ∈ Candidates)
    (hC : IsCover G C) (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    (T.card : ℚ) ≤ (2 - ε) * C.card := by
  exact AlmostBip.two_minus_eps_of_ensemble_choice G X D I T C Candidates ε hD hI hT hmem hC hX

theorem c9_cover {V : Type*} [DecidableEq V] (G : SimpleGraph V) {T : Finset V}
    {Bs : List (Finset (V × V))} (h : Run CoversPairs ∅ Bs T)
    (hall : ∀ u v, G.Adj u v → ∃ B ∈ Bs, (u, v) ∈ B ∨ (v, u) ∈ B) : IsCover G T := by
  exact AlmostBip.run_cover (fun B A h => h) G h hall

theorem c9_almost_bip {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (B0 : Finset (V × V)) (Rest : List (Finset (V × V))) {T C : Finset V}
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hcont : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0)
    (hrun : Run IsMinCoverPairs ∅ (B0 :: Rest) T) (hC : IsCover G C) :
    T.card ≤ C.card + Rest.length * X.card := by
  exact AlmostBip.c9_almost_bip G X B0 Rest hB0 hRest hcont hrun hC

theorem c9_exact_single_layer {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (B0 : Finset (V × V)) {T : Finset V} (hB0 : IsEdgeSet G B0)
    (hall : ∀ u v, G.Adj u v → (u, v) ∈ B0 ∨ (v, u) ∈ B0)
    (hrun : Run IsMinCoverPairs ∅ [B0] T) :
    IsCover G T ∧ ∀ C : Finset V, IsCover G C → T.card ≤ C.card := by
  exact AlmostBip.c9_exact_single_layer G B0 hB0 hall hrun

theorem layer0_contains {V : Type*} (G : SimpleGraph V) (X : Finset V) (χ c : V → Bool)
    (B0 : Finset (V × V))
    (hB0 : ∀ p, p ∈ B0 ↔ G.Adj p.1 p.2 ∧ χ p.1 ≠ χ p.2)
    (hc : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → c u ≠ c v)
    (hχ : ∀ v, v ∉ X → χ v = c v) :
    IsLayer G B0 ∧ ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0 := by
  classical
  exact AlmostBip.layer0_contains G X χ c B0 hB0 hc hχ

theorem c9_core_optimal {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X W R : Finset V)
    (B0 : Finset (V × V)) (Rest : List (Finset (V × V))) {T C : Finset V}
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hW : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∉ B0 → (v, u) ∉ B0 → u ∈ W ∨ v ∈ W)
    (hall : ∀ u v, G.Adj u v → ∃ B ∈ B0 :: Rest, (u, v) ∈ B ∨ (v, u) ∈ B)
    (hrun : Run IsMinCoverPairs ∅ (B0 :: Rest) T) (hC : IsCover G C) :
    ∃ S, IsCoreOptimal G R T S ∧ (∀ v ∈ S, v ∉ R → ¬ IsCover G (S.erase v)) ∧
      S.card ≤ T.card ∧ S.card ≤ C.card + Rest.length * (X.card + W.card) := by
  exact AlmostBip.c9_core_optimal G X W R B0 Rest hB0 hRest hW hall hrun hC

theorem restrict_cover {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X C : Finset V)
    (hC : IsCover G C) : CoversOutside G X (C \ X) := by
  exact AlmostBip.restrict_cover G X C hC

theorem lower_bound_outside {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X D C : Finset V)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C) : D.card ≤ C.card := by
  exact AlmostBip.lower_bound_outside G X D C hD hC

theorem c0_cover {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X D C0 : Finset V)
    (h0 : IsC0Certificate G X D C0) : IsCover G C0 := by
  exact AlmostBip.c0_cover G X D C0 h0

theorem c0_output_cover {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X D C0 : Finset V)
    (h0 : IsC0Output G X D C0) : IsCover G C0 := by
  exact AlmostBip.c0_output_cover G X D C0 h0

theorem c0_output_of_certificate {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (X D C0 : Finset V) (h0 : IsC0Certificate G X D C0) : IsC0Output G X D C0 := by
  exact AlmostBip.IsC0Certificate.toOutput h0

theorem c9_two_minus_eps {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (B0 : Finset (V × V)) (Rest : List (Finset (V × V))) {T C : Finset V} (ε : ℚ)
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hcont : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0)
    (hrun : Run IsMinCoverPairs ∅ (B0 :: Rest) T) (hC : IsCover G C)
    (hX : ((Rest.length * X.card : ℕ) : ℚ) ≤ (1 - ε) * C.card) :
    (T.card : ℚ) ≤ (2 - ε) * C.card := by
  exact AlmostBip.c9_two_minus_eps G X B0 Rest ε hB0 hRest hcont hrun hC hX

theorem c9_defect {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X W : Finset V)
    (B0 : Finset (V × V)) (Rest : List (Finset (V × V))) {T C : Finset V}
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hW : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∉ B0 → (v, u) ∉ B0 → u ∈ W ∨ v ∈ W)
    (hrun : Run IsMinCoverPairs ∅ (B0 :: Rest) T) (hC : IsCover G C) :
    T.card ≤ C.card + Rest.length * (X.card + W.card) := by
  exact AlmostBip.c9_defect G X W B0 Rest hB0 hRest hW hrun hC

theorem exists_core_optimal {V : Type*} (G : SimpleGraph V) (R Cref : Finset V)
    (h : IsCover G Cref) : ∃ S, IsCoreOptimal G R Cref S ∧ S.card ≤ Cref.card := by
  exact AlmostBip.exists_core_optimal G R Cref h

theorem core_optimal_empty {V : Type*} {G : SimpleGraph V} {Cref S : Finset V}
    (h : IsCoreOptimal G ∅ Cref S) : ∀ C : Finset V, IsCover G C → S.card ≤ C.card := by
  exact AlmostBip.core_optimal_empty h

theorem core_optimal_erase {V : Type*} [DecidableEq V] {G : SimpleGraph V} {R Cref S : Finset V}
    (h : IsCoreOptimal G R Cref S) : ∀ v ∈ S, v ∉ R → ¬ IsCover G (S.erase v) := by
  exact AlmostBip.core_optimal_erase h

end AlmostBip.Public
