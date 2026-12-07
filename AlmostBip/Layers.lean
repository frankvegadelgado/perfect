module

public import AlmostBip.Basic

@[expose] public section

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
