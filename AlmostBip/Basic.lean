module

public import Mathlib

@[expose] public section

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
