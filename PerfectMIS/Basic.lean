module

public import Mathlib

@[expose] public section

/-!
# Independent dominating sets and vertex covers

`IsIndep G s`: no two vertices of `s` are adjacent. `IsDominating G d`: every vertex outside `d`
has a neighbour in `d`. `IsIDS G d`: `d` is an independent dominating set (a maximal
independent set). A vertex cover of an edge system `s, t : E → V` (the edge `e` joins `s e`
and `t e`) is a set `C` with `s e ∈ C ∨ t e ∈ C` for every edge `e`.
-/

namespace PerfectMIS

variable {W V E : Type*}

/-- A finite vertex set with no two adjacent vertices. -/
def IsIndep (G : SimpleGraph W) (d : Finset W) : Prop :=
  ∀ x ∈ d, ∀ y ∈ d, ¬ G.Adj x y

/-- Every vertex outside `d` has a neighbour in `d`. -/
def IsDominating (G : SimpleGraph W) (d : Finset W) : Prop :=
  ∀ v, v ∉ d → ∃ w ∈ d, G.Adj v w

/-- An independent dominating set. -/
def IsIDS (G : SimpleGraph W) (d : Finset W) : Prop :=
  IsIndep G d ∧ IsDominating G d

/-- A vertex cover of a simple graph. -/
def IsVertexCover (H : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ x y, H.Adj x y → x ∈ C ∨ y ∈ C

/-- `C` meets every edge `e`, which joins `s e` and `t e`. -/
def IsCover (s t : E → V) (C : Finset V) : Prop :=
  ∀ e, s e ∈ C ∨ t e ∈ C

end PerfectMIS
