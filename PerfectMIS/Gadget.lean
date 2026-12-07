module

public import PerfectMIS.Basic

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The graph `h(H)` of the vertex cover reduction

Every edge `e` of `H`, joining `s e` and `t e`, is replaced by the gadget with six new vertices
`a, b, c, d, x, y` and the eight edges `s e - a`, `a - b`, `b - c`, `c - d`, `d - t e`,
`b - x`, `x - y`, `y - c`. The vertex type of `h(H)` is `V ⊕ (E × Gad)`.
-/

namespace PerfectMIS

open Finset

/-- The six gadget vertices. -/
inductive Gad
  | ga | gb | gc | gd | gx | gy
  deriving DecidableEq

instance : Fintype Gad :=
  ⟨⟨{Gad.ga, Gad.gb, Gad.gc, Gad.gd, Gad.gx, Gad.gy}, by decide⟩, fun g => by cases g <;> decide⟩

variable {V E : Type*}

/-- Adjacency inside one gadget (both orientations). -/
def gadAdj : Gad → Gad → Prop
  | .ga, .gb | .gb, .ga | .gb, .gc | .gc, .gb | .gc, .gd | .gd, .gc
  | .gb, .gx | .gx, .gb | .gx, .gy | .gy, .gx | .gy, .gc | .gc, .gy => True
  | _, _ => False

instance : DecidableRel gadAdj := fun g g' => by
  unfold gadAdj; cases g <;> cases g' <;> infer_instance

/-- The oriented edges of `h(H)`. -/
def gadRel (s t : E → V) : V ⊕ (E × Gad) → V ⊕ (E × Gad) → Prop
  | .inl u, .inr (e, .ga) => s e = u
  | .inr (e, .gd), .inl v => t e = v
  | .inr (e, g), .inr (e', g') => e = e' ∧ gadAdj g g'
  | _, _ => False

/-- The graph `h(H)`. -/
def hGraph (s t : E → V) : SimpleGraph (V ⊕ (E × Gad)) :=
  SimpleGraph.fromRel (gadRel s t)

variable (s t : E → V)

theorem adj_inl_inl (u v : V) : ¬ (hGraph s t).Adj (.inl u) (.inl v) := by
  simp [hGraph, SimpleGraph.fromRel_adj, gadRel]

theorem adj_inl_inr (u : V) (e : E) (g : Gad) :
    (hGraph s t).Adj (.inl u) (.inr (e, g)) ↔ (g = .ga ∧ s e = u) ∨ (g = .gd ∧ t e = u) := by
  cases g <;> simp [hGraph, SimpleGraph.fromRel_adj, gadRel]

theorem adj_inr_inr (e e' : E) (g g' : Gad) :
    (hGraph s t).Adj (.inr (e, g)) (.inr (e', g')) ↔ e = e' ∧ gadAdj g g' := by
  constructor
  · intro h
    simp only [hGraph, SimpleGraph.fromRel_adj, gadRel] at h
    obtain ⟨_, h | h⟩ := h
    · exact h
    · obtain ⟨h1, h2⟩ := h
      exact ⟨h1.symm, by cases g <;> cases g' <;> simp_all [gadAdj]⟩
  · rintro ⟨rfl, h⟩
    cases g <;> cases g' <;>
      simp_all [hGraph, SimpleGraph.fromRel_adj, gadRel, gadAdj]

end PerfectMIS
