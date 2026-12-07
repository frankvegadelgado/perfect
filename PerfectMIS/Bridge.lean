module

public import PerfectMIS.Reduction

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The reduction for a simple graph

For a simple graph `H`, the edge system has one edge for every element of `H.edgeSet`, oriented
by a choice of ends. The vertex covers of the edge system are the vertex covers of `H`, and
every vertex lies on an edge exactly when `H` has no isolated vertex.
-/

namespace PerfectMIS

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

theorem exists_ends (e : Sym2 V) : ∃ p : V × V, s(p.1, p.2) = e :=
  Sym2.inductionOn e (fun x y => ⟨(x, y), rfl⟩)

/-- A choice of ordered ends of an unordered edge. -/
noncomputable def ends (e : Sym2 V) : V × V := Classical.choose (exists_ends e)

theorem ends_spec (e : Sym2 V) : s((ends e).1, (ends e).2) = e :=
  Classical.choose_spec (exists_ends e)

/-- First end of an edge of `H`. -/
noncomputable def src (e : H.edgeSet) : V := (ends e.1).1

/-- Second end of an edge of `H`. -/
noncomputable def tgt (e : H.edgeSet) : V := (ends e.1).2

/-- The graph `h(H)` of the reduction. -/
noncomputable def hOf : SimpleGraph (V ⊕ (H.edgeSet × Gad)) := hGraph (src H) (tgt H)

theorem adj_src_tgt (e : H.edgeSet) : H.Adj (src H e) (tgt H e) := by
  have h := e.2
  rw [← ends_spec e.1] at h
  exact h

theorem ends_eq (x y : V) (hxy : H.Adj x y) :
    (src H ⟨s(x, y), hxy⟩ = x ∧ tgt H ⟨s(x, y), hxy⟩ = y) ∨
      (src H ⟨s(x, y), hxy⟩ = y ∧ tgt H ⟨s(x, y), hxy⟩ = x) := by
  have h := ends_spec (s(x, y))
  exact Sym2.eq_iff.mp h

theorem isCover_iff (C : Finset V) : IsCover (src H) (tgt H) C ↔ IsVertexCover H C := by
  constructor
  · intro hc x y hxy
    rcases ends_eq H x y hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hc ⟨s(x, y), hxy⟩
      rw [h1, h2] at this
      exact this
    · have := hc ⟨s(x, y), hxy⟩
      rw [h1, h2] at this
      exact this.symm
  · intro h e
    exact h _ _ (adj_src_tgt H e)

theorem noIsolated_iff :
    (∀ v, ∃ e : H.edgeSet, src H e = v ∨ tgt H e = v) ↔ ∀ v, ∃ w, H.Adj v w := by
  constructor
  · intro h v
    obtain ⟨e, he | he⟩ := h v
    · exact ⟨tgt H e, he ▸ adj_src_tgt H e⟩
    · exact ⟨src H e, he ▸ (adj_src_tgt H e).symm⟩
  · intro h v
    obtain ⟨w, hw⟩ := h v
    rcases ends_eq H v w hw with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨⟨s(v, w), hw⟩, Or.inl h1⟩
    · exact ⟨⟨s(v, w), hw⟩, Or.inr h2⟩

theorem card_edgeSet : Fintype.card H.edgeSet = H.edgeFinset.card := by
  simp [SimpleGraph.edgeFinset, Set.toFinset_card]

/-- The complement of an independent vertex cover is an independent dominating
set when the graph has no isolated vertices. -/
theorem complement_ids_of_indep_cover {C : Finset V} (hC : IsVertexCover H C)
    (hI : IsIndep H C) (hno : ∀ v, ∃ w, H.Adj v w) :
    IsIDS H (Finset.univ \ C) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    have hxC : x ∉ C := by simpa using hx
    have hyC : y ∉ C := by simpa using hy
    rcases hC x y hxy with hxc | hyc
    · exact hxC hxc
    · exact hyC hyc
  · intro v hv
    have hvC : v ∈ C := by
      by_contra hvC
      exact hv (by simp [hvC])
    obtain ⟨w, hw⟩ := hno v
    have hwC : w ∉ C := by
      intro hwC
      exact hI v hvC w hwC hw
    exact ⟨w, by simp [hwC], hw⟩

/-- If decoding an IDS yields an independent cover, the complement of that
cover is an IDS of the host graph. -/
theorem vc_complement_ids_of_decoded_indep {D : Finset (V ⊕ (H.edgeSet × Gad))}
    (hD : IsIDS (hOf H) D) (hI : IsIndep H (decode (src H) (tgt H) D))
    (hno : ∀ v, ∃ w, H.Adj v w) :
    IsIDS H (Finset.univ \ decode (src H) (tgt H) D) :=
  complement_ids_of_indep_cover H (vc_decode H hD).1 hI hno

/-- Identity `i(h(H)) = τ(H) + 2 |E(H)|` for a graph without isolated vertices. -/
theorem vc_ids_identity {C₀ : Finset V} {D₀ : Finset (V ⊕ (H.edgeSet × Gad))}
    (hC₀ : IsVertexCover H C₀) (hCmin : ∀ T : Finset V, IsVertexCover H T → C₀.card ≤ T.card)
    (hD₀ : IsIDS (hOf H) D₀)
    (hDmin : ∀ D : Finset (V ⊕ (H.edgeSet × Gad)), IsIDS (hOf H) D → D₀.card ≤ D.card)
    (hno : ∀ v, ∃ w, H.Adj v w) :
    D₀.card = C₀.card + 2 * H.edgeFinset.card := by
  rw [← card_edgeSet]
  exact ids_card_eq (src H) (tgt H) ((isCover_iff H C₀).2 hC₀)
    (fun T hT => hCmin T ((isCover_iff H T).1 hT)) hD₀ hDmin ((noIsolated_iff H).2 hno)

/-- Every vertex cover `C` of `H` gives an independent dominating set of `h(H)` with
`|C| + 2 |E(H)|` vertices, when `H` has no isolated vertex. -/
theorem vc_exists_ids {C : Finset V} (hC : IsVertexCover H C) (hno : ∀ v, ∃ w, H.Adj v w) :
    ∃ D : Finset (V ⊕ (H.edgeSet × Gad)), IsIDS (hOf H) D ∧
      D.card = C.card + 2 * H.edgeFinset.card := by
  rw [← card_edgeSet]
  obtain ⟨h1, h2⟩ := exists_ids_of_cover (src H) (tgt H) ((isCover_iff H C).2 hC)
    ((noIsolated_iff H).2 hno)
  exact ⟨_, h1, h2⟩

/-- Every independent dominating set `D` of `h(H)` decodes to a vertex cover `C_D` of `H`
with `|C_D| + 2 |E(H)| ≤ |D|`. -/
theorem vc_decode {D : Finset (V ⊕ (H.edgeSet × Gad))} (hD : IsIDS (hOf H) D) :
    IsVertexCover H (decode (src H) (tgt H) D) ∧
      (decode (src H) (tgt H) D).card + 2 * H.edgeFinset.card ≤ D.card := by
  rw [← card_edgeSet]
  exact ⟨(isCover_iff H _).1 (decode_cover (src H) (tgt H) D), decode_card (src H) (tgt H) hD⟩

/-- A bound `|D| ≤ i(h(H)) + (1 - θ) τ(H)` gives a vertex cover of size at most `(2 - θ) τ(H)`. -/
theorem vc_decode_ratio {C₀ : Finset V} {D₀ D : Finset (V ⊕ (H.edgeSet × Gad))}
    (hC₀ : IsVertexCover H C₀) (hCmin : ∀ T : Finset V, IsVertexCover H T → C₀.card ≤ T.card)
    (hD₀ : IsIDS (hOf H) D₀)
    (hDmin : ∀ D' : Finset (V ⊕ (H.edgeSet × Gad)), IsIDS (hOf H) D' → D₀.card ≤ D'.card)
    (hno : ∀ v, ∃ w, H.Adj v w) (hD : IsIDS (hOf H) D) (θ : ℝ)
    (hbound : (D.card : ℝ) ≤ D₀.card + (1 - θ) * C₀.card) :
    IsVertexCover H (decode (src H) (tgt H) D) ∧
      ((decode (src H) (tgt H) D).card : ℝ) ≤ (2 - θ) * C₀.card := by
  obtain ⟨h1, h2⟩ := decode_ratio (src H) (tgt H) ((isCover_iff H C₀).2 hC₀)
    (fun T hT => hCmin T ((isCover_iff H T).1 hT)) hD₀ hDmin ((noIsolated_iff H).2 hno) hD θ hbound
  exact ⟨(isCover_iff H _).1 h1, h2⟩

/-- A strict vertex-cover bound lifts to the corresponding additive bound for
independent domination on the gadget graph. -/
theorem vc_lift_ratio {C₀ C : Finset V} {D₀ : Finset (V ⊕ (H.edgeSet × Gad))}
    (hC₀ : IsVertexCover H C₀) (hCmin : ∀ T : Finset V, IsVertexCover H T → C₀.card ≤ T.card)
    (hD₀ : IsIDS (hOf H) D₀)
    (hDmin : ∀ D : Finset (V ⊕ (H.edgeSet × Gad)), IsIDS (hOf H) D → D₀.card ≤ D.card)
    (hno : ∀ v, ∃ w, H.Adj v w) (hC : IsVertexCover H C) (ε : ℝ)
    (hbound : (C.card : ℝ) ≤ (2 - ε) * C₀.card) :
    IsIDS (hOf H) (dset (src H) (tgt H) C) ∧
      ((dset (src H) (tgt H) C).card : ℝ) ≤ D₀.card + (1 - ε) * C₀.card := by
  exact lift_ratio (src H) (tgt H) ((isCover_iff H C₀).2 hC₀)
    (fun T hT => hCmin T ((isCover_iff H T).1 hT)) hD₀ hDmin ((noIsolated_iff H).2 hno)
    ((isCover_iff H C).2 hC) ε hbound

/-- An exact minimum vertex cover of `H` lifts to an exact minimum independent
dominating set of `hOf H`. -/
theorem vc_lift_optimal {C₀ : Finset V} {D₀ : Finset (V ⊕ (H.edgeSet × Gad))}
    (hC₀ : IsVertexCover H C₀) (hCmin : ∀ T : Finset V, IsVertexCover H T → C₀.card ≤ T.card)
    (hD₀ : IsIDS (hOf H) D₀)
    (hDmin : ∀ D : Finset (V ⊕ (H.edgeSet × Gad)), IsIDS (hOf H) D → D₀.card ≤ D.card)
    (hno : ∀ v, ∃ w, H.Adj v w) :
    IsIDS (hOf H) (dset (src H) (tgt H) C₀) ∧ (dset (src H) (tgt H) C₀).card = D₀.card := by
  exact lift_optimal (src H) (tgt H) ((isCover_iff H C₀).2 hC₀)
    (fun T hT => hCmin T ((isCover_iff H T).1 hT)) hD₀ hDmin ((noIsolated_iff H).2 hno)

/-- The `2 - ε` vertex-cover consequence of the gadget reduction.

This is `vc_decode_ratio` with the approximation slack named `ε`. It applies to
the output of any algorithm once that output is an independent dominating set
and satisfies the displayed additive bound; it does not assume or formalize a
particular implementation of an algorithm. -/
theorem vc_decode_two_sub_epsilon {C₀ : Finset V} {D₀ D : Finset (V ⊕ (H.edgeSet × Gad))}
    (hC₀ : IsVertexCover H C₀) (hCmin : ∀ T : Finset V, IsVertexCover H T → C₀.card ≤ T.card)
    (hD₀ : IsIDS (hOf H) D₀)
    (hDmin : ∀ D' : Finset (V ⊕ (H.edgeSet × Gad)), IsIDS (hOf H) D' → D₀.card ≤ D'.card)
    (hno : ∀ v, ∃ w, H.Adj v w) (hD : IsIDS (hOf H) D) (ε : ℝ)
    (hbound : (D.card : ℝ) ≤ D₀.card + (1 - ε) * C₀.card) :
    IsVertexCover H (decode (src H) (tgt H) D) ∧
      ((decode (src H) (tgt H) D).card : ℝ) ≤ (2 - ε) * C₀.card :=
  vc_decode_ratio H hC₀ hCmin hD₀ hDmin hno hD ε hbound

end PerfectMIS
