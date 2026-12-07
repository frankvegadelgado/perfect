module

public import AlmostBip.Basic

@[expose] public section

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

end AlmostBip
