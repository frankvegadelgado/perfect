module

public import AlmostBip

public section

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

end AlmostBip.Public
