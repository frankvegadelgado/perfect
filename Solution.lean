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

theorem modulator_large_of_not_two_minus_eps {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X D C : Finset V) (ε : ℚ)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C)
    (hbad : (2 - ε) * (C.card : ℚ) < ((D ∪ X).card : ℚ)) :
    (1 - ε) * (C.card : ℚ) < (X.card : ℚ) := by
  exact AlmostBip.modulator_large_of_not_two_minus_eps G X D C ε hD hC hbad

theorem c0_two_minus_eps {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X D C0 C : Finset V) (ε : ℚ)
    (h0 : IsC0Certificate G X D C0) (hC : IsCover G C)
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
