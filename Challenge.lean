module

public import Mathlib
public import AlmostBip.Structure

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

theorem c0_output_cover {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X D C0 : Finset V)
    (h0 : IsC0Output G X D C0) : IsCover G C0 := by
  exact AlmostBip.c0_output_cover G X D C0 h0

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

theorem certified_two_minus_eps {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (X D C : Finset V) (M : Finset (V × V)) (ρ ε : ℚ) (hρ : 0 ≤ ρ)
    (hM : IsMatchingOutside G X M) (hDM : (D.card : ℚ) ≤ ρ * M.card) (hC : IsCover G C)
    (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    (((D ∪ X).card : ℕ) : ℚ) ≤ (ρ + 1 - ε) * C.card := by
  exact AlmostBip.certified_two_minus_eps G X D C M ρ ε hρ hM hDM hC hX

theorem c0_output_certified {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (X D C0 C : Finset V) (M : Finset (V × V)) (ρ : ℚ) (hρ : 0 ≤ ρ)
    (h0 : IsC0Output G X D C0) (hM : IsMatchingOutside G X M)
    (hDM : (D.card : ℚ) ≤ ρ * M.card) (hC : IsCover G C) :
    (C0.card : ℚ) ≤ ρ * C.card + X.card := by
  exact AlmostBip.c0_output_certified G X D C0 C M ρ hρ h0 hM hDM hC

theorem truncated_ratio {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X C : Finset V)
    (M : Finset (V × V)) (k : ℕ) (hk : 0 < k) (D B : ℕ → Finset V) (ε : ℚ)
    (hM : IsMatchingOutside G X M)
    (hcov : ∀ j ∈ Finset.Icc 1 k, CoversOutside G X (D j))
    (hsize : ∀ j ∈ Finset.Icc 1 k, (D j).card ≤ M.card + (B j).card)
    (hsum : ∑ j ∈ Finset.Icc 1 k, (B j).card ≤ M.card) (hC : IsCover G C)
    (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    ∃ j ∈ Finset.Icc 1 k, CoversOutside G X (D j) ∧
      (((D j ∪ X).card : ℕ) : ℚ) ≤ (1 + 1 / (k : ℚ) + 1 - ε) * C.card := by
  exact AlmostBip.truncated_ratio G X C M k hk D B ε hM hcov hsize hsum hC hX

theorem c9_capped {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (B0 : Finset (V × V)) (Rest : List (Finset (V × V))) {T C : Finset V} (ρ : ℚ)
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hcont : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0)
    (hrun : Run (IsCappedCoverPairs ρ) ∅ (B0 :: Rest) T) (hC : IsCover G C) :
    (T.card : ℚ) ≤ ρ * (C.card + (Rest.length : ℚ) * X.card) := by
  exact AlmostBip.c9_capped G X B0 Rest ρ hB0 hRest hcont hrun hC

theorem seeded_layer0 {V : Type*} (G : SimpleGraph V) (X : Finset V) (c : V → Bool)
    (r : V → V) (d : V → ℕ) (χ : V → Bool) (B0 : Finset (V × V))
    (hB0 : ∀ p, p ∈ B0 ↔ G.Adj p.1 p.2 ∧ χ p.1 ≠ χ p.2)
    (hχ : ∀ v, v ∉ X → χ v = decide (d v % 2 = 1))
    (hc : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → c u ≠ c v)
    (hroot : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → r u = r v)
    (hd0 : ∀ v, v ∉ X → d v = 0 → v = r v)
    (hpar : ∀ v, v ∉ X → d v ≠ 0 → ∃ u, u ∉ X ∧ G.Adj u v ∧ d u + 1 = d v ∧ r u = r v) :
    IsLayer G B0 ∧ ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0 := by
  exact AlmostBip.seeded_layer0 G X c r d χ B0 hB0 hχ hc hroot hd0 hpar

theorem fan_defect {V : Type*} (G : SimpleGraph V) (v : ℕ → V) (n : ℕ) (χ : V → Bool)
    (B0 : Finset (V × V)) (hinj : Function.Injective v)
    (_hpath : ∀ i, i + 1 < n → G.Adj (v i) (v (i + 1)))
    (hχ : ∀ i, i < n → χ (v i) = true)
    (hB0 : ∀ p, p ∈ B0 ↔ G.Adj p.1 p.2 ∧ χ p.1 ≠ χ p.2) :
    (∀ i, i + 1 < n → (v i, v (i + 1)) ∉ B0 ∧ (v (i + 1), v i) ∉ B0) ∧
    ∀ W : Finset V, (∀ i, i + 1 < n → v i ∈ W ∨ v (i + 1) ∈ W) → n / 2 ≤ W.card := by
  exact AlmostBip.fan_defect G v n χ B0 hinj _hpath hχ hB0

theorem core_optimal_improves {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (R T S : Finset V) (hS : IsCoreOptimal G R T S) (v : V) (hv : v ∈ T) (hvR : v ∉ R)
    (hN : ∀ u, G.Adj v u → u ∈ T) (hT : IsCover G T) : S.card + 1 ≤ T.card := by
  exact AlmostBip.core_optimal_improves G R T S hS v hv hvR hN hT

end AlmostBip.Public
