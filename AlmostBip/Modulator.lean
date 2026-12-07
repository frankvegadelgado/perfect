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

omit [DecidableEq V] in
/-- On a finite vertex type, `G - X` has a minimum vertex cover.  This is an
existence statement; when `G - X` is bipartite, Kőnig's theorem supplies the
polynomial-time algorithm for constructing such a cover. -/
theorem exists_minCoverOutside [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    ∃ D : Finset V, IsMinCoverOutside G X D := by
  classical
  have hex : ∃ n, ∃ D : Finset V, CoversOutside G X D ∧ D.card = n := by
    refine ⟨Finset.univ.card, Finset.univ, ?_, rfl⟩
    intro u v _ _ _
    exact Or.inl (mem_univ _)
  obtain ⟨D, hD, hcard⟩ := Nat.find_spec hex
  refine ⟨D, hD, ?_⟩
  intro S hS
  rw [hcard]
  exact Nat.find_min' hex ⟨S, hS, rfl⟩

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

/-- The semantic contract of Salvador's optional `c0` strategy.  The caller
supplies an odd-cycle transversal `X`; `D` is an exact cover of the residual
graph and `C0` is the returned certificate `D ∪ X`.  Bipartiteness and the
matching computation are algorithmic facts used to construct `D`, while this
definition records the contract needed by the verified approximation proof. -/
def IsC0Certificate (G : SimpleGraph V) (X D C0 : Finset V) : Prop :=
  IsMinCoverOutside G X D ∧ C0 = D ∪ X

/-- The `c0` certificate is a valid cover. -/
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

/-- The optional `c0` strategy has the certified `2 - ε` bound whenever its
supplied modulator is at most `(1 - ε)` times a reference cover. -/
theorem c0_two_minus_eps (G : SimpleGraph V) (X D C0 C : Finset V) (ε : ℚ)
    (h0 : IsC0Certificate G X D C0) (hC : IsCover G C)
    (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    (C0.card : ℚ) ≤ (2 - ε) * C.card := by
  rw [h0.2]
  exact two_minus_eps G X D C ε h0.1 hC hX

/-- A final candidate no larger than the exact `X ∪ D` certificate inherits
its `2 - ε` guarantee.  This is the route for an algorithm that keeps the
better of its heuristic cover and the cover obtained by solving `G - X`
exactly. -/
theorem two_minus_eps_of_le (G : SimpleGraph V) (X D T C : Finset V) (ε : ℚ)
    (hD : IsMinCoverOutside G X D) (_hT : IsCover G T)
    (hle : T.card ≤ (D ∪ X).card)
    (hC : IsCover G C) (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    (T.card : ℚ) ≤ (2 - ε) * C.card := by
  have hcert := two_minus_eps G X D C ε hD hC hX
  exact le_trans (by exact_mod_cast hle) hcert

/-- `T` is a valid non-increasing improvement of the cover `S`.  This captures
the contract of a local search that may replace a seed cover by a smaller one. -/
def IsNonIncreasingCover (G : SimpleGraph V) (S T : Finset V) : Prop :=
  IsCover G T ∧ T.card ≤ S.card

/-- Let a local improver run from the exact modulator certificate `D ∪ X`, and
let a final selector keep a cover no larger than that improved certificate.
Then the selected cover is a `2 - ε` approximation.  Thus `c9` may remain a
heuristic seed, provided the selector also considers this certified path. -/
theorem two_minus_eps_of_best_with_improved_certificate
    (G : SimpleGraph V) (X D I T C : Finset V) (ε : ℚ)
    (hD : IsMinCoverOutside G X D)
    (hI : IsNonIncreasingCover G (D ∪ X) I)
    (hT : IsCover G T) (hbest : T.card ≤ I.card)
    (hC : IsCover G C) (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    (T.card : ℚ) ≤ (2 - ε) * C.card := by
  exact two_minus_eps_of_le G X D T C ε hD hT
    (hbest.trans hI.2) hC hX

/-- `T` is the valid result selected from an ensemble of candidate covers.
The list may contain arbitrary heuristic candidates, including the layers of
`c9`; only the no-larger-than property is relevant to the certificate. -/
def IsEnsembleChoice (G : SimpleGraph V) (Candidates : List (Finset V)) (T : Finset V) : Prop :=
  IsCover G T ∧ ∀ S ∈ Candidates, T.card ≤ S.card

/-- If an ensemble contains the locally improved exact modulator certificate,
its selected cover has the `2 - ε` guarantee.  Hence adding further Salvador
base strategies can only improve the returned cover and cannot weaken this
bound. -/
theorem two_minus_eps_of_ensemble_choice
    (G : SimpleGraph V) (X D I T C : Finset V) (Candidates : List (Finset V)) (ε : ℚ)
    (hD : IsMinCoverOutside G X D)
    (hI : IsNonIncreasingCover G (D ∪ X) I)
    (hT : IsEnsembleChoice G Candidates T) (hmem : I ∈ Candidates)
    (hC : IsCover G C) (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    (T.card : ℚ) ≤ (2 - ε) * C.card := by
  exact two_minus_eps_of_best_with_improved_certificate G X D I T C ε hD hI
    hT.1 (hT.2 I hmem) hC hX

/-- On a finite graph, a `2 - ε` certificate exists whenever the specified
modulator is at most a `(1 - ε)` fraction of a reference cover. -/
theorem exists_two_minus_eps [Fintype V] (G : SimpleGraph V) (X C : Finset V) (ε : ℚ)
    (hC : IsCover G C) (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    ∃ D : Finset V, IsMinCoverOutside G X D ∧
      ((D ∪ X).card : ℚ) ≤ (2 - ε) * C.card := by
  obtain ⟨D, hD⟩ := exists_minCoverOutside G X
  exact ⟨D, hD, two_minus_eps G X D C ε hD hC hX⟩

end AlmostBip
