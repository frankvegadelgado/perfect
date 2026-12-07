module

public import AlmostBip.Modulator

@[expose] public section

/-!
# Covers of `G - X` that are not minimum

`IsMatchingOutside G X M`: `M` is a matching of `G - X`.  The size of such a matching is a lower
bound on `|C \ X|` for every vertex cover `C` of `G` (`matching_le_cover`).  If a cover `D` of
`G - X` has at most `ρ |M|` vertices, then `D ∪ X` has at most `ρ |C| + |X|` vertices
(`certified_ratio`), and at most `(ρ + 1 - ε) |C|` vertices when `|X| ≤ (1 - ε) |C|`
(`certified_two_minus_eps`).  The same holds for the output of `c0` (`c0_output_certified`).

If a matching has no augmenting path with at most `2k - 1` edges, the layered covers `D j`
of Kőnig's construction cut at the levels `j = 1, …, k` have `|D j| ≤ |M| + |B j|`, where the
layers `B j` are disjoint sets of matched vertices.  Some layer has at most `|M| / k` vertices, so
a cover of `G - X` with at most `(1 + 1/k) |M|` vertices exists, and `D j ∪ X` has at most
`(2 + 1/k - ε) |C|` vertices (`truncated_ratio`).
-/

namespace AlmostBip

open Finset

variable {V : Type*} [DecidableEq V]

/-- `M` is a matching of `G - X`: pairs of adjacent vertices outside `X`, pairwise disjoint. -/
def IsMatchingOutside (G : SimpleGraph V) (X : Finset V) (M : Finset (V × V)) : Prop :=
  (∀ p ∈ M, G.Adj p.1 p.2 ∧ p.1 ∉ X ∧ p.2 ∉ X) ∧
  ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- A matching of `G - X` has at most `|C \ X|` edges, for every vertex cover `C` of `G`. -/
theorem matching_le_cover (G : SimpleGraph V) (X C : Finset V) (M : Finset (V × V))
    (hM : IsMatchingOutside G X M) (hC : IsCover G C) : M.card ≤ (C \ X).card := by
  classical
  let f : V × V → V := fun p => if p.1 ∈ C then p.1 else p.2
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    have hp' : p ∈ M := hp
    obtain ⟨hadj, h1, h2⟩ := hM.1 p hp'
    show f p ∈ C \ X
    by_cases hc : p.1 ∈ C
    · simp only [f, hc, ↓reduceIte]
      exact mem_sdiff.2 ⟨hc, h1⟩
    · simp only [f, hc, ↓reduceIte]
      rcases hC p.1 p.2 hadj with h | h
      · exact absurd h hc
      · exact mem_sdiff.2 ⟨h, h2⟩
  · intro p hp q hq hpq
    have hp' : p ∈ M := hp
    have hq' : q ∈ M := hq
    by_contra hne
    obtain ⟨d1, d2, d3, d4⟩ := hM.2 p hp' q hq' hne
    have h : f p = f q := hpq
    simp only [f] at h
    split_ifs at h
    · exact d1 h
    · exact d2 h
    · exact d3 h
    · exact d4 h

/-- A cover `D` of `G - X` with at most `ρ |M|` vertices, for a matching `M` of `G - X`, gives a cover
`D ∪ X` of `G` with at most `ρ |C| + |X|` vertices, for every vertex cover `C` of `G`. -/
theorem certified_ratio (G : SimpleGraph V) (X D C : Finset V) (M : Finset (V × V)) (ρ : ℚ)
    (hρ : 0 ≤ ρ) (hM : IsMatchingOutside G X M) (hDM : (D.card : ℚ) ≤ ρ * M.card)
    (hC : IsCover G C) :
    (((D ∪ X).card : ℕ) : ℚ) ≤ ρ * C.card + X.card := by
  have h1 : (M.card : ℚ) ≤ C.card := by
    exact_mod_cast le_trans (matching_le_cover G X C M hM hC) (card_le_card sdiff_subset)
  have h2 : (((D ∪ X).card : ℕ) : ℚ) ≤ D.card + X.card := by
    exact_mod_cast card_union_le D X
  have h3 := mul_le_mul_of_nonneg_left h1 hρ
  linarith

/-- The `2 - ε` form of `certified_ratio`: `|D ∪ X| ≤ (ρ + 1 - ε) |C|` when `|X| ≤ (1 - ε) |C|`. -/
theorem certified_two_minus_eps (G : SimpleGraph V) (X D C : Finset V) (M : Finset (V × V))
    (ρ ε : ℚ) (hρ : 0 ≤ ρ) (hM : IsMatchingOutside G X M)
    (hDM : (D.card : ℚ) ≤ ρ * M.card) (hC : IsCover G C)
    (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    (((D ∪ X).card : ℕ) : ℚ) ≤ (ρ + 1 - ε) * C.card := by
  have h := certified_ratio G X D C M ρ hρ hM hDM hC
  linarith

/-- The output of `c0` with a cover `D` of `G - X` of at most `ρ |M|` vertices, for a matching `M` of
`G - X`, has at most `ρ |C| + |X|` vertices. -/
theorem c0_output_certified (G : SimpleGraph V) (X D C0 C : Finset V) (M : Finset (V × V))
    (ρ : ℚ) (hρ : 0 ≤ ρ) (h0 : IsC0Output G X D C0) (hM : IsMatchingOutside G X M)
    (hDM : (D.card : ℚ) ≤ ρ * M.card) (hC : IsCover G C) :
    (C0.card : ℚ) ≤ ρ * C.card + X.card := by
  rw [h0.2]
  exact certified_ratio G X D C M ρ hρ hM hDM hC

omit [DecidableEq V] in
/-- Among `k` layers whose sizes add up to at most `m`, one has at most `m / k` vertices. -/
theorem exists_small_layer {k m : ℕ} (hk : 0 < k) (B : ℕ → Finset V)
    (hsum : ∑ j ∈ Icc 1 k, (B j).card ≤ m) :
    ∃ j ∈ Icc 1 k, k * (B j).card ≤ m := by
  by_contra h
  push Not at h
  have hne : (Icc 1 k).Nonempty := ⟨1, mem_Icc.2 ⟨le_refl 1, hk⟩⟩
  have hlt : ∑ j ∈ Icc 1 k, m < ∑ j ∈ Icc 1 k, k * (B j).card :=
    Finset.sum_lt_sum_of_nonempty hne (fun j hj => h j hj)
  have h1 : ∑ j ∈ Icc 1 k, m = k * m := by simp
  have h2 : ∑ j ∈ Icc 1 k, k * (B j).card = k * ∑ j ∈ Icc 1 k, (B j).card := by
    rw [Finset.mul_sum]
  rw [h1, h2] at hlt
  have := Nat.lt_of_mul_lt_mul_left hlt
  omega

/-- Truncated Kőnig covers.  If the covers `D j` of `G - X` have `|D j| ≤ |M| + |B j|` for
`j = 1, …, k`, where the layers `B j` have at most `|M|` vertices in total, then some `D j` satisfies
`|D j ∪ X| ≤ (2 + 1/k - ε) |C|` for every vertex cover `C` of `G` with `|X| ≤ (1 - ε) |C|`. -/
theorem truncated_ratio (G : SimpleGraph V) (X C : Finset V) (M : Finset (V × V)) (k : ℕ)
    (hk : 0 < k) (D B : ℕ → Finset V) (ε : ℚ) (hM : IsMatchingOutside G X M)
    (hcov : ∀ j ∈ Icc 1 k, CoversOutside G X (D j))
    (hsize : ∀ j ∈ Icc 1 k, (D j).card ≤ M.card + (B j).card)
    (hsum : ∑ j ∈ Icc 1 k, (B j).card ≤ M.card) (hC : IsCover G C)
    (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    ∃ j ∈ Icc 1 k, CoversOutside G X (D j) ∧
      (((D j ∪ X).card : ℕ) : ℚ) ≤ (1 + 1 / (k : ℚ) + 1 - ε) * C.card := by
  obtain ⟨j, hj, hB⟩ := exists_small_layer hk B hsum
  refine ⟨j, hj, hcov j hj, ?_⟩
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have h1 : k * (D j).card ≤ (k + 1) * M.card := by
    calc k * (D j).card ≤ k * (M.card + (B j).card) := Nat.mul_le_mul_left k (hsize j hj)
      _ = k * M.card + k * (B j).card := mul_add _ _ _
      _ ≤ k * M.card + M.card := Nat.add_le_add_left hB _
      _ = (k + 1) * M.card := by ring
  have h2 : ((k : ℚ)) * (D j).card ≤ ((k : ℚ) + 1) * M.card := by exact_mod_cast h1
  have h3 : ((D j).card : ℚ) ≤ (1 + 1 / (k : ℚ)) * M.card := by
    have h4 : (1 + 1 / (k : ℚ)) * M.card = ((k : ℚ) + 1) * M.card / k := by
      field_simp
    rw [h4, le_div_iff₀ hk']
    linarith
  have hρ : (0 : ℚ) ≤ 1 + 1 / (k : ℚ) := by positivity
  exact certified_two_minus_eps G X (D j) C M (1 + 1 / (k : ℚ)) ε hρ hM h3 hC hX

end AlmostBip
