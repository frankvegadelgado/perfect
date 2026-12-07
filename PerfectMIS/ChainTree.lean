module

public import PerfectMIS.DeltaGeneral

@[expose] public section

/-!
# The sequential merge

`IsChainRoot G k I R` says that `R` is obtained by merging the leaves one after the other:
`J_0 = I 0` and `J_{j+1}` is a maximum independent set of `J_j ∪ I (j + 1)`; then `R = J_k`.
Every union has the form (independent set) ∪ (independent set), so it induces a bipartite graph.
For the colour classes of a proper colouring with `d + 2` colours, the root `R` is independent,
`|V| ≤ (d + 2) |R|` and `|K| ≤ (d + 1) |R|` for every independent set `K`.
-/

namespace PerfectMIS

open Finset

variable {V : Type*}

/-- `R` is the result of merging `I 0, I 1, ..., I k` one after the other. -/
def IsChainRoot [DecidableEq V] (G : SimpleGraph V) : ℕ → (ℕ → Finset V) → Finset V → Prop
  | 0, I, R => R = I 0
  | k + 1, I, R => ∃ A : Finset V, IsChainRoot G k I A ∧ IsMaxIndepIn G (A ∪ I (k + 1)) R

theorem exists_chainRoot [DecidableEq V] (G : SimpleGraph V) :
    ∀ (k : ℕ) (I : ℕ → Finset V), ∃ R, IsChainRoot G k I R := by
  intro k
  induction k with
  | zero => intro I; exact ⟨I 0, rfl⟩
  | succ k ih =>
    intro I
    obtain ⟨A, hA⟩ := ih I
    obtain ⟨R, hR⟩ := exists_maxIndepIn G (A ∪ I (k + 1))
    exact ⟨R, A, hA, hR⟩

theorem chainRoot_indep [DecidableEq V] {G : SimpleGraph V} :
    ∀ (k : ℕ) (I : ℕ → Finset V), (∀ i, IsIndep G (I i)) → ∀ R,
      IsChainRoot G k I R → IsIndep G R := by
  intro k
  cases k with
  | zero =>
    intro I hI R hR
    have : R = I 0 := hR
    rw [this]; exact hI 0
  | succ k =>
    intro I hI R hR
    obtain ⟨A, _, h⟩ := hR
    exact h.indep

/-- The root is at least as large as every leaf that was merged. -/
theorem chainRoot_leaf_le [DecidableEq V] {G : SimpleGraph V} :
    ∀ (k : ℕ) (I : ℕ → Finset V), (∀ i, IsIndep G (I i)) → ∀ R,
      IsChainRoot G k I R → ∀ i, i ≤ k → (I i).card ≤ R.card := by
  intro k
  induction k with
  | zero =>
    intro I hI R hR i hi
    have hi0 : i = 0 := by omega
    have hR' : R = I 0 := hR
    subst hi0; rw [hR']
  | succ k ih =>
    intro I hI R hR i hi
    obtain ⟨A, hA, h⟩ := hR
    have hAi := chainRoot_indep k I hI A hA
    by_cases hik : i ≤ k
    · exact (ih I hI A hA i hik).trans (h.card_ge_left hAi)
    · have : i = k + 1 := by omega
      subst this
      exact h.card_ge_right (hI _)

/-- Covering bound: an independent set inside the first `k + 2` leaves has at most `k + 1` times
the size of the root. -/
theorem chainRoot_cover [DecidableEq V] {G : SimpleGraph V} :
    ∀ (k : ℕ) (I : ℕ → Finset V), (∀ i, IsIndep G (I i)) → ∀ R,
      IsChainRoot G (k + 1) I R → ∀ K : Finset V, IsIndep G K →
        K ⊆ (Finset.range (k + 2)).biUnion I → K.card ≤ (k + 1) * R.card := by
  intro k
  induction k with
  | zero =>
    intro I hI R hR K hK hsub
    obtain ⟨A, hA, h⟩ := hR
    have hA' : A = I 0 := hA
    have hsub' : K ⊆ A ∪ I 1 := by
      intro x hx
      have := hsub hx
      simp only [Finset.mem_biUnion, Finset.mem_range] at this
      obtain ⟨i, hi, hxi⟩ := this
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact Finset.mem_union_left _ (hA' ▸ hxi)
      · exact Finset.mem_union_right _ hxi
    simpa using h.maximum K hsub' hK
  | succ k ih =>
    intro I hI R hR K hK hsub
    obtain ⟨A, hA, h⟩ := hR
    have hAi := chainRoot_indep (k + 1) I hI A hA
    have hAR : A.card ≤ R.card := h.card_ge_left hAi
    set K1 : Finset V := K ∩ (Finset.range (k + 2)).biUnion I with hK1
    set K2 : Finset V := K ∩ I (k + 2) with hK2
    have hsub2 : K ⊆ K1 ∪ K2 := by
      intro x hx
      have := hsub hx
      simp only [Finset.mem_biUnion, Finset.mem_range] at this
      obtain ⟨i, hi, hxi⟩ := this
      simp only [hK1, hK2, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion,
        Finset.mem_range]
      by_cases hik : i < k + 2
      · exact Or.inl ⟨hx, i, hik, hxi⟩
      · have : i = k + 2 := by omega
        subst this
        exact Or.inr ⟨hx, hxi⟩
    have c1 : K1.card ≤ (k + 1) * A.card :=
      ih I hI A hA K1 (hK.mono Finset.inter_subset_left) Finset.inter_subset_right
    have c2 : K2.card ≤ R.card :=
      h.maximum K2 (fun x hx => Finset.mem_union_right _ (Finset.mem_inter.mp hx).2)
        (hK.mono Finset.inter_subset_left)
    have hu := Finset.card_union_le K1 K2
    have hKc := Finset.card_le_card hsub2
    have e1 : (k + 1) * A.card ≤ (k + 1) * R.card := Nat.mul_le_mul_left _ hAR
    calc K.card ≤ K1.card + K2.card := hKc.trans hu
      _ ≤ (k + 1) * R.card + R.card := add_le_add (c1.trans e1) c2
      _ = (k + 1 + 1) * R.card := by ring

/-- Sequential merge of the colour classes of a proper `d + 2`-colouring. -/
theorem chain_of_coloring [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (c : V → Fin (d + 2)) (hc : IsProper G c) (R : Finset V)
    (hR : IsChainRoot G (d + 1) (leaves c) R) :
    IsIndep G R ∧ Fintype.card V ≤ (d + 2) * R.card ∧
      ∀ K : Finset V, IsIndep G K → K.card ≤ (d + 1) * R.card := by
  have hI := leaves_indep hc
  refine ⟨chainRoot_indep (d + 1) (leaves c) hI R hR, ?_, ?_⟩
  · rw [card_eq_sum_colorClass c]
    calc ∑ i : Fin (d + 2), (colorClass c i).card ≤ ∑ _i : Fin (d + 2), R.card := by
          apply Finset.sum_le_sum
          intro i _
          have := chainRoot_leaf_le (d + 1) (leaves c) hI R hR i.val (by omega)
          simpa [leaves, i.isLt] using this
      _ = (d + 2) * R.card := by simp
  · intro K hK
    exact chainRoot_cover d (leaves c) hI R hR K hK fun x _ => by
      have := leaves_cover c x
      simpa using this

/-- Maximum degree at most `d + 1`: a proper `(d + 2)`-colouring exists, the sequential merge of
its classes exists, and its root `R` is independent with `|V| ≤ (d + 2) |R|` and
`|K| ≤ (d + 1) |R|` for every independent set `K`. -/
theorem delta_chain [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hdeg : ∀ v, G.degree v ≤ d + 1) :
    ∃ c : V → Fin (d + 2), IsProper G c ∧ ∃ R : Finset V,
      IsChainRoot G (d + 1) (leaves c) R ∧ IsIndep G R ∧
        Fintype.card V ≤ (d + 2) * R.card ∧
          ∀ K : Finset V, IsIndep G K → K.card ≤ (d + 1) * R.card := by
  obtain ⟨c, hc⟩ := exists_proper_coloring G (d + 1) hdeg
  obtain ⟨R, hR⟩ := exists_chainRoot G (d + 1) (leaves c)
  obtain ⟨h1, h2, h3⟩ := chain_of_coloring G d c hc R hR
  exact ⟨c, hc, R, hR, h1, h2, h3⟩

end PerfectMIS
