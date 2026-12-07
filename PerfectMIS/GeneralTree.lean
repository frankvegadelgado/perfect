module

public import PerfectMIS.Basic

@[expose] public section

/-!
# The merge tree of depth `t` on `2^t` leaves

`IsMergeRoot G t I R` says that `R` is the root of a merge tree of depth `t` whose leaves are
`I 0, ..., I (2^t - 1)`: for `t = 0` the root is the single leaf `I 0`; for `t + 1` the root is a
maximum independent set of `A ∪ B`, where `A` is the root of a tree of depth `t` on the leaves
`I 0, ..., I (2^t - 1)` and `B` the root of a tree of depth `t` on `I (2^t), ..., I (2^(t+1) - 1)`.
-/

namespace PerfectMIS

open Finset

variable {V : Type*}

/-- `R` is the root of a merge tree of depth `t` on the leaves `I 0, ..., I (2^t - 1)`. -/
def IsMergeRoot [DecidableEq V] (G : SimpleGraph V) :
    ℕ → (ℕ → Finset V) → Finset V → Prop
  | 0, I, R => R = I 0
  | t + 1, I, R => ∃ A B : Finset V, IsMergeRoot G t I A ∧
      IsMergeRoot G t (fun i => I (i + 2 ^ t)) B ∧ IsMaxIndepIn G (A ∪ B) R

/-- A merge tree exists for every family of leaves. -/
theorem exists_mergeRoot [DecidableEq V] (G : SimpleGraph V) :
    ∀ (t : ℕ) (I : ℕ → Finset V), ∃ R, IsMergeRoot G t I R := by
  intro t
  induction t with
  | zero => intro I; exact ⟨I 0, rfl⟩
  | succ t ih =>
    intro I
    obtain ⟨A, hA⟩ := ih I
    obtain ⟨B, hB⟩ := ih (fun i => I (i + 2 ^ t))
    obtain ⟨R, hR⟩ := exists_maxIndepIn G (A ∪ B)
    exact ⟨R, A, B, hA, hB, hR⟩

/-- The root of a merge tree on independent leaves is independent. -/
theorem mergeRoot_indep [DecidableEq V] {G : SimpleGraph V} :
    ∀ (t : ℕ) (I : ℕ → Finset V), (∀ i, IsIndep G (I i)) → ∀ R,
      IsMergeRoot G t I R → IsIndep G R := by
  intro t
  induction t with
  | zero =>
    intro I hI R hR
    have : R = I 0 := hR
    rw [this]; exact hI 0
  | succ t ih =>
    intro I hI R hR
    obtain ⟨A, B, _, _, h⟩ := hR
    exact h.indep

/-- The root is at least as large as each leaf. -/
theorem mergeRoot_leaf_le [DecidableEq V] {G : SimpleGraph V} :
    ∀ (t : ℕ) (I : ℕ → Finset V), (∀ i, IsIndep G (I i)) → ∀ R,
      IsMergeRoot G t I R → ∀ i, i < 2 ^ t → (I i).card ≤ R.card := by
  intro t
  induction t with
  | zero =>
    intro I hI R hR i hi
    have hi0 : i = 0 := by simpa using hi
    have hR' : R = I 0 := hR
    subst hi0; rw [hR']
  | succ t ih =>
    intro I hI R hR i hi
    obtain ⟨A, B, hA, hB, h⟩ := hR
    have hAi := mergeRoot_indep t I hI A hA
    have hI' : ∀ j, IsIndep G ((fun i => I (i + 2 ^ t)) j) := fun j => hI _
    have hBi := mergeRoot_indep t _ hI' B hB
    have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
    by_cases hlt : i < 2 ^ t
    · exact (ih I hI A hA i hlt).trans (h.card_ge_left hAi)
    · have hj : i - 2 ^ t < 2 ^ t := by omega
      have e : I i = I ((i - 2 ^ t) + 2 ^ t) := by congr 1; omega
      rw [e]
      exact (ih _ hI' B hB (i - 2 ^ t) hj).trans (h.card_ge_right hBi)

/-- Covering bound: an independent set inside the first `m` leaves of a tree of depth `t + 1`
has at most `⌈m / 2⌉` times the size of the root. -/
theorem mergeRoot_cover [DecidableEq V] {G : SimpleGraph V} :
    ∀ (t : ℕ) (I : ℕ → Finset V), (∀ i, IsIndep G (I i)) → ∀ R,
      IsMergeRoot G (t + 1) I R → ∀ m, m ≤ 2 ^ (t + 1) → ∀ K : Finset V, IsIndep G K →
        K ⊆ (Finset.range m).biUnion I → K.card ≤ ((m + 1) / 2) * R.card := by
  intro t
  induction t with
  | zero =>
    intro I hI R hR m hm K hK hKsub
    obtain ⟨A, B, hA, hB, h⟩ := hR
    have hA' : A = I 0 := hA
    have hB' : B = I (0 + 2 ^ 0) := hB
    interval_cases m
    · have : K = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        have := hKsub hx
        simp at this
      simp [this]
    · have hsub : K ⊆ A ∪ B := by
        intro x hx
        have := hKsub hx
        simp only [Finset.mem_biUnion, Finset.mem_range] at this
        obtain ⟨i, hi, hxi⟩ := this
        have : i = 0 := by omega
        subst this
        exact Finset.mem_union_left _ (hA' ▸ hxi)
      simpa using h.maximum K hsub hK
    · have hsub : K ⊆ A ∪ B := by
        intro x hx
        have := hKsub hx
        simp only [Finset.mem_biUnion, Finset.mem_range] at this
        obtain ⟨i, hi, hxi⟩ := this
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact Finset.mem_union_left _ (hA' ▸ hxi)
        · exact Finset.mem_union_right _ (by rw [hB']; simpa using hxi)
      simpa using h.maximum K hsub hK
  | succ t ih =>
    intro I hI R hR m hm K hK hKsub
    obtain ⟨A, B, hA, hB, h⟩ := hR
    have hI' : ∀ j, IsIndep G ((fun i => I (i + 2 ^ (t + 1))) j) := fun j => hI _
    have hAi := mergeRoot_indep (t + 1) I hI A hA
    have hBi := mergeRoot_indep (t + 1) _ hI' B hB
    have hAR : A.card ≤ R.card := h.card_ge_left hAi
    have hBR : B.card ≤ R.card := h.card_ge_right hBi
    have hN : 2 ^ (t + 1 + 1) = 2 * 2 ^ (t + 1) := by ring
    set N := 2 ^ (t + 1) with hNdef
    set m1 := min m N with hm1
    set K1 : Finset V := K ∩ (Finset.range m1).biUnion I with hK1
    set K2 : Finset V := K ∩ (Finset.range (m - m1)).biUnion (fun j => I (j + N)) with hK2
    have hsub : K ⊆ K1 ∪ K2 := by
      intro x hx
      have := hKsub hx
      simp only [Finset.mem_biUnion, Finset.mem_range] at this
      obtain ⟨i, hi, hxi⟩ := this
      simp only [hK1, hK2, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion,
        Finset.mem_range]
      by_cases hiN : i < N
      · left
        exact ⟨hx, i, by omega, hxi⟩
      · right
        refine ⟨hx, i - N, by omega, ?_⟩
        have e : i - N + N = i := by omega
        rw [e]; exact hxi
    have c1 : K1.card ≤ ((m1 + 1) / 2) * A.card :=
      ih I hI A hA m1 (by omega) K1 (hK.mono Finset.inter_subset_left) Finset.inter_subset_right
    have c2 : K2.card ≤ ((m - m1 + 1) / 2) * B.card :=
      ih _ hI' B hB (m - m1) (by omega) K2 (hK.mono Finset.inter_subset_left)
        Finset.inter_subset_right
    have hu := Finset.card_union_le K1 K2
    have hKc := Finset.card_le_card hsub
    have e1 : ((m1 + 1) / 2) * A.card ≤ ((m1 + 1) / 2) * R.card :=
      Nat.mul_le_mul_left _ hAR
    have e2 : ((m - m1 + 1) / 2) * B.card ≤ ((m - m1 + 1) / 2) * R.card :=
      Nat.mul_le_mul_left _ hBR
    have harith : (m1 + 1) / 2 + (m - m1 + 1) / 2 ≤ (m + 1) / 2 := by
      have hNeven : N = 2 * 2 ^ t := by rw [hNdef]; ring
      omega
    calc K.card ≤ K1.card + K2.card := hKc.trans hu
      _ ≤ ((m1 + 1) / 2) * R.card + ((m - m1 + 1) / 2) * R.card :=
          add_le_add (c1.trans e1) (c2.trans e2)
      _ = ((m1 + 1) / 2 + (m - m1 + 1) / 2) * R.card := by ring
      _ ≤ ((m + 1) / 2) * R.card := Nat.mul_le_mul_right _ harith

end PerfectMIS
