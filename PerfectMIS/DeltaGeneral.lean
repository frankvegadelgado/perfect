module

public import PerfectMIS.GeneralTree
public import PerfectMIS.Coloring
public import PerfectMIS.Delta7

@[expose] public section

/-!
# Arbitrary maximum degree `D`: `D + 1` color classes and a tree of depth `⌈log₂ (D + 1)⌉`

For a graph of maximum degree at most `D`, the greedy colouring uses `D + 1` colours. Their classes
are the leaves of a merge tree of depth `t + 1`, where `D + 1 ≤ 2^(t + 1)`, padded with empty
leaves. The root `R` is independent, `|V| ≤ (D + 1) |R|`, and `|K| ≤ ⌊(D + 2) / 2⌋ |R|` for every
independent set `K`. Any ordering of the classes is a proper colouring composed with a permutation
of the colours, so the guarantee holds for every ordering.
-/

namespace PerfectMIS

open Finset

variable {V : Type*}

/-- The leaves: the colour classes in the order of their colours, then empty sets. -/
def leaves [Fintype V] [DecidableEq V] {k : ℕ} (c : V → Fin k) (i : ℕ) : Finset V :=
  if h : i < k then colorClass c ⟨i, h⟩ else ∅

theorem leaves_indep [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    (hc : IsProper G c) (i : ℕ) : IsIndep G (leaves c i) := by
  unfold leaves
  split_ifs with h
  · exact colorClass_indep G hc ⟨i, h⟩
  · exact isIndep_empty G

theorem leaves_cover [Fintype V] [DecidableEq V] {k : ℕ} (c : V → Fin k) (v : V) :
    v ∈ (Finset.range k).biUnion (leaves c) := by
  refine Finset.mem_biUnion.mpr ⟨(c v).val, Finset.mem_range.mpr (c v).isLt, ?_⟩
  have h := mem_colorClass c v
  simpa [leaves, (c v).isLt] using h

/-- Guarantees of the merge tree on the classes of a proper `k`-colouring when `k ≤ 2^(t+1)`. -/
theorem tree_general [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ} (c : V → Fin k)
    (hc : IsProper G c) (t : ℕ) (hk : k ≤ 2 ^ (t + 1)) (R : Finset V)
    (hR : IsMergeRoot G (t + 1) (leaves c) R) :
    IsIndep G R ∧ Fintype.card V ≤ k * R.card ∧
      ∀ K : Finset V, IsIndep G K → K.card ≤ ((k + 1) / 2) * R.card := by
  have hI := leaves_indep hc
  refine ⟨mergeRoot_indep (t + 1) (leaves c) hI R hR, ?_, ?_⟩
  · rw [card_eq_sum_colorClass c]
    calc ∑ i : Fin k, (colorClass c i).card ≤ ∑ _i : Fin k, R.card := by
          apply Finset.sum_le_sum
          intro i _
          have := mergeRoot_leaf_le (t + 1) (leaves c) hI R hR i.val (by omega)
          simpa [leaves, i.isLt] using this
      _ = k * R.card := by simp
  · intro K hK
    exact mergeRoot_cover t (leaves c) hI R hR k hk K hK fun x _ => leaves_cover c x

/-- Maximum degree at most `D`: with `D + 1 ≤ 2^(t+1)`, a proper `(D+1)`-colouring exists, the merge
tree on its classes exists, and its root is independent with `|V| ≤ (D+1) |R|` and
`|K| ≤ ((D+2)/2) |R|` for every independent set `K`, in particular for a maximum one. -/
theorem delta_general [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (hdeg : ∀ v, G.degree v ≤ D) (t : ℕ) (ht : D + 1 ≤ 2 ^ (t + 1)) :
    ∃ c : V → Fin (D + 1), IsProper G c ∧ ∃ R : Finset V,
      IsMergeRoot G (t + 1) (leaves c) R ∧ IsIndep G R ∧
        Fintype.card V ≤ (D + 1) * R.card ∧
          ∀ K : Finset V, IsIndep G K → K.card ≤ ((D + 2) / 2) * R.card := by
  obtain ⟨c, hc⟩ := exists_proper_coloring G D hdeg
  obtain ⟨R, hR⟩ := exists_mergeRoot G (t + 1) (leaves c)
  obtain ⟨h1, h2, h3⟩ := tree_general G c hc t ht R hR
  exact ⟨c, hc, R, hR, h1, h2, h3⟩

end PerfectMIS
