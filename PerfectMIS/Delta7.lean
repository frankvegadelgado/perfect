module

public import PerfectMIS.MergeTree
public import PerfectMIS.Coloring

@[expose] public section

/-!
# Maximum degree 7: eight colour classes and the merge tree

For a graph of maximum degree at most `7` the greedy colouring uses at most `8` colours; its
classes `I 0, ..., I 7` are the leaves of the merge tree of `PerfectMIS.MergeTree`.
The root `R` is independent, `8 |R| ≥ |V|`, and `4 |R| ≥ |K|` for every independent set `K`,
in particular `4 |R| ≥ α(G)`.
-/

namespace PerfectMIS

open Finset

variable {V : Type*}

/-- Every vertex lies in one of the eight colour classes. -/
theorem colorClass_cover [Fintype V] [DecidableEq V] (c : V → Fin 8) (v : V) :
    v ∈ colorClass c 0 ∪ colorClass c 1 ∪ colorClass c 2 ∪ colorClass c 3 ∪
      colorClass c 4 ∪ colorClass c 5 ∪ colorClass c 6 ∪ colorClass c 7 := by
  have h := mem_colorClass c v
  revert h
  generalize c v = i
  fin_cases i <;> intro h <;> simp_all

/-- The number of vertices is the sum of the sizes of the colour classes. -/
theorem card_eq_sum_colorClass [Fintype V] [DecidableEq V] {k : ℕ} (c : V → Fin k) :
    Fintype.card V = ∑ i : Fin k, (colorClass c i).card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset (Fin k))) (f := c) (fun x _ => Finset.mem_univ (c x))
  simpa [colorClass] using h

/-- Guarantees of the merge tree built on the colour classes of a proper `8`-colouring. -/
theorem tree_of_coloring [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : V → Fin 8)
    (hc : IsProper G c)
    (J01 J23 J45 J67 J0123 J4567 R : Finset V)
    (h01 : IsMaxIndepIn G (colorClass c 0 ∪ colorClass c 1) J01)
    (h23 : IsMaxIndepIn G (colorClass c 2 ∪ colorClass c 3) J23)
    (h45 : IsMaxIndepIn G (colorClass c 4 ∪ colorClass c 5) J45)
    (h67 : IsMaxIndepIn G (colorClass c 6 ∪ colorClass c 7) J67)
    (h0123 : IsMaxIndepIn G (J01 ∪ J23) J0123)
    (h4567 : IsMaxIndepIn G (J45 ∪ J67) J4567)
    (hR : IsMaxIndepIn G (J0123 ∪ J4567) R) :
    IsIndep G R ∧ Fintype.card V ≤ 8 * R.card ∧
      ∀ K : Finset V, IsIndep G K → K.card ≤ 4 * R.card := by
  obtain ⟨hRi, hleaf, hK⟩ := merge_tree_guarantee G (colorClass c) (colorClass_indep G hc)
    J01 J23 J45 J67 J0123 J4567 R h01 h23 h45 h67 h0123 h4567 hR
  refine ⟨hRi, ?_, ?_⟩
  · rw [card_eq_sum_colorClass c]
    calc ∑ i : Fin 8, (colorClass c i).card ≤ ∑ _i : Fin 8, R.card :=
          Finset.sum_le_sum fun i _ => hleaf i
      _ = 8 * R.card := by simp
  · intro K hKi
    exact hK K hKi fun x _ => colorClass_cover c x

/-- The merge tree exists for any eight independent sets: each node is a maximum independent set
of the induced subgraph on the union of its children. -/
theorem exists_merge_tree [DecidableEq V] (G : SimpleGraph V) (I : Fin 8 → Finset V) :
    ∃ J01 J23 J45 J67 J0123 J4567 R : Finset V,
      IsMaxIndepIn G (I 0 ∪ I 1) J01 ∧ IsMaxIndepIn G (I 2 ∪ I 3) J23 ∧
      IsMaxIndepIn G (I 4 ∪ I 5) J45 ∧ IsMaxIndepIn G (I 6 ∪ I 7) J67 ∧
      IsMaxIndepIn G (J01 ∪ J23) J0123 ∧ IsMaxIndepIn G (J45 ∪ J67) J4567 ∧
      IsMaxIndepIn G (J0123 ∪ J4567) R := by
  obtain ⟨J01, h01⟩ := exists_maxIndepIn G (I 0 ∪ I 1)
  obtain ⟨J23, h23⟩ := exists_maxIndepIn G (I 2 ∪ I 3)
  obtain ⟨J45, h45⟩ := exists_maxIndepIn G (I 4 ∪ I 5)
  obtain ⟨J67, h67⟩ := exists_maxIndepIn G (I 6 ∪ I 7)
  obtain ⟨J0123, h0123⟩ := exists_maxIndepIn G (J01 ∪ J23)
  obtain ⟨J4567, h4567⟩ := exists_maxIndepIn G (J45 ∪ J67)
  obtain ⟨R, hR⟩ := exists_maxIndepIn G (J0123 ∪ J4567)
  exact ⟨J01, J23, J45, J67, J0123, J4567, R, h01, h23, h45, h67, h0123, h4567, hR⟩

/-- Maximum degree at most `7`: a proper `8`-colouring exists, the merge tree on its classes
exists, and its root `R` is independent with `8 |R| ≥ |V|` and `4 |R| ≥ |K|` for every
independent set `K`. -/
theorem delta_seven [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 7) :
    ∃ c : V → Fin 8, IsProper G c ∧
      ∃ J01 J23 J45 J67 J0123 J4567 R : Finset V,
        IsMaxIndepIn G (colorClass c 0 ∪ colorClass c 1) J01 ∧
        IsMaxIndepIn G (colorClass c 2 ∪ colorClass c 3) J23 ∧
        IsMaxIndepIn G (colorClass c 4 ∪ colorClass c 5) J45 ∧
        IsMaxIndepIn G (colorClass c 6 ∪ colorClass c 7) J67 ∧
        IsMaxIndepIn G (J01 ∪ J23) J0123 ∧ IsMaxIndepIn G (J45 ∪ J67) J4567 ∧
        IsMaxIndepIn G (J0123 ∪ J4567) R ∧
        IsIndep G R ∧ Fintype.card V ≤ 8 * R.card ∧
          ∀ K : Finset V, IsIndep G K → K.card ≤ 4 * R.card := by
  obtain ⟨c, hc⟩ := exists_proper_coloring G 7 hdeg
  obtain ⟨J01, J23, J45, J67, J0123, J4567, R, h01, h23, h45, h67, h0123, h4567, hR⟩ :=
    exists_merge_tree G (colorClass c)
  obtain ⟨hRi, hn, hK⟩ := tree_of_coloring G c hc J01 J23 J45 J67 J0123 J4567 R
    h01 h23 h45 h67 h0123 h4567 hR
  exact ⟨c, hc, J01, J23, J45, J67, J0123, J4567, R, h01, h23, h45, h67, h0123, h4567, hR,
    hRi, hn, hK⟩

end PerfectMIS
