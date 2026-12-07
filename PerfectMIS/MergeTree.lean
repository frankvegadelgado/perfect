module

public import PerfectMIS.Basic

@[expose] public section

/-!
# The binary merge tree of eight independent sets

The leaves are eight independent sets `I 0, ..., I 7` (the colour classes `I_1, ..., I_8` of
the paper, indexed from `0`). Each inner node is a maximum independent set of the subgraph
induced on the union of its two children, and the root is `R`:

```
J01 = MIS(I 0 ∪ I 1)   J23 = MIS(I 2 ∪ I 3)   J45 = MIS(I 4 ∪ I 5)   J67 = MIS(I 6 ∪ I 7)
J0123 = MIS(J01 ∪ J23)                          J4567 = MIS(J45 ∪ J67)
R = MIS(J0123 ∪ J4567)
```

Every union of two independent sets induces a bipartite graph (`adj_across`).
-/

namespace PerfectMIS

open Finset

variable {V : Type*}

/-- Guarantees of the merge tree. The root `R` is independent, at least as large as every leaf,
and `4 |R|` is at least the size of every independent set `K` contained in the union of the
leaves. -/
theorem merge_tree_guarantee [DecidableEq V] (G : SimpleGraph V) (I : Fin 8 → Finset V)
    (hI : ∀ i, IsIndep G (I i))
    (J01 J23 J45 J67 J0123 J4567 R : Finset V)
    (h01 : IsMaxIndepIn G (I 0 ∪ I 1) J01)
    (h23 : IsMaxIndepIn G (I 2 ∪ I 3) J23)
    (h45 : IsMaxIndepIn G (I 4 ∪ I 5) J45)
    (h67 : IsMaxIndepIn G (I 6 ∪ I 7) J67)
    (h0123 : IsMaxIndepIn G (J01 ∪ J23) J0123)
    (h4567 : IsMaxIndepIn G (J45 ∪ J67) J4567)
    (hR : IsMaxIndepIn G (J0123 ∪ J4567) R) :
    IsIndep G R ∧
      (∀ i, (I i).card ≤ R.card) ∧
      (∀ K : Finset V, IsIndep G K →
        K ⊆ I 0 ∪ I 1 ∪ I 2 ∪ I 3 ∪ I 4 ∪ I 5 ∪ I 6 ∪ I 7 → K.card ≤ 4 * R.card) := by
  -- sizes along the tree
  have hJ01 : J01.card ≤ J0123.card := h0123.card_ge_left h01.indep
  have hJ23 : J23.card ≤ J0123.card := h0123.card_ge_right h23.indep
  have hJ45 : J45.card ≤ J4567.card := h4567.card_ge_left h45.indep
  have hJ67 : J67.card ≤ J4567.card := h4567.card_ge_right h67.indep
  have hJ0123 : J0123.card ≤ R.card := hR.card_ge_left h0123.indep
  have hJ4567 : J4567.card ≤ R.card := hR.card_ge_right h4567.indep
  have hR01 : J01.card ≤ R.card := hJ01.trans hJ0123
  have hR23 : J23.card ≤ R.card := hJ23.trans hJ0123
  have hR45 : J45.card ≤ R.card := hJ45.trans hJ4567
  have hR67 : J67.card ≤ R.card := hJ67.trans hJ4567
  refine ⟨hR.indep, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (h01.card_ge_left (hI 0)).trans hR01
    · exact (h01.card_ge_right (hI 1)).trans hR01
    · exact (h23.card_ge_left (hI 2)).trans hR23
    · exact (h23.card_ge_right (hI 3)).trans hR23
    · exact (h45.card_ge_left (hI 4)).trans hR45
    · exact (h45.card_ge_right (hI 5)).trans hR45
    · exact (h67.card_ge_left (hI 6)).trans hR67
    · exact (h67.card_ge_right (hI 7)).trans hR67
  · intro K hK hcov
    -- split `K` along the four leaf pairs
    set K01 : Finset V := K ∩ (I 0 ∪ I 1) with hK01
    set K23 : Finset V := K ∩ (I 2 ∪ I 3) with hK23
    set K45 : Finset V := K ∩ (I 4 ∪ I 5) with hK45
    set K67 : Finset V := K ∩ (I 6 ∪ I 7) with hK67
    have hsub : K ⊆ K01 ∪ K23 ∪ K45 ∪ K67 := by
      intro x hx
      have hx' := hcov hx
      simp only [Finset.mem_union, Finset.mem_inter, hK01, hK23, hK45, hK67] at hx' ⊢
      tauto
    have c01 : K01.card ≤ J01.card :=
      h01.card_le Finset.inter_subset_right (hK.mono Finset.inter_subset_left)
    have c23 : K23.card ≤ J23.card :=
      h23.card_le Finset.inter_subset_right (hK.mono Finset.inter_subset_left)
    have c45 : K45.card ≤ J45.card :=
      h45.card_le Finset.inter_subset_right (hK.mono Finset.inter_subset_left)
    have c67 : K67.card ≤ J67.card :=
      h67.card_le Finset.inter_subset_right (hK.mono Finset.inter_subset_left)
    have hu1 := Finset.card_union_le (K01 ∪ K23 ∪ K45) K67
    have hu2 := Finset.card_union_le (K01 ∪ K23) K45
    have hu3 := Finset.card_union_le K01 K23
    have hKc := Finset.card_le_card hsub
    omega

end PerfectMIS
