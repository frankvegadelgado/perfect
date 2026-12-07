module

public import AlmostBip.Layers

@[expose] public section

/-!
# Missing edges of layer 0 and a locally optimal improvement of the cover of `c9`

* `c9_defect`: layer `0` need not contain every edge of `G - X`. If `W` covers the edges of `G - X`
  that are not in layer `0`, then `G - (X ∪ W)` lies in layer `0` and `c9_almost_bip` applies with
  the modulator `X ∪ W`: `|T| ≤ τ + (t - 1)(|X| + |W|)`.
* `IsCoreOptimal G R Cref S`: the exact step of the bounded-treewidth strategy `c12`. The vertices
  of the core `R` keep the value they have in the reference cover `Cref`, and `S` is a smallest
  vertex cover of `G` with that property.
* `exists_core_optimal`: for every cover `Cref` and every core `R` such a cover `S` exists and is
  no larger than `Cref` (the cover of `c9` can be the reference).
* `core_optimal_empty`: with an empty core `S` is a minimum vertex cover of `G`.
* `core_optimal_erase`: no vertex outside the core can be removed from `S`.
* `c9_core_optimal`: the three together with the bound of `c9_defect`.
-/

namespace AlmostBip

open Finset

variable {V : Type*} [DecidableEq V]

/-- Layer `0` misses some edges of `G - X`, all of which are covered by `W`: the bound of
`c9_almost_bip` holds with the modulator `X ∪ W`. -/
theorem c9_defect (G : SimpleGraph V) (X W : Finset V) (B0 : Finset (V × V))
    (Rest : List (Finset (V × V))) {T C : Finset V}
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hW : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∉ B0 → (v, u) ∉ B0 → u ∈ W ∨ v ∈ W)
    (hrun : Run IsMinCoverPairs ∅ (B0 :: Rest) T) (hC : IsCover G C) :
    T.card ≤ C.card + Rest.length * (X.card + W.card) := by
  have hcont : ∀ u v, G.Adj u v → u ∉ X ∪ W → v ∉ X ∪ W → (u, v) ∈ B0 ∨ (v, u) ∈ B0 := by
    intro u v huv hu hv
    by_contra hcon
    push Not at hcon
    rcases hW u v huv (fun h => hu (mem_union_left _ h)) (fun h => hv (mem_union_left _ h))
      hcon.1 hcon.2 with h | h
    · exact hu (mem_union_right _ h)
    · exact hv (mem_union_right _ h)
  have h := c9_almost_bip G (X ∪ W) B0 Rest hB0 hRest hcont hrun hC
  have hle : (X ∪ W).card ≤ X.card + W.card := card_union_le _ _
  have : Rest.length * (X ∪ W).card ≤ Rest.length * (X.card + W.card) :=
    Nat.mul_le_mul_left _ hle
  omega

/-- `S` and `Cref` have the same vertices of the core `R`. -/
def AgreeOn (R Cref S : Finset V) : Prop :=
  ∀ r ∈ R, r ∈ S ↔ r ∈ Cref

/-- `S` is a smallest vertex cover of `G` among those that agree with `Cref` on the core `R`. -/
def IsCoreOptimal (G : SimpleGraph V) (R Cref S : Finset V) : Prop :=
  IsCover G S ∧ AgreeOn R Cref S ∧
    ∀ S' : Finset V, IsCover G S' → AgreeOn R Cref S' → S.card ≤ S'.card

omit [DecidableEq V] in
/-- For every vertex cover `Cref` and every core `R` there is a core-optimal cover that is no
larger than `Cref`. -/
theorem exists_core_optimal (G : SimpleGraph V) (R Cref : Finset V) (h : IsCover G Cref) :
    ∃ S, IsCoreOptimal G R Cref S ∧ S.card ≤ Cref.card := by
  classical
  have hex : ∃ n, ∃ S : Finset V, IsCover G S ∧ AgreeOn R Cref S ∧ S.card = n :=
    ⟨_, Cref, h, fun _ _ => Iff.rfl, rfl⟩
  obtain ⟨S, hS, hA, hc⟩ := Nat.find_spec hex
  refine ⟨S, ⟨hS, hA, fun S' hS' hA' => ?_⟩, ?_⟩
  · rw [hc]; exact Nat.find_min' hex ⟨S', hS', hA', rfl⟩
  · rw [hc]; exact Nat.find_min' hex ⟨Cref, h, fun _ _ => Iff.rfl, rfl⟩

omit [DecidableEq V] in
/-- With an empty core the core-optimal cover is a minimum vertex cover of `G`. -/
theorem core_optimal_empty {G : SimpleGraph V} {Cref S : Finset V}
    (h : IsCoreOptimal G ∅ Cref S) : ∀ C : Finset V, IsCover G C → S.card ≤ C.card :=
  fun C hC => h.2.2 C hC (fun r hr => by simp at hr)

/-- No vertex outside the core can be removed from a core-optimal cover. -/
theorem core_optimal_erase {G : SimpleGraph V} {R Cref S : Finset V}
    (h : IsCoreOptimal G R Cref S) : ∀ v ∈ S, v ∉ R → ¬ IsCover G (S.erase v) := by
  intro v hv hvR hcov
  have hagree : AgreeOn R Cref (S.erase v) := by
    intro r hr
    have hne : r ≠ v := fun e => hvR (e ▸ hr)
    rw [mem_erase]
    constructor
    · exact fun hh => (h.2.1 r hr).mp hh.2
    · exact fun hh => ⟨hne, (h.2.1 r hr).mpr hh⟩
  have h1 := h.2.2 _ hcov hagree
  have h2 : (S.erase v).card < S.card := card_erase_lt_of_mem hv
  omega

/-- The cover `T` of `c9`, improved by the exact step on the part outside any core `R`: the result
is a cover, is core-optimal for the reference `T`, has no removable vertex outside `R`, and has at
most `τ + (t - 1)(|X| + |W|)` vertices. -/
theorem c9_core_optimal (G : SimpleGraph V) (X W R : Finset V) (B0 : Finset (V × V))
    (Rest : List (Finset (V × V))) {T C : Finset V}
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hW : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∉ B0 → (v, u) ∉ B0 → u ∈ W ∨ v ∈ W)
    (hall : ∀ u v, G.Adj u v → ∃ B ∈ B0 :: Rest, (u, v) ∈ B ∨ (v, u) ∈ B)
    (hrun : Run IsMinCoverPairs ∅ (B0 :: Rest) T) (hC : IsCover G C) :
    ∃ S, IsCoreOptimal G R T S ∧ (∀ v ∈ S, v ∉ R → ¬ IsCover G (S.erase v)) ∧
      S.card ≤ T.card ∧ S.card ≤ C.card + Rest.length * (X.card + W.card) := by
  have hT : IsCover G T := run_cover (fun B A h => h.1) G hrun hall
  obtain ⟨S, hS, hle⟩ := exists_core_optimal G R T hT
  exact ⟨S, hS, core_optimal_erase hS, hle,
    hle.trans (c9_defect G X W B0 Rest hB0 hRest hW hrun hC)⟩

end AlmostBip
