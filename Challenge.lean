module

public import Mathlib

@[expose] public section

set_option linter.unusedSectionVars false

namespace AlmostBip

variable {V : Type*}

def IsCover (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S

def CoversOutside (G : SimpleGraph V) (X S : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∉ X → v ∉ X → u ∈ S ∨ v ∈ S

def IsMinCoverOutside (G : SimpleGraph V) (X D : Finset V) : Prop :=
  CoversOutside G X D ∧ ∀ S : Finset V, CoversOutside G X S → D.card ≤ S.card

end AlmostBip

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

theorem restrict_cover (G : SimpleGraph V) (X C : Finset V) (hC : IsCover G C) :
    CoversOutside G X (C \ X) := by
  intro u v h hu hv
  rcases hC u v h with h' | h'
  · exact Or.inl (mem_sdiff.2 ⟨h', hu⟩)
  · exact Or.inr (mem_sdiff.2 ⟨h', hv⟩)

theorem lower_bound_outside (G : SimpleGraph V) (X D C : Finset V)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C) : D.card ≤ C.card :=
  le_trans (hD.2 _ (restrict_cover G X C hC)) (card_le_card sdiff_subset)

theorem additive_bound (G : SimpleGraph V) (X D C : Finset V)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C) :
    (D ∪ X).card ≤ C.card + X.card := by
  have h1 := lower_bound_outside G X D C hD hC
  have h3 : (D ∪ X).card ≤ D.card + X.card := card_union_le D X
  omega

theorem ratio_bound_cert (G : SimpleGraph V) (X D C : Finset V)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C) (hpos : 0 < D.card) :
    ((D ∪ X).card : ℚ) ≤ (1 + (X.card : ℚ) / D.card) * C.card := by
  have h1 : (D.card : ℚ) ≤ C.card := by exact_mod_cast lower_bound_outside G X D C hD hC
  have h3 : ((D ∪ X).card : ℚ) ≤ D.card + X.card := by exact_mod_cast card_union_le D X
  have hd : (0 : ℚ) < D.card := by exact_mod_cast hpos
  have hx : (0 : ℚ) ≤ (X.card : ℚ) / D.card := by positivity
  have e : (1 + (X.card : ℚ) / D.card) * D.card = D.card + X.card := by field_simp
  nlinarith

theorem two_minus_eps (G : SimpleGraph V) (X D C : Finset V) (ε : ℚ)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C)
    (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    ((D ∪ X).card : ℚ) ≤ (2 - ε) * C.card := by
  have h : ((D ∪ X).card : ℚ) ≤ C.card + X.card := by
    exact_mod_cast additive_bound G X D C hD hC
  linarith

def IsC0Certificate (G : SimpleGraph V) (X D C0 : Finset V) : Prop :=
  IsMinCoverOutside G X D ∧ C0 = D ∪ X

theorem modulator_large_of_not_two_minus_eps (G : SimpleGraph V) (X D C : Finset V) (ε : ℚ)
    (hD : IsMinCoverOutside G X D) (hC : IsCover G C)
    (hbad : (2 - ε) * (C.card : ℚ) < ((D ∪ X).card : ℚ)) :
    (1 - ε) * (C.card : ℚ) < (X.card : ℚ) := by
  by_contra h
  exact absurd (two_minus_eps G X D C ε hD hC (not_lt.mp h)) (not_le.mpr hbad)

def IsC0Output (G : SimpleGraph V) (X D C0 : Finset V) : Prop :=
  CoversOutside G X D ∧ C0 = D ∪ X

theorem c0_output_cover (G : SimpleGraph V) (X D C0 : Finset V)
    (h0 : IsC0Output G X D C0) : IsCover G C0 := by
  rw [h0.2]
  exact cover_union G X D h0.1

theorem c0_two_minus_eps (G : SimpleGraph V) (X D C0 C : Finset V) (ε : ℚ)
    (h0 : IsC0Certificate G X D C0) (hC : IsCover G C)
    (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    (C0.card : ℚ) ≤ (2 - ε) * C.card := by
  rw [h0.2]
  exact two_minus_eps G X D C ε h0.1 hC hX

def IsNonIncreasingCover (G : SimpleGraph V) (S T : Finset V) : Prop :=
  IsCover G T ∧ T.card ≤ S.card

def IsEnsembleChoice (G : SimpleGraph V) (Candidates : List (Finset V)) (T : Finset V) : Prop :=
  IsCover G T ∧ ∀ S ∈ Candidates, T.card ≤ S.card

theorem two_minus_eps_of_ensemble_choice
    (G : SimpleGraph V) (X D I T C : Finset V) (Candidates : List (Finset V)) (ε : ℚ)
    (hD : IsMinCoverOutside G X D)
    (hI : IsNonIncreasingCover G (D ∪ X) I)
    (hT : IsEnsembleChoice G Candidates T) (hmem : I ∈ Candidates)
    (hC : IsCover G C) (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    (T.card : ℚ) ≤ (2 - ε) * C.card := by
  have hcert := two_minus_eps G X D C ε hD hC hX
  have hle : T.card ≤ (D ∪ X).card := (hT.2 I hmem).trans hI.2
  exact le_trans (by exact_mod_cast hle) hcert

end AlmostBip

/-!
# The bipartite layers of Salvador (strategy `c9`) on almost-bipartite graphs

Strategy `c9` splits the edges of a component into bipartite *layers* `B₀, B₁, …`: a breadth-first
majority colouring `χ` is computed, the edges whose ends get different colours form layer `0`, and
the same is done on the remaining edges. The layers are then solved in an order: in every layer the
edges with an end selected in an earlier layer are discarded (`residual`) and the rest is solved by
a bipartite cover routine (a matching, a few Hopcroft–Karp phases and Kőnig's construction).

`Run P S Bs T` is this sequential scheme: `S` is the cover selected so far, `Bs` the layers still to
solve, `T` the final cover, and `P B A` says that `A` is what the routine returns on the residual
layer `B`. Two instances of `P` are used: `CoversPairs` (any cover of the layer, which is all that
the validity of `c9` needs, `run_cover`) and `IsMinCoverPairs` (a minimum cover of the layer, which
is what Kőnig's construction returns when the last Hopcroft–Karp phase finds no augmenting path).

Main statements:

* `run_cover`: the scheme returns a vertex cover of `G` whenever the layers contain every edge.
* `run_card_le`: with minimum covers of the layers, if the cover selected so far covers `G - X`,
  every further layer adds at most `|X|` vertices, because `X` covers whatever is left of it.
* `c9_almost_bip`: if layer `0` contains every edge of `G - X` and is solved first, then
  `|T| ≤ τ + (t - 1) |X|` for `t` layers, where `τ` is the size of any vertex cover.
* `c9_exact_single_layer`: with `X = ∅` (a bipartite graph, one layer) `c9` is exact.
* `layer0_contains`: layer `0` contains `G - X` as soon as the colouring `χ` agrees with a proper
  2-colouring of `G - X` outside `X`; this is the only property of the majority colouring used.
-/

namespace AlmostBip

open Finset

variable {V : Type*} [DecidableEq V]

def IsEdgeSet (G : SimpleGraph V) (B : Finset (V × V)) : Prop :=
  ∀ p ∈ B, G.Adj p.1 p.2

def IsLayer (G : SimpleGraph V) (B : Finset (V × V)) : Prop :=
  IsEdgeSet G B ∧ ∃ c : V → Bool, ∀ p ∈ B, c p.1 ≠ c p.2

def CoversPairs (B : Finset (V × V)) (S : Finset V) : Prop :=
  ∀ p ∈ B, p.1 ∈ S ∨ p.2 ∈ S

def IsMinCoverPairs (B : Finset (V × V)) (A : Finset V) : Prop :=
  CoversPairs B A ∧ ∀ A' : Finset V, CoversPairs B A' → A.card ≤ A'.card

def residual (S : Finset V) (B : Finset (V × V)) : Finset (V × V) :=
  B.filter (fun p => p.1 ∉ S ∧ p.2 ∉ S)

inductive Run (P : Finset (V × V) → Finset V → Prop) :
    Finset V → List (Finset (V × V)) → Finset V → Prop
  | nil (S : Finset V) : Run P S [] S
  | cons (S : Finset V) (B : Finset (V × V)) (Bs : List (Finset (V × V))) (A T : Finset V) :
      P (residual S B) A → Run P (S ∪ A) Bs T → Run P S (B :: Bs) T

theorem mem_residual {S : Finset V} {B : Finset (V × V)} {p : V × V} :
    p ∈ residual S B ↔ p ∈ B ∧ p.1 ∉ S ∧ p.2 ∉ S := by
  simp [residual]

theorem residual_empty (B : Finset (V × V)) : residual (∅ : Finset V) B = B := by
  ext p
  simp [mem_residual]

theorem run_mono {P : Finset (V × V) → Finset V → Prop} {S T : Finset V}
    {Bs : List (Finset (V × V))} (h : Run P S Bs T) : S ⊆ T := by
  induction h with
  | nil S => exact Subset.rfl
  | cons S B Bs A T hA _ ih => exact (subset_union_left).trans ih

theorem run_covers {P : Finset (V × V) → Finset V → Prop}
    (hP : ∀ B A, P B A → CoversPairs B A) {S T : Finset V} {Bs : List (Finset (V × V))}
    (h : Run P S Bs T) : ∀ B ∈ Bs, CoversPairs B T := by
  induction h with
  | nil S => intro B hB; simp at hB
  | cons S B Bs A T hA hrun ih =>
    intro B' hB'
    have hmono : S ∪ A ⊆ T := run_mono hrun
    rcases List.mem_cons.mp hB' with rfl | hB'
    · intro p hp
      by_cases h1 : p.1 ∈ S
      · exact Or.inl (hmono (mem_union_left _ h1))
      · by_cases h2 : p.2 ∈ S
        · exact Or.inr (hmono (mem_union_left _ h2))
        · have hres : p ∈ residual S B' := mem_residual.mpr ⟨hp, h1, h2⟩
          rcases hP _ _ hA p hres with h | h
          · exact Or.inl (hmono (mem_union_right _ h))
          · exact Or.inr (hmono (mem_union_right _ h))
    · exact ih B' hB'

theorem run_cover {P : Finset (V × V) → Finset V → Prop}
    (hP : ∀ B A, P B A → CoversPairs B A) (G : SimpleGraph V) {T : Finset V}
    {Bs : List (Finset (V × V))} (h : Run P ∅ Bs T)
    (hall : ∀ u v, G.Adj u v → ∃ B ∈ Bs, (u, v) ∈ B ∨ (v, u) ∈ B) : IsCover G T := by
  intro u v huv
  obtain ⟨B, hB, hmem⟩ := hall u v huv
  have hc := run_covers hP h B hB
  rcases hmem with hmem | hmem
  · exact hc _ hmem
  · rcases hc _ hmem with h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1

theorem run_card_le (G : SimpleGraph V) (X : Finset V) {S T : Finset V}
    {Bs : List (Finset (V × V))} (h : Run IsMinCoverPairs S Bs T) :
    (∀ B ∈ Bs, IsEdgeSet G B) → CoversOutside G X S →
      T.card ≤ S.card + Bs.length * X.card := by
  induction h with
  | nil S => intro _ _; simp
  | cons S B Bs A T hA hrun ih =>
    intro hE hS
    have hB : IsEdgeSet G B := hE B (List.mem_cons_self)
    have hXcov : CoversPairs (residual S B) X := by
      intro p hp
      obtain ⟨hpB, h1, h2⟩ := mem_residual.mp hp
      by_contra hcon
      push Not at hcon
      rcases hS p.1 p.2 (hB p hpB) hcon.1 hcon.2 with h | h
      · exact h1 h
      · exact h2 h
    have hAX : A.card ≤ X.card := hA.2 X hXcov
    have hS' : CoversOutside G X (S ∪ A) := by
      intro u v huv hu hv
      rcases hS u v huv hu hv with h | h
      · exact Or.inl (mem_union_left _ h)
      · exact Or.inr (mem_union_left _ h)
    have := ih (fun B' hB' => hE B' (List.mem_cons_of_mem _ hB')) hS'
    have hcard : (S ∪ A).card ≤ S.card + A.card := card_union_le _ _
    simp only [List.length_cons]
    nlinarith

theorem c9_almost_bip (G : SimpleGraph V) (X : Finset V) (B0 : Finset (V × V))
    (Rest : List (Finset (V × V))) {T C : Finset V}
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hcont : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0)
    (hrun : Run IsMinCoverPairs ∅ (B0 :: Rest) T) (hC : IsCover G C) :
    T.card ≤ C.card + Rest.length * X.card := by
  cases hrun with
  | cons _ _ _ A _ hA hrun' =>
    rw [residual_empty] at hA
    have hCB0 : CoversPairs B0 C := fun p hp => hC p.1 p.2 (hB0 p hp)
    have hAC : A.card ≤ C.card := hA.2 C hCB0
    have hS : CoversOutside G X (∅ ∪ A) := by
      intro u v huv hu hv
      rcases hcont u v huv hu hv with h | h
      · rcases hA.1 _ h with h1 | h1
        · exact Or.inl (mem_union_right _ h1)
        · exact Or.inr (mem_union_right _ h1)
      · rcases hA.1 _ h with h1 | h1
        · exact Or.inr (mem_union_right _ h1)
        · exact Or.inl (mem_union_right _ h1)
    have := run_card_le G X hrun' hRest hS
    simp only [empty_union] at this
    omega

theorem c9_two_minus_eps (G : SimpleGraph V) (X : Finset V) (B0 : Finset (V × V))
    (Rest : List (Finset (V × V))) {T C : Finset V} (ε : ℚ)
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hcont : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0)
    (hrun : Run IsMinCoverPairs ∅ (B0 :: Rest) T) (hC : IsCover G C)
    (hX : ((Rest.length * X.card : ℕ) : ℚ) ≤ (1 - ε) * C.card) :
    (T.card : ℚ) ≤ (2 - ε) * C.card := by
  have h := c9_almost_bip G X B0 Rest hB0 hRest hcont hrun hC
  have h' : (T.card : ℚ) ≤ (C.card : ℚ) + ((Rest.length * X.card : ℕ) : ℚ) := by
    exact_mod_cast h
  linarith

theorem c9_exact_single_layer (G : SimpleGraph V) (B0 : Finset (V × V)) {T : Finset V}
    (hB0 : IsEdgeSet G B0)
    (hall : ∀ u v, G.Adj u v → (u, v) ∈ B0 ∨ (v, u) ∈ B0)
    (hrun : Run IsMinCoverPairs ∅ [B0] T) :
    IsCover G T ∧ ∀ C : Finset V, IsCover G C → T.card ≤ C.card := by
  refine ⟨?_, ?_⟩
  · exact run_cover (fun B A h => h.1) G hrun
      (fun u v huv => ⟨B0, List.mem_singleton_self _, hall u v huv⟩)
  · intro C hC
    have := c9_almost_bip G ∅ B0 [] hB0 (by simp) (fun u v huv _ _ => hall u v huv) hrun hC
    simpa using this

omit [DecidableEq V] in
theorem layer0_contains (G : SimpleGraph V) (X : Finset V) (χ c : V → Bool) (B0 : Finset (V × V))
    (hB0 : ∀ p, p ∈ B0 ↔ G.Adj p.1 p.2 ∧ χ p.1 ≠ χ p.2)
    (hc : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → c u ≠ c v)
    (hχ : ∀ v, v ∉ X → χ v = c v) :
    IsLayer G B0 ∧ ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0 := by
  refine ⟨⟨fun p hp => ((hB0 p).mp hp).1, χ, fun p hp => ((hB0 p).mp hp).2⟩, ?_⟩
  intro u v huv hu hv
  left
  refine (hB0 (u, v)).mpr ⟨huv, ?_⟩
  simp only [hχ u hu, hχ v hv]
  exact hc u v huv hu hv

end AlmostBip

namespace AlmostBip

open Finset

variable {V : Type*} [DecidableEq V]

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

def AgreeOn (R Cref S : Finset V) : Prop :=
  ∀ r ∈ R, r ∈ S ↔ r ∈ Cref

def IsCoreOptimal (G : SimpleGraph V) (R Cref S : Finset V) : Prop :=
  IsCover G S ∧ AgreeOn R Cref S ∧
    ∀ S' : Finset V, IsCover G S' → AgreeOn R Cref S' → S.card ≤ S'.card

omit [DecidableEq V] in
theorem exists_core_optimal (G : SimpleGraph V) (R Cref : Finset V) (h : IsCover G Cref) :
    ∃ S, IsCoreOptimal G R Cref S ∧ S.card ≤ Cref.card := by
  classical
  have hex : ∃ n, ∃ S : Finset V, IsCover G S ∧ AgreeOn R Cref S ∧ S.card = n :=
    ⟨_, Cref, h, fun _ _ => Iff.rfl, rfl⟩
  obtain ⟨S, hS, hA, hc⟩ := Nat.find_spec hex
  refine ⟨S, ⟨hS, hA, fun S' hS' hA' => ?_⟩, ?_⟩
  · rw [hc]; exact Nat.find_min' hex ⟨S', hS', hA', rfl⟩
  · rw [hc]; exact Nat.find_min' hex ⟨Cref, h, fun _ _ => Iff.rfl, rfl⟩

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

namespace AlmostBip

open Finset

variable {V : Type*} [DecidableEq V]

def IsMatchingOutside (G : SimpleGraph V) (X : Finset V) (M : Finset (V × V)) : Prop :=
  (∀ p ∈ M, G.Adj p.1 p.2 ∧ p.1 ∉ X ∧ p.2 ∉ X) ∧
  ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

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

theorem certified_two_minus_eps (G : SimpleGraph V) (X D C : Finset V) (M : Finset (V × V))
    (ρ ε : ℚ) (hρ : 0 ≤ ρ) (hM : IsMatchingOutside G X M)
    (hDM : (D.card : ℚ) ≤ ρ * M.card) (hC : IsCover G C)
    (hX : (X.card : ℚ) ≤ (1 - ε) * C.card) :
    (((D ∪ X).card : ℕ) : ℚ) ≤ (ρ + 1 - ε) * C.card := by
  have h := certified_ratio G X D C M ρ hρ hM hDM hC
  linarith

theorem c0_output_certified (G : SimpleGraph V) (X D C0 C : Finset V) (M : Finset (V × V))
    (ρ : ℚ) (hρ : 0 ≤ ρ) (h0 : IsC0Output G X D C0) (hM : IsMatchingOutside G X M)
    (hDM : (D.card : ℚ) ≤ ρ * M.card) (hC : IsCover G C) :
    (C0.card : ℚ) ≤ ρ * C.card + X.card := by
  rw [h0.2]
  exact certified_ratio G X D C M ρ hρ hM hDM hC

end AlmostBip

/-!
# Capped layers, the first layer from a modulator, and the improvement of the core step

* `c9_capped`: if the routine of `c9` returns, on every residual layer, a cover with at most `ρ`
  times the minimum number of vertices, and layer `0` contains every edge of `G - X`, then
  `|T| ≤ ρ (τ + (t - 1) |X|)`.
* `seeded_layer0`: a colouring `χ` that gives every vertex outside `X` the parity of its distance `d`
  to the root of its component of `G - X` (a breadth-first search of `G - X`) agrees with a proper
  2-colouring of `G - X`, so layer `0` contains every edge of `G - X`.
* `fan_defect`: if `χ` is constant on a path of `G`, no edge of the path lies in layer `0`, and every
  set `W` that covers the edges of the path has at least `n / 2` vertices.
* `core_optimal_improves`: if a vertex outside the core can be removed from the reference cover
  (all its neighbours are in the cover), the core-optimal cover is smaller.
-/

namespace AlmostBip

open Finset

variable {V : Type*} [DecidableEq V]

def IsCappedCoverPairs (ρ : ℚ) (B : Finset (V × V)) (A : Finset V) : Prop :=
  CoversPairs B A ∧ ∀ A' : Finset V, CoversPairs B A' → (A.card : ℚ) ≤ ρ * A'.card

theorem run_card_le_capped (G : SimpleGraph V) (X : Finset V) (ρ : ℚ) {S T : Finset V}
    {Bs : List (Finset (V × V))} (h : Run (IsCappedCoverPairs ρ) S Bs T) :
    (∀ B ∈ Bs, IsEdgeSet G B) → CoversOutside G X S →
      (T.card : ℚ) ≤ S.card + ρ * ((Bs.length : ℚ) * X.card) := by
  induction h with
  | nil S => intro _ _; simp
  | cons S B Bs A T hA hrun ih =>
    intro hE hS
    have hB : IsEdgeSet G B := hE B (List.mem_cons_self)
    have hXcov : CoversPairs (residual S B) X := by
      intro p hp
      obtain ⟨hpB, h1, h2⟩ := mem_residual.mp hp
      by_contra hcon
      push Not at hcon
      rcases hS p.1 p.2 (hB p hpB) hcon.1 hcon.2 with h | h
      · exact h1 h
      · exact h2 h
    have hAX : (A.card : ℚ) ≤ ρ * X.card := hA.2 X hXcov
    have hS' : CoversOutside G X (S ∪ A) := by
      intro u v huv hu hv
      rcases hS u v huv hu hv with h | h
      · exact Or.inl (mem_union_left _ h)
      · exact Or.inr (mem_union_left _ h)
    have := ih (fun B' hB' => hE B' (List.mem_cons_of_mem _ hB')) hS'
    have hcard : ((S ∪ A).card : ℚ) ≤ S.card + A.card := by
      exact_mod_cast card_union_le _ _
    have e : ρ * (((Bs.length + 1 : ℕ) : ℚ) * X.card)
        = ρ * ((Bs.length : ℚ) * X.card) + ρ * X.card := by
      push_cast; ring
    simp only [List.length_cons]
    rw [e]
    linarith

theorem c9_capped (G : SimpleGraph V) (X : Finset V) (B0 : Finset (V × V))
    (Rest : List (Finset (V × V))) {T C : Finset V} (ρ : ℚ)
    (hB0 : IsEdgeSet G B0) (hRest : ∀ B ∈ Rest, IsEdgeSet G B)
    (hcont : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0)
    (hrun : Run (IsCappedCoverPairs ρ) ∅ (B0 :: Rest) T) (hC : IsCover G C) :
    (T.card : ℚ) ≤ ρ * (C.card + (Rest.length : ℚ) * X.card) := by
  cases hrun with
  | cons _ _ _ A _ hA hrun' =>
    rw [residual_empty] at hA
    have hCB0 : CoversPairs B0 C := fun p hp => hC p.1 p.2 (hB0 p hp)
    have hAC : (A.card : ℚ) ≤ ρ * C.card := hA.2 C hCB0
    have hS : CoversOutside G X (∅ ∪ A) := by
      intro u v huv hu hv
      rcases hcont u v huv hu hv with h | h
      · rcases hA.1 _ h with h1 | h1
        · exact Or.inl (mem_union_right _ h1)
        · exact Or.inr (mem_union_right _ h1)
      · rcases hA.1 _ h with h1 | h1
        · exact Or.inr (mem_union_right _ h1)
        · exact Or.inl (mem_union_right _ h1)
    have := run_card_le_capped G X ρ hrun' hRest hS
    simp only [empty_union] at this
    rw [mul_add]
    linarith

omit [DecidableEq V] in
theorem seeded_proper (G : SimpleGraph V) (X : Finset V) (c : V → Bool) (r : V → V) (d : V → ℕ)
    (hc : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → c u ≠ c v)
    (hroot : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → r u = r v)
    (hd0 : ∀ v, v ∉ X → d v = 0 → v = r v)
    (hpar : ∀ v, v ∉ X → d v ≠ 0 → ∃ u, u ∉ X ∧ G.Adj u v ∧ d u + 1 = d v ∧ r u = r v) :
    ∀ u v, G.Adj u v → u ∉ X → v ∉ X →
      decide (d u % 2 = 1) ≠ decide (d v % 2 = 1) := by
  have key : ∀ n, ∀ v, v ∉ X → d v = n → decide (d v % 2 = 1) = xor (c v) (c (r v)) := by
    intro n
    induction n with
    | zero =>
      intro v hv h0
      have hv0 := hd0 v hv h0
      rw [h0, ← hv0]
      simp
    | succ n ih =>
      intro v hv hn
      obtain ⟨u, hu, hadj, hdu, hru⟩ := hpar v hv (by omega)
      have ih' := ih u hu (by omega)
      have hne := hc u v hadj hu hv
      have hpar' : decide (d v % 2 = 1) = !decide (d u % 2 = 1) := by
        by_cases h : d u % 2 = 1
        · have : ¬ d v % 2 = 1 := by omega
          simp [h, this]
        · have : d v % 2 = 1 := by omega
          simp [h, this]
      rw [hpar', ih', ← hru]
      revert hne
      cases c u <;> cases c v <;> cases c (r u) <;> simp
  intro u v huv hu hv
  have h1 := key _ u hu rfl
  have h2 := key _ v hv rfl
  have hr := hroot u v huv hu hv
  have hne := hc u v huv hu hv
  rw [h1, h2, hr]
  revert hne
  cases c u <;> cases c v <;> cases c (r v) <;> simp

omit [DecidableEq V] in
theorem seeded_layer0 (G : SimpleGraph V) (X : Finset V) (c : V → Bool) (r : V → V) (d : V → ℕ)
    (χ : V → Bool) (B0 : Finset (V × V))
    (hB0 : ∀ p, p ∈ B0 ↔ G.Adj p.1 p.2 ∧ χ p.1 ≠ χ p.2)
    (hχ : ∀ v, v ∉ X → χ v = decide (d v % 2 = 1))
    (hc : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → c u ≠ c v)
    (hroot : ∀ u v, G.Adj u v → u ∉ X → v ∉ X → r u = r v)
    (hd0 : ∀ v, v ∉ X → d v = 0 → v = r v)
    (hpar : ∀ v, v ∉ X → d v ≠ 0 → ∃ u, u ∉ X ∧ G.Adj u v ∧ d u + 1 = d v ∧ r u = r v) :
    IsLayer G B0 ∧ ∀ u v, G.Adj u v → u ∉ X → v ∉ X → (u, v) ∈ B0 ∨ (v, u) ∈ B0 := by
  have hp := seeded_proper G X c r d hc hroot hd0 hpar
  exact layer0_contains G X χ χ B0 hB0
    (fun u v huv hu hv => by rw [hχ u hu, hχ v hv]; exact hp u v huv hu hv) (fun _ _ => rfl)

omit [DecidableEq V] in
theorem fan_defect (G : SimpleGraph V) (v : ℕ → V) (n : ℕ) (χ : V → Bool) (B0 : Finset (V × V))
    (hinj : Function.Injective v) (_hpath : ∀ i, i + 1 < n → G.Adj (v i) (v (i + 1)))
    (hχ : ∀ i, i < n → χ (v i) = true)
    (hB0 : ∀ p, p ∈ B0 ↔ G.Adj p.1 p.2 ∧ χ p.1 ≠ χ p.2) :
    (∀ i, i + 1 < n → (v i, v (i + 1)) ∉ B0 ∧ (v (i + 1), v i) ∉ B0) ∧
    ∀ W : Finset V, (∀ i, i + 1 < n → v i ∈ W ∨ v (i + 1) ∈ W) → n / 2 ≤ W.card := by
  refine ⟨?_, ?_⟩
  · intro i hi
    constructor
    · intro h
      have := ((hB0 _).mp h).2
      simp [hχ i (by omega), hχ (i + 1) hi] at this
    · intro h
      have := ((hB0 _).mp h).2
      simp [hχ i (by omega), hχ (i + 1) hi] at this
  · intro W hW
    classical
    let f : ℕ → V := fun j => if v (2 * j) ∈ W then v (2 * j) else v (2 * j + 1)
    have hmaps : ∀ j ∈ Finset.range (n / 2), f j ∈ W := by
      intro j hj
      have hj' : 2 * j + 1 < n := by have := Finset.mem_range.mp hj; omega
      simp only [f]
      by_cases h : v (2 * j) ∈ W
      · simp [h]
      · have := hW (2 * j) hj'
        simp [h]
        tauto
    have hinjf : Set.InjOn f (Finset.range (n / 2) : Set ℕ) := by
      intro a ha b hb hab
      by_contra hne
      have hne' : a ≠ b := hne
      simp only [f] at hab
      split_ifs at hab with h1 h2 h2
      · have := hinj hab; omega
      · have := hinj hab; omega
      · have := hinj hab; omega
      · have := hinj hab; omega
    have := Finset.card_le_card_of_injOn f hmaps hinjf
    simpa using this

theorem core_optimal_improves (G : SimpleGraph V) (R T S : Finset V)
    (hS : IsCoreOptimal G R T S) (v : V) (hv : v ∈ T) (hvR : v ∉ R)
    (hN : ∀ u, G.Adj v u → u ∈ T) (hT : IsCover G T) : S.card + 1 ≤ T.card := by
  have hcov : IsCover G (T.erase v) := by
    intro a b hab
    by_cases ha : a = v
    · subst ha
      right
      exact mem_erase.mpr ⟨(G.ne_of_adj hab).symm, hN b hab⟩
    · rcases hT a b hab with h | h
      · exact Or.inl (mem_erase.mpr ⟨ha, h⟩)
      · by_cases hb : b = v
        · subst hb
          left
          exact mem_erase.mpr ⟨ha, hN a hab.symm⟩
        · exact Or.inr (mem_erase.mpr ⟨hb, h⟩)
  have hagree : AgreeOn R T (T.erase v) := by
    intro r hr
    have hne : r ≠ v := fun e => hvR (e ▸ hr)
    rw [mem_erase]
    constructor
    · exact fun hh => hh.2
    · exact fun hh => ⟨hne, hh⟩
  have h1 := hS.2.2 (T.erase v) hcov hagree
  have h2 : (T.erase v).card + 1 = T.card := card_erase_add_one hv
  omega

end AlmostBip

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
    (h0 : AlmostBip.IsC0Certificate G X D C0) (hC : AlmostBip.IsCover G C)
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
