module

public import AlmostBip.Certified
public import AlmostBip.CoreOptimal

@[expose] public section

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

/-- `A` covers the pairs of `B` and has at most `ρ` times the size of any other cover of `B`. -/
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

/-- `c9` with a routine that is only within `ρ` of optimal on every layer. -/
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
/-- The parity of the distance to the root of the component of `G - X`, given by a breadth-first
search (`r` is the root, `d` the distance, every vertex at distance `n + 1` has a neighbour at
distance `n` in the same component), is a proper 2-colouring of `G - X`. -/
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
/-- Layer `0` built from the parity of the breadth-first distance in `G - X` contains every edge of
`G - X`. -/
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
/-- A colouring that is constant on a path puts no edge of the path in layer `0`, and a set that
covers the edges of the path has at least `n / 2` vertices. -/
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

/-- If a vertex outside the core can be removed from the reference cover (all its neighbours are in
the cover), the core-optimal cover is strictly smaller. -/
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
