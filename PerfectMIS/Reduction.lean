module

public import PerfectMIS.Gadget

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The vertex cover reduction: identity and decoding

For an edge system `s, t : E → V` and its graph `h(H) = hGraph s t`:

* `decode_cover`, `decode_card` (decoding lemma): every independent dominating set `D` of `h(H)`
  decodes to a vertex cover `C_D` of the edge system with `|C_D| + 2 |E| ≤ |D|`;
* `exists_ids_of_cover` : every vertex cover `C` gives an independent dominating set of `h(H)`
  with `|C| + 2 |E|` vertices, when every vertex lies on an edge;
* `ids_card_eq` (identity): `i(h(H)) = τ(H) + 2 |E|`;
* `decode_ratio` : a bound `|D| ≤ i(h(H)) + (1 - θ) τ(H)` gives `|C_D| ≤ (2 - θ) τ(H)`.
-/

namespace PerfectMIS

open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (s t : E → V)

/-- `∑` over the six gadget vertices. -/
theorem gad_sum (f : Gad → ℕ) :
    ∑ g, f g = f .ga + f .gb + f .gc + f .gd + f .gx + f .gy := by
  have : (Finset.univ : Finset Gad) = {.ga, .gb, .gc, .gd, .gx, .gy} := by
    ext g; cases g <;> simp
  rw [this]
  simp [Finset.sum_insert, add_assoc]

theorem exists_gad (P : Gad → Prop) :
    (∃ g, P g) ↔ P .ga ∨ P .gb ∨ P .gc ∨ P .gd ∨ P .gx ∨ P .gy := by
  constructor
  · rintro ⟨g, h⟩; cases g <;> simp_all
  · rintro (h | h | h | h | h | h) <;> exact ⟨_, h⟩

/-- A finite check over the eight Boolean states of a gadget. -/
theorem gadget_bool :
    ∀ (bu bv ba bb bc bd bx bz : Bool),
      (bu && ba) = false → (ba && bb) = false → (bb && bc) = false → (bc && bd) = false →
      (bd && bv) = false → (bb && bx) = false → (bx && bz) = false → (bz && bc) = false →
      (ba || bu || bb) = true → (bb || ba || bc || bx) = true → (bc || bb || bd || bz) = true →
      (bd || bc || bv) = true → (bx || bb || bz) = true → (bz || bx || bc) = true →
      2 + (if (!bu && !bv) = true then 1 else 0) ≤
        cond ba 1 0 + cond bb 1 0 + cond bc 1 0 + cond bd 1 0 + cond bx 1 0 + cond bz 1 0 := by
  decide

theorem dom_gad {D : Finset (V ⊕ (E × Gad))} (hD : IsDominating (hGraph s t) D) (e : E)
    (g : Gad) :
    Sum.inr (e, g) ∈ D ∨ (g = .ga ∧ Sum.inl (s e) ∈ D) ∨ (g = .gd ∧ Sum.inl (t e) ∈ D) ∨
      ∃ g', gadAdj g g' ∧ Sum.inr (e, g') ∈ D := by
  by_cases h : Sum.inr (e, g) ∈ D
  · exact Or.inl h
  · obtain ⟨w, hw, hadj⟩ := hD _ h
    rcases w with u | ⟨e', g'⟩
    · rcases (adj_inl_inr s t u e g).1 hadj.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, by rw [h2]; exact hw⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, by rw [h2]; exact hw⟩))
    · obtain ⟨rfl, h2⟩ := (adj_inr_inr s t e e' g g').1 hadj
      exact Or.inr (Or.inr (Or.inr ⟨g', h2, hw⟩))

theorem card_split (D : Finset (V ⊕ (E × Gad))) :
    D.card = (Finset.univ.filter fun u => (Sum.inl u : V ⊕ (E × Gad)) ∈ D).card +
      ∑ e, (Finset.univ.filter fun g => (Sum.inr (e, g) : V ⊕ (E × Gad)) ∈ D).card := by
  have h1 : D = Finset.univ.filter (· ∈ D) := by ext; simp
  conv_lhs => rw [h1]
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

theorem gadget_bound {D : Finset (V ⊕ (E × Gad))} (hD : IsIDS (hGraph s t) D) (e : E) :
    2 + (if Sum.inl (s e) ∉ D ∧ Sum.inl (t e) ∉ D then 1 else 0) ≤
      (Finset.univ.filter fun g => (Sum.inr (e, g) : V ⊕ (E × Gad)) ∈ D).card := by
  classical
  have hI := hD.1
  have hA := dom_gad s t hD.2 e .ga
  have hB := dom_gad s t hD.2 e .gb
  have hC := dom_gad s t hD.2 e .gc
  have hDd := dom_gad s t hD.2 e .gd
  have hX := dom_gad s t hD.2 e .gx
  have hY := dom_gad s t hD.2 e .gy
  simp only [exists_gad, gadAdj, reduceCtorEq, false_and, false_or, or_false, true_and] at hA hB hC hDd hX hY
  have iua : ¬ (Sum.inl (s e) ∈ D ∧ Sum.inr (e, Gad.ga) ∈ D) := fun ⟨h1, h2⟩ =>
    hI _ h1 _ h2 ((adj_inl_inr s t _ e _).2 (Or.inl ⟨rfl, rfl⟩))
  have idv : ¬ (Sum.inr (e, Gad.gd) ∈ D ∧ Sum.inl (t e) ∈ D) := fun ⟨h1, h2⟩ =>
    hI _ h1 _ h2 ((adj_inl_inr s t _ e _).2 (Or.inr ⟨rfl, rfl⟩)).symm
  have iin : ∀ g g', gadAdj g g' → ¬ (Sum.inr (e, g) ∈ D ∧ Sum.inr (e, g') ∈ D) :=
    fun g g' hg ⟨h1, h2⟩ => hI _ h1 _ h2 ((adj_inr_inr s t e e g g').2 ⟨rfl, hg⟩)
  have iab := iin .ga .gb trivial
  have ibc := iin .gb .gc trivial
  have icd := iin .gc .gd trivial
  have ibx := iin .gb .gx trivial
  have ixy := iin .gx .gy trivial
  have iyc := iin .gy .gc trivial
  have key := gadget_bool
    (decide (Sum.inl (s e) ∈ D)) (decide (Sum.inl (t e) ∈ D))
    (decide (Sum.inr (e, Gad.ga) ∈ D)) (decide (Sum.inr (e, Gad.gb) ∈ D))
    (decide (Sum.inr (e, Gad.gc) ∈ D)) (decide (Sum.inr (e, Gad.gd) ∈ D))
    (decide (Sum.inr (e, Gad.gx) ∈ D)) (decide (Sum.inr (e, Gad.gy) ∈ D))
  have hcount : (Finset.univ.filter fun g => (Sum.inr (e, g) : V ⊕ (E × Gad)) ∈ D).card =
      (if Sum.inr (e, Gad.ga) ∈ D then 1 else 0) + (if Sum.inr (e, Gad.gb) ∈ D then 1 else 0) +
      (if Sum.inr (e, Gad.gc) ∈ D then 1 else 0) + (if Sum.inr (e, Gad.gd) ∈ D then 1 else 0) +
      (if Sum.inr (e, Gad.gx) ∈ D then 1 else 0) + (if Sum.inr (e, Gad.gy) ∈ D then 1 else 0) := by
    rw [Finset.card_filter]
    exact gad_sum _
  rw [hcount]
  by_cases p1 : Sum.inl (s e) ∈ D <;> by_cases p2 : Sum.inl (t e) ∈ D <;>
    by_cases q1 : Sum.inr (e, Gad.ga) ∈ D <;> by_cases q2 : Sum.inr (e, Gad.gb) ∈ D <;>
    by_cases q3 : Sum.inr (e, Gad.gc) ∈ D <;> by_cases q4 : Sum.inr (e, Gad.gd) ∈ D <;>
    by_cases q5 : Sum.inr (e, Gad.gx) ∈ D <;> by_cases q6 : Sum.inr (e, Gad.gy) ∈ D <;>
    simp_all

/-- The aggregate local overhead of an independent dominating set.

Every gadget costs two selected internal vertices.  If neither end of a host edge
is selected, that gadget costs one further internal vertex. -/
theorem gadget_overhead {D : Finset (V ⊕ (E × Gad))} (hD : IsIDS (hGraph s t) D) :
    2 * Fintype.card E + (Finset.univ.filter fun e : E =>
        (Sum.inl (s e) : V ⊕ (E × Gad)) ∉ D ∧
          (Sum.inl (t e) : V ⊕ (E × Gad)) ∉ D).card ≤
      ∑ e, (Finset.univ.filter fun g => (Sum.inr (e, g) : V ⊕ (E × Gad)) ∈ D).card := by
  classical
  have hsum : ∑ e : E, (2 + if (Sum.inl (s e) : V ⊕ (E × Gad)) ∉ D ∧
        (Sum.inl (t e) : V ⊕ (E × Gad)) ∉ D then 1 else 0) ≤
      ∑ e : E, (Finset.univ.filter fun g => (Sum.inr (e, g) : V ⊕ (E × Gad)) ∈ D).card :=
    Finset.sum_le_sum (fun e _ => gadget_bound s t hD e)
  have hcount : ∑ e : E, (2 + if (Sum.inl (s e) : V ⊕ (E × Gad)) ∉ D ∧
        (Sum.inl (t e) : V ⊕ (E × Gad)) ∉ D then 1 else 0) =
      2 * Fintype.card E + (Finset.univ.filter fun e : E =>
        (Sum.inl (s e) : V ⊕ (E × Gad)) ∉ D ∧
          (Sum.inl (t e) : V ⊕ (E × Gad)) ∉ D).card := by
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    simp [mul_comm]
  omega

/-- Original selections plus the unavoidable gadget cost and the local penalty are
bounded by the total size of an independent dominating set. -/
theorem ids_overhead {D : Finset (V ⊕ (E × Gad))} (hD : IsIDS (hGraph s t) D) :
    (Finset.univ.filter fun u => (Sum.inl u : V ⊕ (E × Gad)) ∈ D).card +
        2 * Fintype.card E + (Finset.univ.filter fun e : E =>
          (Sum.inl (s e) : V ⊕ (E × Gad)) ∉ D ∧
            (Sum.inl (t e) : V ⊕ (E × Gad)) ∉ D).card ≤ D.card := by
  have hsplit := card_split D
  have hlocal := gadget_overhead s t hD
  omega

/-- The decoded set: the original vertices of `D`, and one end of every edge with no end in `D`. -/
def decode (D : Finset (V ⊕ (E × Gad))) : Finset V :=
  (Finset.univ.filter fun u => (Sum.inl u : V ⊕ (E × Gad)) ∈ D) ∪
    (Finset.univ.filter fun e =>
      (Sum.inl (s e) : V ⊕ (E × Gad)) ∉ D ∧ (Sum.inl (t e) : V ⊕ (E × Gad)) ∉ D).image s

theorem decode_cover (D : Finset (V ⊕ (E × Gad))) : IsCover s t (decode s t D) := by
  intro e
  by_cases h1 : (Sum.inl (s e) : V ⊕ (E × Gad)) ∈ D
  · left; simp [decode, h1]
  by_cases h2 : (Sum.inl (t e) : V ⊕ (E × Gad)) ∈ D
  · right; simp [decode, h2]
  · left
    simp only [decode, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inr ⟨e, ⟨h1, h2⟩, rfl⟩

/-- Decoding lemma: `|C_D| + 2 |E| ≤ |D|`. -/
theorem decode_card {D : Finset (V ⊕ (E × Gad))} (hD : IsIDS (hGraph s t) D) :
    (decode s t D).card + 2 * Fintype.card E ≤ D.card := by
  classical
  have hoverhead := ids_overhead s t hD
  have hdec : (decode s t D).card ≤
      (Finset.univ.filter fun u => (Sum.inl u : V ⊕ (E × Gad)) ∈ D).card +
      (Finset.univ.filter fun e : E =>
        (Sum.inl (s e) : V ⊕ (E × Gad)) ∉ D ∧ (Sum.inl (t e) : V ⊕ (E × Gad)) ∉ D).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  omega

/-- The Boolean pattern chosen in a gadget from whether `s e` and `t e` are in the cover. -/
def pk (bs bt : Bool) : Gad → Bool
  | .ga => !bs
  | .gb => false
  | .gc => bs && bt
  | .gd => !bt
  | .gx => bs
  | .gy => !bs

theorem pk_indep : ∀ (bs bt : Bool) (g g' : Gad), gadAdj g g' →
    (pk bs bt g && pk bs bt g') = false := by
  decide

theorem pk_dom : ∀ (bs bt : Bool) (g : Gad),
    pk bs bt g = true ∨ (g = .ga ∧ bs = true) ∨ (g = .gd ∧ bt = true) ∨
      ∃ g', gadAdj g g' ∧ pk bs bt g' = true := by
  decide

theorem pk_card : ∀ (bs bt : Bool), (bs || bt) = true →
    (pk bs bt .ga).toNat + (pk bs bt .gb).toNat + (pk bs bt .gc).toNat +
      (pk bs bt .gd).toNat + (pk bs bt .gx).toNat + (pk bs bt .gy).toNat = 2 := by
  decide

variable (C : Finset V)

/-- The membership predicate of the independent dominating set built from a cover `C`. -/
def dpred : V ⊕ (E × Gad) → Bool
  | .inl u => decide (u ∈ C)
  | .inr (e, g) => pk (decide (s e ∈ C)) (decide (t e ∈ C)) g

/-- The independent dominating set of `h(H)` built from a vertex cover `C`. -/
def dset : Finset (V ⊕ (E × Gad)) := Finset.univ.filter fun w => dpred s t C w = true

theorem mem_dset (w : V ⊕ (E × Gad)) : w ∈ dset s t C ↔ dpred s t C w = true := by
  simp [dset]

/-- The cover-lift construction preserves exactly the chosen original vertices. -/
theorem mem_dset_inl (u : V) : (Sum.inl u : V ⊕ (E × Gad)) ∈ dset s t C ↔ u ∈ C := by
  simp [mem_dset, dpred]

/-- A cover-lift has no unresolved host edge, hence incurs no local-overhead penalty. -/
theorem dset_no_penalty {C : Finset V} (hC : IsCover s t C) (e : E) :
    ¬ ((Sum.inl (s e) : V ⊕ (E × Gad)) ∉ dset s t C ∧
      (Sum.inl (t e) : V ⊕ (E × Gad)) ∉ dset s t C) := by
  intro h
  rcases hC e with hs | ht
  · exact h.1 ((mem_dset_inl s t C (s e)).2 hs)
  · exact h.2 ((mem_dset_inl s t C (t e)).2 ht)

/-- Lifting a vertex cover and then decoding it returns the same cover. -/
theorem decode_dset {C : Finset V} (hC : IsCover s t C) :
    decode s t (dset s t C) = C := by
  have hbad : (Finset.univ.filter fun e : E =>
      (Sum.inl (s e) : V ⊕ (E × Gad)) ∉ dset s t C ∧
        (Sum.inl (t e) : V ⊕ (E × Gad)) ∉ dset s t C) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact dset_no_penalty s t hC e (by simpa using he)
  simp only [decode, hbad, Finset.image_empty, Finset.union_empty]
  ext u
  simp [mem_dset_inl]

/-- Every vertex cover `C` gives an independent dominating set of `h(H)` with
`|C| + 2 |E|` vertices, provided every vertex lies on an edge. -/
theorem exists_ids_of_cover {C : Finset V} (hC : IsCover s t C)
    (hno : ∀ v, ∃ e, s e = v ∨ t e = v) :
    IsIDS (hGraph s t) (dset s t C) ∧ (dset s t C).card = C.card + 2 * Fintype.card E := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hadj
    rw [mem_dset] at hx hy
    rcases x with u | ⟨e, g⟩ <;> rcases y with v | ⟨e', g'⟩
    · exact adj_inl_inl s t u v hadj
    · rcases (adj_inl_inr s t u e' g').1 hadj with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> subst h2 <;>
        simp_all [dpred, pk]
    · rcases (adj_inl_inr s t v e g).1 hadj.symm with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> subst h2 <;>
        simp_all [dpred, pk]
    · obtain ⟨rfl, h⟩ := (adj_inr_inr s t e e' g g').1 hadj
      have := pk_indep (decide (s e ∈ C)) (decide (t e ∈ C)) g g' h
      simp_all [dpred]
  · intro w hw
    rw [mem_dset] at hw
    rcases w with u | ⟨e, g⟩
    · have hu : u ∉ C := by simpa [dpred] using hw
      obtain ⟨e, he | he⟩ := hno u
      · refine ⟨Sum.inr (e, .ga), ?_, ?_⟩
        · rw [mem_dset]; subst he; simp [dpred, pk, hu]
        · exact (adj_inl_inr s t u e .ga).2 (Or.inl ⟨rfl, he⟩)
      · refine ⟨Sum.inr (e, .gd), ?_, ?_⟩
        · rw [mem_dset]; subst he; simp [dpred, pk, hu]
        · exact (adj_inl_inr s t u e .gd).2 (Or.inr ⟨rfl, he⟩)
    · have hg : pk (decide (s e ∈ C)) (decide (t e ∈ C)) g ≠ true := by simpa [dpred] using hw
      rcases pk_dom (decide (s e ∈ C)) (decide (t e ∈ C)) g with h | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
        ⟨g', h1, h2⟩
      · exact absurd h hg
      · refine ⟨Sum.inl (s e), ?_, ?_⟩
        · rw [mem_dset]; simpa [dpred] using h
        · exact ((adj_inl_inr s t (s e) e .ga).2 (Or.inl ⟨rfl, rfl⟩)).symm
      · refine ⟨Sum.inl (t e), ?_, ?_⟩
        · rw [mem_dset]; simpa [dpred] using h
        · exact ((adj_inl_inr s t (t e) e .gd).2 (Or.inr ⟨rfl, rfl⟩)).symm
      · refine ⟨Sum.inr (e, g'), ?_, (adj_inr_inr s t e e g g').2 ⟨rfl, h1⟩⟩
        rw [mem_dset]; simpa [dpred] using h2
  · classical
    have hs := card_split (dset s t C)
    have h1 : (Finset.univ.filter fun u => (Sum.inl u : V ⊕ (E × Gad)) ∈ dset s t C) = C := by
      ext u; simp [mem_dset, dpred]
    have h2 : ∀ e : E, (Finset.univ.filter fun g =>
        (Sum.inr (e, g) : V ⊕ (E × Gad)) ∈ dset s t C).card = 2 := by
      intro e
      have hcov := hC e
      rw [Finset.card_filter, gad_sum]
      have := pk_card (decide (s e ∈ C)) (decide (t e ∈ C)) (by simpa using hcov)
      simpa [mem_dset, dpred, Bool.toNat] using this
    rw [hs, h1]
    simp [h2, mul_comm]

/-- The identity `i(h(H)) = τ(H) + 2 |E|`: a minimum independent dominating set `D₀` of `h(H)`
and a minimum vertex cover `C₀`. -/
theorem ids_card_eq {C₀ : Finset V} {D₀ : Finset (V ⊕ (E × Gad))} (hC₀ : IsCover s t C₀)
    (hCmin : ∀ T : Finset V, IsCover s t T → C₀.card ≤ T.card)
    (hD₀ : IsIDS (hGraph s t) D₀)
    (hDmin : ∀ D : Finset (V ⊕ (E × Gad)), IsIDS (hGraph s t) D → D₀.card ≤ D.card)
    (hno : ∀ v, ∃ e, s e = v ∨ t e = v) :
    D₀.card = C₀.card + 2 * Fintype.card E := by
  have h1 := hCmin _ (decode_cover s t D₀)
  have h2 := decode_card s t hD₀
  obtain ⟨hD, hcard⟩ := exists_ids_of_cover s t hC₀ hno
  have h3 := hDmin _ hD
  omega

/-- The converse of ratio transfer: a strict vertex-cover bound lifts to the
corresponding additive bound for independent domination on the gadget. -/
theorem lift_ratio {C₀ C : Finset V} {D₀ : Finset (V ⊕ (E × Gad))}
    (hC₀ : IsCover s t C₀) (hCmin : ∀ T : Finset V, IsCover s t T → C₀.card ≤ T.card)
    (hD₀ : IsIDS (hGraph s t) D₀)
    (hDmin : ∀ D : Finset (V ⊕ (E × Gad)), IsIDS (hGraph s t) D → D₀.card ≤ D.card)
    (hno : ∀ v, ∃ e, s e = v ∨ t e = v) (hC : IsCover s t C) (ε : ℝ)
    (hbound : (C.card : ℝ) ≤ (2 - ε) * C₀.card) :
    IsIDS (hGraph s t) (dset s t C) ∧
      ((dset s t C).card : ℝ) ≤ D₀.card + (1 - ε) * C₀.card := by
  obtain ⟨hD, hcard⟩ := exists_ids_of_cover s t hC hno
  refine ⟨hD, ?_⟩
  have hcard' : ((dset s t C).card : ℝ) = C.card + 2 * Fintype.card E := by
    exact_mod_cast hcard
  have hid := ids_card_eq s t hC₀ hCmin hD₀ hDmin hno
  have hid' : (D₀.card : ℝ) = C₀.card + 2 * Fintype.card E := by
    exact_mod_cast hid
  nlinarith

/-- An exact minimum vertex cover lifts to an exact minimum independent
dominating set of the gadget graph. -/
theorem lift_optimal {C₀ : Finset V} {D₀ : Finset (V ⊕ (E × Gad))}
    (hC₀ : IsCover s t C₀) (hCmin : ∀ T : Finset V, IsCover s t T → C₀.card ≤ T.card)
    (hD₀ : IsIDS (hGraph s t) D₀)
    (hDmin : ∀ D : Finset (V ⊕ (E × Gad)), IsIDS (hGraph s t) D → D₀.card ≤ D.card)
    (hno : ∀ v, ∃ e, s e = v ∨ t e = v) :
    IsIDS (hGraph s t) (dset s t C₀) ∧ (dset s t C₀).card = D₀.card := by
  obtain ⟨hD, hcard⟩ := exists_ids_of_cover s t hC₀ hno
  refine ⟨hD, ?_⟩
  have hid := ids_card_eq s t hC₀ hCmin hD₀ hDmin hno
  omega

/-- A bound `|D| ≤ i(h(H)) + (1 - θ) τ(H)` gives `|C_D| ≤ (2 - θ) τ(H)`. -/
theorem decode_ratio {C₀ : Finset V} {D₀ D : Finset (V ⊕ (E × Gad))} (hC₀ : IsCover s t C₀)
    (hCmin : ∀ T : Finset V, IsCover s t T → C₀.card ≤ T.card)
    (hD₀ : IsIDS (hGraph s t) D₀)
    (hDmin : ∀ D' : Finset (V ⊕ (E × Gad)), IsIDS (hGraph s t) D' → D₀.card ≤ D'.card)
    (hno : ∀ v, ∃ e, s e = v ∨ t e = v) (hD : IsIDS (hGraph s t) D) (θ : ℝ)
    (hbound : (D.card : ℝ) ≤ D₀.card + (1 - θ) * C₀.card) :
    IsCover s t (decode s t D) ∧ ((decode s t D).card : ℝ) ≤ (2 - θ) * C₀.card := by
  refine ⟨decode_cover s t D, ?_⟩
  have h1 := decode_card s t hD
  have h2 := ids_card_eq s t hC₀ hCmin hD₀ hDmin hno
  have h1' : ((decode s t D).card : ℝ) + 2 * Fintype.card E ≤ D.card := by exact_mod_cast h1
  have h2' : (D₀.card : ℝ) = C₀.card + 2 * Fintype.card E := by exact_mod_cast h2
  nlinarith

end PerfectMIS
