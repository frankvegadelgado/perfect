module

public import PerfectMIS.DeltaGeneral

@[expose] public section

/-!
# Tightness of the covering bound for worst-case ties

The crown graph on `Fin m × Bool` joins `(i, b)` and `(j, c)` when `i ≠ j` and `b ≠ c`
(`K_{m,m}` minus a perfect matching). It has maximum degree `m - 1`, and the colouring
`(i, b) ↦ i` is proper with the classes `{(i, false), (i, true)}`. A maximum independent set of
the union of two classes has size `2`, and each class is such a set. A merge tree in which
every node keeps the class of its leftmost leaf is therefore a valid merge tree, its root has
size `2`, and `{(i, false) : i}` is an independent set of size `m`.
-/

namespace PerfectMIS

open Finset

/-- The crown graph on `Fin m × Bool`. -/
def crown (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj p q := p.1 ≠ q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h => ⟨fun e => h.1 e.symm, fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The colouring by the first coordinate. -/
def crownColor (m : ℕ) : Fin m × Bool → Fin m := Prod.fst

theorem crown_adj {m : ℕ} {p q : Fin m × Bool} :
    (crown m).Adj p q ↔ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := Iff.rfl

instance (m : ℕ) : DecidableRel (crown m).Adj :=
  fun _ _ => decidable_of_iff _ crown_adj.symm

theorem mem_colorClass_iff {m : ℕ} (i : Fin m) (x : Fin m × Bool) :
    x ∈ colorClass (crownColor m) i ↔ x.1 = i :=
  (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))

theorem bool_eq_of_ne (b c s : Bool) (h1 : b ≠ s) (h2 : c ≠ s) : b = c := by
  cases b <;> cases c <;> cases s <;> simp_all

theorem crownColor_proper (m : ℕ) : IsProper (crown m) (crownColor m) :=
  fun _ _ h => crown_adj.mp h |>.1

/-- Every vertex of the crown graph has degree at most `m - 1`. -/
theorem crown_degree_le (m : ℕ) (v : Fin m × Bool) : (crown m).degree v ≤ m - 1 := by
  classical
  have hsub : (crown m).neighborFinset v ⊆
      (Finset.univ.erase v.1).image (fun j => (j, !v.2)) := by
    intro w hw
    have h := crown_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
    obtain ⟨hne, hb⟩ := h
    refine Finset.mem_image.mpr ⟨w.1, Finset.mem_erase.mpr ⟨fun e => hne e.symm,
      Finset.mem_univ _⟩, ?_⟩
    ext
    · rfl
    · cases h1 : v.2 <;> cases h2 : w.2 <;> simp_all
  calc (crown m).degree v = ((crown m).neighborFinset v).card :=
        ((crown m).card_neighborFinset_eq_degree v).symm
    _ ≤ ((Finset.univ.erase v.1).image (fun j => (j, !v.2))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.erase v.1).card := Finset.card_image_le
    _ = m - 1 := by simp [Finset.card_erase_of_mem]

theorem crownClass_eq (m : ℕ) (i : Fin m) :
    colorClass (crownColor m) i = {(i, false), (i, true)} := by
  ext p
  rw [mem_colorClass_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases p with ⟨j, b⟩
    simp only at h
    subst h
    cases b <;> simp
  · rintro (rfl | rfl) <;> rfl

theorem crownClass_card (m : ℕ) (i : Fin m) : (colorClass (crownColor m) i).card = 2 := by
  rw [crownClass_eq]
  exact Finset.card_pair (by simp)

/-- An independent set inside two different classes has at most two vertices. -/
theorem crown_pair_card_le {m : ℕ} {a b : Fin m} (hab : a ≠ b) {K : Finset (Fin m × Bool)}
    (hK : IsIndep (crown m) K)
    (hsub : K ⊆ colorClass (crownColor m) a ∪ colorClass (crownColor m) b) : K.card ≤ 2 := by
  classical
  have hmem : ∀ x ∈ K, x.1 = a ∨ x.1 = b := by
    intro x hx
    have := hsub hx
    rw [Finset.mem_union, mem_colorClass_iff, mem_colorClass_iff] at this
    exact this
  -- two elements of `K` in the same half are equal, otherwise they are adjacent
  have key : ∀ s : Bool, ∀ x ∈ K, ∀ y ∈ K, (x.1 = a ↔ x.2 = s) → (y.1 = a ↔ y.2 = s) → x = y := by
    intro s x hx y hy hxs hys
    by_contra hne
    have hadj : (crown m).Adj x y := by
      rw [crown_adj]
      rcases hmem x hx with hxa | hxb <;> rcases hmem y hy with hya | hyb
      · exact absurd (Prod.ext (hxa.trans hya.symm) ((hxs.mp hxa).trans (hys.mp hya).symm)) hne
      · have hyb' : y.1 ≠ a := fun h => hab (h.symm.trans hyb)
        exact ⟨fun e => hab (hxa.symm.trans (e.trans hyb)),
          fun e => (fun h => hyb' (hys.mpr h)) ((hxs.mp hxa).symm.trans e).symm⟩
      · have hxb' : x.1 ≠ a := fun h => hab (h.symm.trans hxb)
        exact ⟨fun e => hab (hya.symm.trans (e.symm.trans hxb)),
          fun e => (fun h => hxb' (hxs.mpr h)) ((hys.mp hya).symm.trans e.symm).symm⟩
      · have hxb' : x.1 ≠ a := fun h => hab (h.symm.trans hxb)
        have hyb' : y.1 ≠ a := fun h => hab (h.symm.trans hyb)
        have e2 : x.2 = y.2 := bool_eq_of_ne _ _ s (fun h => hxb' (hxs.mpr h))
          (fun h => hyb' (hys.mpr h))
        exact absurd (Prod.ext (hxb.trans hyb.symm) e2) hne
    exact hK x hx y hy hadj
  have c1 : (K.filter fun x => x.1 = a ↔ x.2 = false).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    exact key false x hx'.1 y hy'.1 hx'.2 hy'.2
  have c2 : (K.filter fun x => ¬ (x.1 = a ↔ x.2 = false)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have conv : ∀ z : Fin m × Bool, ¬ (z.1 = a ↔ z.2 = false) → (z.1 = a ↔ z.2 = true) := by
      intro z hz
      cases h : z.2 <;> simp_all
    exact key true x hx'.1 y hy'.1 (conv x hx'.2) (conv y hy'.2)
  have := Finset.card_filter_add_card_filter_not (s := K) (fun x => x.1 = a ↔ x.2 = false)
  omega

/-- Keeping the class of the leftmost leaf is a valid merge step on the crown graph. -/
theorem crown_merge_spec (m : ℕ) (a b : ℕ) (hab : a < b) :
    IsMaxIndepIn (crown m) (leaves (crownColor m) a ∪ leaves (crownColor m) b)
      (leaves (crownColor m) a) := by
  classical
  by_cases ha : a < m
  · have hlA : leaves (crownColor m) a = colorClass (crownColor m) ⟨a, ha⟩ := by
      simp [leaves, ha]
    refine ⟨Finset.subset_union_left, leaves_indep (crownColor_proper m) a, ?_⟩
    intro K hK hKi
    rw [hlA, crownClass_card m ⟨a, ha⟩]
    by_cases hb : b < m
    · have hlB : leaves (crownColor m) b = colorClass (crownColor m) ⟨b, hb⟩ := by
        simp [leaves, hb]
      rw [hlA, hlB] at hK
      exact crown_pair_card_le (fun e => by
        have := congrArg Fin.val e; simp at this; omega) hKi hK
    · have hlB : leaves (crownColor m) b = ∅ := by simp [leaves, hb]
      rw [hlA, hlB, Finset.union_empty] at hK
      calc K.card ≤ (colorClass (crownColor m) ⟨a, ha⟩).card := Finset.card_le_card hK
        _ = 2 := crownClass_card m ⟨a, ha⟩
  · have hb : ¬ b < m := by omega
    have hlA : leaves (crownColor m) a = ∅ := by simp [leaves, ha]
    have hlB : leaves (crownColor m) b = ∅ := by simp [leaves, hb]
    refine ⟨Finset.subset_union_left, leaves_indep (crownColor_proper m) a, ?_⟩
    intro K hK _
    rw [hlA, hlB] at hK
    simp at hK
    simp [hK]

/-- The tree that keeps the class of its leftmost leaf is a merge tree. -/
theorem crown_tree (m : ℕ) : ∀ (t off : ℕ),
    IsMergeRoot (crown m) t (fun i => leaves (crownColor m) (i + off)) (leaves (crownColor m) off) := by
  intro t
  induction t with
  | zero => intro off; simp [IsMergeRoot]
  | succ t ih =>
    intro off
    refine ⟨leaves (crownColor m) off, leaves (crownColor m) (2 ^ t + off), ih off, ?_, ?_⟩
    · have := ih (2 ^ t + off)
      convert this using 2
      beta_reduce
      congr 1
      omega
    · exact crown_merge_spec m off (2 ^ t + off) (by have := Nat.one_le_two_pow (n := t); omega)

/-- Tightness: on the crown graph with `m = D + 1` classes there is a merge tree, with every node
a maximum independent set of the union of its children, whose root has size `2`, while an
independent set of size `m` exists. -/
theorem crown_tight (m t : ℕ) (hm : 1 ≤ m) (_hk : m ≤ 2 ^ (t + 1)) :
    ∃ R : Finset (Fin m × Bool),
      IsMergeRoot (crown m) (t + 1) (leaves (crownColor m)) R ∧ R.card = 2 ∧
        (∃ K : Finset (Fin m × Bool), IsIndep (crown m) K ∧ K.card = m) := by
  classical
  refine ⟨leaves (crownColor m) 0, ?_, ?_, ?_⟩
  · simpa using crown_tree m (t + 1) 0
  · have h0 : 0 < m := hm
    have : leaves (crownColor m) 0 = colorClass (crownColor m) ⟨0, h0⟩ := by simp [leaves, h0]
    rw [this]; exact crownClass_card m ⟨0, h0⟩
  · refine ⟨Finset.univ.image (fun i : Fin m => (i, false)), ?_, ?_⟩
    · intro x hx y hy h
      simp only [Finset.mem_image] at hx hy
      obtain ⟨i, _, rfl⟩ := hx
      obtain ⟨j, _, rfl⟩ := hy
      exact h.2 rfl
    · rw [Finset.card_image_of_injective _ (fun i j h => by simpa using h)]
      simp

end PerfectMIS
