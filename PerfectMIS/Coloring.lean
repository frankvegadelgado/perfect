module

public import PerfectMIS.Basic

@[expose] public section

/-!
# Greedy colouring with `D + 1` colours and the colour classes

A graph in which every vertex has degree at most `D` has a proper colouring with `D + 1` colours
(greedy: a vertex sees at most `D` colours on its neighbours). The classes of a proper colouring
are independent sets that cover the vertex set.
-/

namespace PerfectMIS

open Finset

variable {V : Type*}

/-- A proper colouring: adjacent vertices receive different colours. -/
def IsProper (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ x y, G.Adj x y → c x ≠ c y

/-- The colour class of colour `i`. -/
def colorClass [Fintype V] [DecidableEq V] {k : ℕ} (c : V → Fin k) (i : Fin k) : Finset V :=
  Finset.univ.filter fun v => c v = i

theorem colorClass_indep [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    {c : V → Fin k} (hc : IsProper G c) (i : Fin k) : IsIndep G (colorClass c i) := by
  intro x hx y hy hxy
  have hx' : c x = i := (Finset.mem_filter.mp hx).2
  have hy' : c y = i := (Finset.mem_filter.mp hy).2
  exact hc x y hxy (hx'.trans hy'.symm)

theorem mem_colorClass [Fintype V] [DecidableEq V] {k : ℕ} (c : V → Fin k) (v : V) :
    v ∈ colorClass c (c v) := by
  simp [colorClass]

/-- Greedy colouring: maximum degree at most `D` gives a proper colouring with `D + 1` colours. -/
theorem exists_proper_coloring [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ) (hdeg : ∀ v, G.degree v ≤ D) :
    ∃ c : V → Fin (D + 1), IsProper G c := by
  classical
  have key : ∀ s : Finset V, ∃ c : V → Fin (D + 1),
      ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by intro x hx; exact absurd hx (Finset.notMem_empty x)⟩
    | insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      -- colours already used on the neighbours of `a`
      have hcard : ((G.neighborFinset a).image c).card < Fintype.card (Fin (D + 1)) := by
        have h1 : ((G.neighborFinset a).image c).card ≤ (G.neighborFinset a).card :=
          Finset.card_image_le
        have h2 : (G.neighborFinset a).card = G.degree a := (G.card_neighborFinset_eq_degree a)
        have h3 := hdeg a
        simp only [Fintype.card_fin]
        omega
      obtain ⟨col, hcol⟩ : ∃ col : Fin (D + 1), col ∉ (G.neighborFinset a).image c := by
        by_contra hall
        have : (Finset.univ : Finset (Fin (D + 1))) ⊆ (G.neighborFinset a).image c :=
          fun x _ => by
            by_contra h
            exact hall ⟨x, h⟩
        have := Finset.card_le_card this
        simp only [Finset.card_univ] at this
        omega
      refine ⟨Function.update c a col, ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxs <;>
        rcases Finset.mem_insert.mp hy with rfl | hys
      · exact absurd hxy (G.loopless.irrefl _)
      · have hne : y ≠ x := fun h => ha (h ▸ hys)
        have hyc : c y ≠ col := by
          intro h
          apply hcol
          exact Finset.mem_image.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy, h⟩
        simp [Function.update_self, Function.update_of_ne hne, Ne.symm hyc]
      · have hne : x ≠ y := fun h => ha (h ▸ hxs)
        have hxc : c x ≠ col := by
          intro h
          apply hcol
          exact Finset.mem_image.mpr ⟨x, (G.mem_neighborFinset y x).mpr hxy.symm, h⟩
        simp [Function.update_self, Function.update_of_ne hne, hxc]
      · have hxne : x ≠ a := fun h => ha (h ▸ hxs)
        have hyne : y ≠ a := fun h => ha (h ▸ hys)
        simp [Function.update_of_ne hxne, Function.update_of_ne hyne, hc x hxs y hys hxy]
  obtain ⟨c, hc⟩ := key Finset.univ
  exact ⟨c, fun x y hxy => hc x (Finset.mem_univ x) y (Finset.mem_univ y) hxy⟩

end PerfectMIS
