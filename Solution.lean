module

public import PerfectMIS

public section

namespace PerfectMIS.Public

open PerfectMIS

theorem vc_exists_ids {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {C : Finset V} (hC : IsVertexCover H C)
    (hno : ∀ v, ∃ w, H.Adj v w) :
    ∃ D : Finset (V ⊕ (H.edgeSet × Gad)), IsIDS (hOf H) D ∧
      D.card = C.card + 2 * H.edgeFinset.card := by
  exact PerfectMIS.vc_exists_ids H hC hno

theorem vc_decode {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {D : Finset (V ⊕ (H.edgeSet × Gad))} (hD : IsIDS (hOf H) D) :
    IsVertexCover H (decode (src H) (tgt H) D) ∧
      (decode (src H) (tgt H) D).card + 2 * H.edgeFinset.card ≤ D.card := by
  exact PerfectMIS.vc_decode H hD

theorem vc_ids_identity {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {C₀ : Finset V} {D₀ : Finset (V ⊕ (H.edgeSet × Gad))}
    (hC₀ : IsVertexCover H C₀) (hCmin : ∀ T : Finset V, IsVertexCover H T → C₀.card ≤ T.card)
    (hD₀ : IsIDS (hOf H) D₀)
    (hDmin : ∀ D : Finset (V ⊕ (H.edgeSet × Gad)), IsIDS (hOf H) D → D₀.card ≤ D.card)
    (hno : ∀ v, ∃ w, H.Adj v w) :
    D₀.card = C₀.card + 2 * H.edgeFinset.card := by
  exact PerfectMIS.vc_ids_identity H hC₀ hCmin hD₀ hDmin hno

theorem vc_decode_ratio {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {C₀ : Finset V} {D₀ D : Finset (V ⊕ (H.edgeSet × Gad))}
    (hC₀ : IsVertexCover H C₀) (hCmin : ∀ T : Finset V, IsVertexCover H T → C₀.card ≤ T.card)
    (hD₀ : IsIDS (hOf H) D₀)
    (hDmin : ∀ D' : Finset (V ⊕ (H.edgeSet × Gad)), IsIDS (hOf H) D' → D₀.card ≤ D'.card)
    (hno : ∀ v, ∃ w, H.Adj v w) (hD : IsIDS (hOf H) D) (θ : ℝ)
    (hbound : (D.card : ℝ) ≤ D₀.card + (1 - θ) * C₀.card) :
    IsVertexCover H (decode (src H) (tgt H) D) ∧
      ((decode (src H) (tgt H) D).card : ℝ) ≤ (2 - θ) * C₀.card := by
  exact PerfectMIS.vc_decode_ratio H hC₀ hCmin hD₀ hDmin hno hD θ hbound

end PerfectMIS.Public
