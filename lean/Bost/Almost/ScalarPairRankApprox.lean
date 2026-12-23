module

public import Bost.Lafforgue.Descent.CompactFamily
public import Bost.Almost.GraphFiniteRank
public import Bost.LocallyCompact.BanachPairCompactAction

@[expose] public section

noncomputable section
open Set Topology Filter ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue

variable (P : BanachPair ℂ ℂ)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (eR : X →L[ℂ] P.Right) (eL : Y →L[ℂ] P.Left) (hER : DenseRange eR) (hEL : DenseRange eL)

include hER hEL in
theorem scalarPair_compact_coreApprox (T : P.Operator) (hT : T ∈ P.compactOperators) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (x : Fin n → X) (y : Fin n → Y), ‖T-∑ i,P.rankOne (eR (x i)) (eL (y i))‖ < ε := by
  let R := Submodule.span ℂ (Set.range fun p : X × Y => P.rankOne (eR p.1) (eL p.2))
  have hRk (x : P.Right) (y : P.Left) : P.rankOne x y ∈ R.topologicalClosure := by
    have hcont := P.continuous_rankOne
    have hd := hER.prodMap hEL
    have h := hd.induction_on (p := fun p => P.rankOne p.1 p.2 ∈ R.topologicalClosure) (x,y)
      ((Submodule.isClosed_topologicalClosure R).preimage hcont)
      (fun ⟨x,y⟩ => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x,y),rfl⟩))
    exact h
  have hInc : P.compactOperators ≤ R.topologicalClosure := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure R)
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact hRk x y
  exact exists_rank_sum_lt (fun x y => P.rankOne (eR x) (eL y))
    (fun a x y => by rw [map_smul,rankOne_smul_left]) (hInc hT) hε

end Bost.Lafforgue
